import Lean.Replay

/-!
Replay compiled Lean modules through the kernel.

`lake env lean --run scripts/KernelReplay.lean TARGET...` loads each target (a
module name, or the path of an `.olean` file) on top of its imports and sends
every declaration it adds to the kernel again, as the toolchain's `leanchecker`
does.  Metaprograms and debug options can add a declaration to the environment
without the kernel checking it; neither `#print axioms` nor the compiled trust
audit can see that, but the replay does, whatever spelling was used.  Unlike
`leanchecker`, a module name never selects other modules it is a prefix of, so
a stale build output left behind by a deleted source file is never replayed.

The kernel skips unsafe and partial constants, as `leanchecker` does; a safe
declaration that uses one is rejected, and the compiled trust audit rejects
unsafe project declarations.  Prints `replayed TARGET N` (N declarations sent
to the kernel) for each target and exits 1 if the kernel rejects any.

When given multiple targets, each target runs in its own `lean --run` child
process so the OS reclaims every imported module's memory maps on exit without
invoking `Environment.freeRegions` (which crashes in Lean v4.36.0 across
multiple imports in one process).
-/

open Lean

/-- The data files of the module stored at `olean`: exported, server, private. -/
def moduleFiles (olean : System.FilePath) : IO (Array System.FilePath) := do
  unless ← olean.pathExists do
    throw <| IO.userError s!"object file {olean} does not exist"
  let server := OLeanLevel.server.adjustFileName olean
  let priv := OLeanLevel.private.adjustFileName olean
  if !(← server.pathExists) then return #[olean]
  if !(← priv.pathExists) then return #[olean, server]
  return #[olean, server, priv]

/-- Replay the module stored at `olean` into the environment of its imports. -/
def replayModule (olean : System.FilePath) : IO Nat := do
  let parts ← readModuleDataParts (← moduleFiles olean)
  let some (header, _) := parts[0]? | throw <| IO.userError s!"no module data in {olean}"
  -- The last (most private) part holds every constant of the earlier ones.
  let some (data, _) := parts.back? | throw <| IO.userError s!"no module data in {olean}"
  let (_, imported) ← importModulesCore header.imports |>.run
  let env ← finalizeImport imported header.imports {} 0 false false (isModule := true)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for name in data.constNames, info in data.constants do
    constants := constants.insert name info
  discard <| env.toKernelEnv.replay constants
  return (constants.toList.filter fun (_, info) => !info.isUnsafe && !info.isPartial).length

/-- How many targets to replay at once. Each replay imports its module's whole
environment (about 3 GB for a Mathlib-based module), so running every target in
parallel exhausted a 16 GB CI runner. Defaults to 1; set `KERNEL_REPLAY_JOBS`
to use more memory for speed on large machines. -/
def replayJobs : IO Nat := do
  let some value ← IO.getEnv "KERNEL_REPLAY_JOBS" | return 1
  let some jobs := value.toNat?
    | throw <| IO.userError s!"KERNEL_REPLAY_JOBS is not a number: {value}"
  if jobs == 0 then
    throw <| IO.userError "KERNEL_REPLAY_JOBS must be a positive integer"
  return jobs

/-- Path to this script for per-target child processes, when discoverable. -/
def selfScriptPath : IO (Option System.FilePath) := do
  if let some p ← IO.getEnv "KERNEL_REPLAY_SCRIPT" then
    let fp : System.FilePath := ⟨p⟩
    if ← fp.pathExists then return some fp
  let rel : System.FilePath := ⟨"scripts/KernelReplay.lean"⟩
  if ← rel.pathExists then return some rel
  return none

/-- Replay one target in an isolated `lean --run` child process. -/
def replayTargetIsolated (leanBin script : System.FilePath) (target : String) :
    IO IO.Process.Output :=
  IO.Process.output {
    cmd := leanBin.toString
    args := #["--run", script.toString, target]
  }

/-- Replay the targets `KERNEL_REPLAY_JOBS` at a time and report each result
in argument order. -/
def main (targets : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if targets.isEmpty then
    throw <| IO.userError "usage: KernelReplay (MODULE | FILE.olean)..."
  match targets with
  | [target] =>
    let olean ← if target.endsWith ".olean" then pure (System.FilePath.mk target)
      else findOLean target.toName
    try
      let count ← replayModule olean
      IO.println s!"replayed {target} {count}"
      return 0
    catch error =>
      IO.eprintln s!"kernel replay rejected {target}: {error}"
      return 1
  | _ =>
    let jobs ← replayJobs
    let mut failed := false
    let mut pending := targets
    if let some script ← selfScriptPath then
      let leanBin ← IO.appPath
      while !pending.isEmpty do
        let batch := pending.take jobs
        pending := pending.drop jobs
        let mut tasks := #[]
        for target in batch do
          tasks := tasks.push (target, ← IO.asTask (replayTargetIsolated leanBin script target))
        for (target, task) in tasks do
          match task.get with
          | .ok out =>
            if !out.stdout.isEmpty then IO.print out.stdout
            if !out.stderr.isEmpty then IO.eprint out.stderr
            if out.exitCode != 0 then failed := true
          | .error error =>
            IO.eprintln s!"kernel replay rejected {target}: {error}"
            failed := true
    else
      while !pending.isEmpty do
        let batch := pending.take jobs
        pending := pending.drop jobs
        let mut tasks := #[]
        for target in batch do
          let olean ← if target.endsWith ".olean" then pure (System.FilePath.mk target)
            else findOLean target.toName
          tasks := tasks.push (target, ← IO.asTask (replayModule olean))
        for (target, task) in tasks do
          match task.get with
          | .ok count => IO.println s!"replayed {target} {count}"
          | .error error =>
            IO.eprintln s!"kernel replay rejected {target}: {error}"
            failed := true
    return if failed then 1 else 0
