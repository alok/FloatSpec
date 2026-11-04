import Lake
open Lake DSL

/-- Main FloatSpec package -/
package FloatSpec where
  -- Standalone fixtures use `lake env lean`, which expects local import files.
  -- Keep those files available even when the user's artifact cache is enabled.
  restoreAllArtifacts := true
  -- Lean options (typechecked!)
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, true⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.missingDocs, false⟩,
    ⟨`linter.unnecessarySimpa, false⟩,
    ⟨`linter.unusedSimpArgs, false⟩,
    ⟨`linter.unusedVariables, false⟩,
    ⟨`weak.linter.unusedTactic, false⟩,
    ⟨`weak.linter.unreachableTactic, false⟩,
    ⟨`weak.linter.unusedSectionVars, false⟩,
    ⟨`weak.linter.unnecessarySeqFocus, false⟩,
    -- Product builds reject proof hygiene warnings.
    ⟨`warningAsError, true⟩,
    ⟨`doc.verso, false⟩,
    -- Prefer-grind is a style lint, not proof hygiene.
    ⟨`weak.linter.preferGrind, false⟩,
    -- Keep style-only lint out of product proof hygiene enforcement.
    ⟨`weak.linter.preferSimp, false⟩,
    -- Keep source-facing definitions pure; legacy Id triples belong only in proofs.
    ⟨`weak.linter.noIdReturn, true⟩
  ]
  -- Cloud release configuration for pre-built artifacts
  releaseRepo := "https://github.com/Beneficial-AI-Foundation/FloatSpec"
  buildArchive := "FloatSpec-{OS}-{ARCH}.tar.gz"
  preferReleaseBuild := false

/-! Dependencies -/

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- Linters for FloatSpec (prefer grind over omega, etc).
    Stdlib only, provides linter.preferGrind option.
-/
lean_lib FloatSpecLinter where
  globs := #[.andSubmodules `FloatSpec.Linter]

/-- Flocq docstring extensions on Lean's built-in Verso docstrings: `{coq}`,
    `{coq_file}`, and `coq` quote blocks linked to the pinned Flocq commit. -/
lean_lib FloatSpecRoles where
  globs := #[.one `FloatSpecRoles]

/-- Main library. -/
@[default_target]
lean_lib FloatSpecLib where
  globs := #[.andSubmodules `FloatSpec.src, .one `FloatSpec, .one `FloatSpec.VersoExt]
  needs := #[FloatSpecLinter, FloatSpecRoles]

/-- Kernel-checked regression modules under `FloatSpec/Test`. -/
lean_lib FloatSpecTests where
  globs := #[.andSubmodules `FloatSpec.Test]
  needs := #[FloatSpecLib]

/-- Worked examples on Lean's native `Float`, fully proved: Sterbenz, Fast2Sum,
    TwoSum, Dekker's TwoProduct, and error bounds for naive and compensated
    summation. -/
lean_lib FloatSpecExamples where
  globs := #[.andSubmodules `FloatSpec.Examples]
  needs := #[FloatSpecLib]

/-- Executables -/
lean_exe floatspec where
  root := `Main

/-- Seven source-backed examples with kernel assertions and native runtime checks. -/
lean_exe floatspec_demo where
  root := `scripts.fixtures.GuidedDemo

-- lean_exe floatspecmanual where
--   root := `FloatSpec.ManualMain
