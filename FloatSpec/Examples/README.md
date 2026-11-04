# Worked examples on Lean's native `Float`

These are theorems about code you can run. Every function below is an ordinary
`def` on Lean's built-in `Float` (IEEE 754 binary64), the type `#eval` and
compiled Lean use. Every theorem is fully proved: no `sorry`, no new axioms
(`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`),
and `scripts/audit_placeholders.sh` reports no findings in this directory.

Build them with `lake build FloatSpecExamples`.

## The results

| Result | Theorem | File |
| --- | --- | --- |
| Sterbenz: if `y/2 ≤ x ≤ 2y`, `x - y` is computed exactly | `sub_exact_of_sterbenz` | [ErrorFree.lean](ErrorFree.lean#L44) |
| Fast2Sum: if `\|b\| ≤ \|a\|`, `s + e = a + b` exactly | `fast2Sum_exact` | [ErrorFree.lean](ErrorFree.lean#L71) |
| TwoSum: `s + e = a + b` exactly, no ordering needed | `twoSum_exact` | [ErrorFree.lean](ErrorFree.lean#L110) |
| Dekker's TwoProduct, no FMA: `r + e = a · b` exactly | `twoProduct_exact` | [TwoProduct.lean](TwoProduct.lean#L109) |
| Naive summation: error at most `((1+u)^n − 1) · Σ\|xᵢ\|` | `fsum_error` | [Summation.lean](Summation.lean#L168) |
| Compensated summation: error at most `u·\|Σxᵢ\| + (1+u)((1+u)^n − 1)² · Σ\|xᵢ\|` | `sum2_error` | [CompensatedSum.lean](CompensatedSum.lean#L213) |

Here `u = 2^-53` and the sums on the right are exact real sums.
[Demo.lean](Demo.lean) checks concrete cases in the kernel, for example
`fsum [1e16, 1, -1e16] = 0` while `sum2 [1e16, 1, -1e16] = 1`, the exact
answer.

### What each one says, precisely

- **`sub_exact_of_sterbenz x y`.** For finite `x`, `y` with
  `y/2 ≤ x ≤ 2y`, the native `x - y` is finite and equals the real difference.
- **`fast2Sum_exact a b`.** For finite `a`, `b` with `|b| ≤ |a| ≤ 2^1020`, both
  outputs of `fast2Sum` (`s := a + b`, `e := b + (a - s)`) are finite and
  `s + e = a + b` over the reals.
- **`twoSum_exact a b`.** For finite `a`, `b` with `|a|, |b| ≤ 2^1018`, the six
  operations of Knuth's TwoSum give finite `s`, `e` with `s + e = a + b`.
- **`twoProduct_exact a b p q`.** For finite `a`, `b` with `|a| ≤ 2^p`,
  `|b| ≤ 2^q`, `0 ≤ p, q ≤ 992`, `p + q ≤ 959`: both outputs are finite, and if
  `a·b = 0` or `|a·b| ≥ 2^-969`, `r + e = a·b` exactly. Without that
  underflow condition the error is still at most `7/2 · 2^-1074`. Lean's
  `Float` has no fused multiply-add, so this is how you get an exact product.
- **`fsum_error xs`.** `fsum xs` is `xs.foldl (· + ·) 0`. For finite entries
  with `(1+u)^n · Σ|xᵢ| ≤` the largest finite double, the result is finite and
  within `((1+u)^n − 1) · Σ|xᵢ|` of the true sum (Wilkinson's bound; Higham,
  *Accuracy and Stability of Numerical Algorithms*, §4.2).
- **`sum2_error xs`.** `sum2` is Ogita, Rump and Oishi's Sum2 (2005), a cascade
  of TwoSums. For finite entries with `(1+u)^(2n) · Σ|xᵢ| ≤ 2^1018`, the result
  is finite and the error is one final rounding plus a term quadratic in `u`:
  as accurate as summing in twice the precision. Their constant is
  `γ_{n-1}²`; ours is slightly weaker (`n` steps and a factor `1 + u`), with the
  same shape.

## How it works

`FloatSpec.IEEE754.NativeFloat` proves that Lean's `+`, `-`, `*`, `/` and
`Float.sqrt` are correctly rounded: each equals Flocq's round-to-nearest-even
of the exact real result, unless it overflows. These examples chain that fact
through each algorithm, one operation at a time (`add_step`, `sub_step`,
`mul_step` in [Basic.lean](Basic.lean)), with an explicit bound on every
intermediate to rule out overflow. Once each native step is one `RN`, Flocq's
real-number theorems apply directly.

## Credit

The real-number mathematics is Flocq's, by Sylvie Boldo and Guillaume
Melquiond, and Pff's, by Boldo and others:

- `sterbenz` from Flocq's `Prop/Sterbenz.v`, in
  `FloatSpec/src/Prop/Sterbenz.lean`;
- `Fast2Sum_correct`, `TwoSum_correct` and `Dekker` from Flocq's
  `Pff/Pff2Flocq.v`, in `FloatSpec/src/Pff/Pff2Flocq.lean`;
- `FLT_format_plus_small` (sums in the subnormal range are exact) from
  `Prop/Plus_error.v`, which makes the summation error purely relative.

The bridge from Lean's `Float` model to Flocq's binary floats is Hantao Lou's
(`FloatSpec/src/IEEE754/LeanFloat.lean`). New here: the connection of these
theorems to executable `Float` code, the overflow arguments, and the two
summation bounds, which Flocq itself does not contain.

## What this does not show, and where Flocq is ahead

- **Trust in the runtime.** The theorems are about Lean's logical model of
  `Float`. Compiled code calls the C library's operators; that they match the
  model is part of what Lean trusts about its compiler and runtime, not
  something proved here. The `decide +kernel` examples run on the model.
- **One format, one mode.** These examples are binary64 round-to-nearest-even,
  the only mode Lean's `Float` has. Flocq's theorems cover every radix,
  precision and rounding mode; so do most of the ported ones, but the examples
  exercise only this case.
- **Crude ranges.** The no-overflow hypotheses (`2^1018`, `2^1020`,
  `p + q ≤ 959`) come from bounding every intermediate by a power of two. They
  exclude the top few binades. A sharper argument would remove most of that.
- **Not new mathematics.** Each of these is classical, and the error-free
  transformations were proved in Coq long ago (Pff, then Flocq). In Rocq,
  LAProof (Kellison, Appel, Tekriwal, Bindel, 2023) proves summation and dot
  product bounds on top of Flocq and VCFloat. FloatSpec has no VCFloat-style
  automation yet (`FloatSpec/src/ErrorBound` is empty), so each bound here is
  proved by hand.
- **Maturity.** Flocq has twenty years of use, including CompCert's float
  semantics. FloatSpec is a port checked against it, not a replacement for it.

## Status notes

- *Is the rounding computable?* The IEEE binary operations in the port
  (`Bplus`, `Bmult`, `Bdiv`, `Bsqrt` in
  `FloatSpec/src/IEEE754/BinarySingleNaN.lean`) are ordinary computable
  definitions; `scripts/fixtures/GuidedDemo.lean` runs them, and
  CI runs it as `floatspec_demo`. What is `noncomputable` is the real-valued
  side: `round` on `ℝ`, `B2R` and this directory's `RN` and `toReal`, as in any
  specification over the reals. The examples here are about Lean's own
  executable `Float`.
- *Proof debt.* `scripts/audit_placeholders.sh` over `FloatSpec/` reports 0
  `sorry`, 0 `admit`, 0 `axiom` and 0 `native_decide` (checked Dec 28, 2026, on
  Lean and Mathlib v4.36.0), and `FloatSpec/docs/proof_debts.json` is
  empty.
- *Library gaps.* None blocked the examples. The glue they needed lives in
  `Basic.lean`: `toReal_zero`, `abs_toReal_le` (no `Float` exceeds the largest
  finite double), `format_toReal`, and the single-step lemmas.
- *Wrong specs or counterexamples.* None found.
