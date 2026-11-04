import FloatSpec.Examples.CompensatedSum
import FloatSpec.Examples.TwoProduct

/-!
# The worked examples on concrete numbers

Every `example` below is evaluated by the Lean kernel (`decide +kernel`),
through Lean's logical model of `Float`, so it is a theorem, not a test run.
The `#eval` lines run the same functions as compiled code, which calls the C
floating-point operators; that the two agree is part of what Lean trusts about
its compiler and runtime, not something proved here.
-/

namespace FloatSpec.Examples.Demo

open FloatSpec.Examples

/-! ## Rounding loses information... -/

/-- `1` is below half an ulp of `10 ^ 16`, so it vanishes. -/
example : (1e16 : Float) + 1 = 1e16 := by decide +kernel

/-- Naive summation of `[10 ^ 16, 1, -10 ^ 16]` returns `0`; the exact sum is
`1`. `fsum_error` bounds this error by `((1 + u) ^ 3 - 1) * (2 * 10 ^ 16 + 1)`,
about `6.7`. -/
example : fsum [1e16, 1, -1e16] = 0 := by decide +kernel

/-! ## ...and error-free transformations get it back -/

/-- `twoSum` returns the rounded sum and its exact rounding error
(`twoSum_exact`). -/
example : twoSum 1e16 1 = (1e16, 1) := by decide +kernel

/-- Compensated summation returns the exact sum here (`sum2_error`). -/
example : sum2 [1e16, 1, -1e16] = 1 := by decide +kernel

/-- `(1 + 2 ^ (-52)) ^ 2 = 1 + 2 ^ (-51) + 2 ^ (-104)`. The native product
rounds the last term away; `twoProduct` recovers it, with no FMA
(`twoProduct_exact`). -/
example : twoProduct 1.0000000000000002 1.0000000000000002 =
    (1.0000000000000004, 4.930380657631324e-32) := by decide +kernel

#eval twoSum 1e16 1
#eval (fsum [1e16, 1, -1e16], sum2 [1e16, 1, -1e16])
-- `Float`'s `toString` prints six decimals, so scale to show the exact values:
-- `r = 1 + 2 ^ (-51)` and `e = 2 ^ (-104)`.
#eval let p := twoProduct 1.0000000000000002 1.0000000000000002
  (Float.scaleB (p.1 - 1) 51, Float.scaleB p.2 104)

end FloatSpec.Examples.Demo
