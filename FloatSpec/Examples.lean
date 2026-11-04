import FloatSpec.Examples.Basic
import FloatSpec.Examples.ErrorFree
import FloatSpec.Examples.TwoProduct
import FloatSpec.Examples.Summation
import FloatSpec.Examples.CompensatedSum
import FloatSpec.Examples.Demo

/-!
# Worked examples on Lean's native `Float`

Fully proved theorems about code that runs, built from FloatSpec's port of
Flocq and its bridge to Lean's `Float.Model`:

* `FloatSpec.Examples.sub_exact_of_sterbenz`: Sterbenz's lemma;
* `FloatSpec.Examples.fast2Sum_exact`, `FloatSpec.Examples.twoSum_exact`: the
  rounding error of a sum is computed exactly;
* `FloatSpec.Examples.twoProduct_exact`: Dekker's exact product without FMA;
* `FloatSpec.Examples.fsum_error`: the error bound of naive summation;
* `FloatSpec.Examples.sum2_error`: compensated summation is accurate to twice
  the working precision.

See `FloatSpec/Examples/README.md` for what each one states and what it does
not.
-/
