import FloatSpec.Examples.Basic

/-!
# Exact floating-point arithmetic on Lean's `Float`

Three classical facts, proved about the native `Float` operators rather than
about an abstract rounding function:

* **Sterbenz's lemma** (1974): if `y / 2 ≤ x ≤ 2 * y`, the native `x - y` is
  exact. (`sub_exact_of_sterbenz`)
* **Fast2Sum** (Dekker 1971): if `|b| ≤ |a|`, `s := a + b` and
  `e := b + (a - s)` satisfy `s + e = a + b` exactly. (`fast2Sum_exact`)
* **TwoSum** (Knuth, Møller 1965): the six-operation version needs no ordering
  of `a` and `b`. (`twoSum_exact`)

The last two are *error-free transformations*: the rounding error of a floating
point sum is itself a floating-point number, and a few more floating-point
operations compute it. They are the building block of compensated summation,
double-double arithmetic and accurate dot products.

The real-number content is Flocq's: `sterbenz` (`Prop/Sterbenz.v`),
`Fast2Sum_correct` and `TwoSum_correct` (`Pff/Pff2Flocq.v`, from Boldo's Pff
library), ported to Lean in `FloatSpec/src/Prop/Sterbenz.lean` and
`FloatSpec/src/Pff/Pff2Flocq.lean`. What is new here is the connection to the
executable `Float`: each native step is shown to be one correctly rounded
operation, with an explicit no-overflow argument, so the Flocq theorems apply
to code that runs.

The no-overflow hypotheses are crude: inputs at most `2 ^ 1018` (TwoSum) or
`2 ^ 1020` (Fast2Sum) in magnitude, which excludes the top binades of binary64.
They come from bounding each intermediate by a power of two; a sharper argument
would allow larger inputs.
-/

open FloatSpec.Core.FLT (FLT_exp)
open FloatSpec.IEEE754.BinarySingleNaN.Source (mode round_mode)
open FloatSpec.IEEE754.NativeFloat

-- As in `NativeFloat`: under Mathlib v4.36.0 `whnf` would otherwise unfold
-- `Real.lt` through `(2 : ℝ) ^ (1024 : ℤ)` and hit `maxRecDepth`.
attribute [local irreducible] Real.instLT

namespace FloatSpec.Examples

/-! ## Sterbenz's lemma -/

/-- **Sterbenz's lemma for native `Float`.** If `y / 2 ≤ x ≤ 2 * y`, then the
native subtraction `x - y` is exact (and finite). -/
theorem sub_exact_of_sterbenz (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : toReal y / 2 ≤ toReal x ∧ toReal x ≤ 2 * toReal y) :
    toReal (x - y) = toReal x - toReal y ∧ (x - y).isFinite = true := by
  have hfmt : fmt (toReal x - toReal y) :=
    sterbenz 2 (FLT_exp (-1074) 53) (toReal x) (toReal y)
      (format_toReal x) (format_toReal y) (by norm_num) h
  have hxy : |toReal x - toReal y| ≤ maxFinite := by
    have hy0 : 0 ≤ toReal y := by linarith [h.1, h.2]
    have hx0 : 0 ≤ toReal x := by linarith [h.1]
    have hxm := abs_toReal_le x
    have hym := abs_toReal_le y
    rw [abs_of_nonneg hx0] at hxm
    rw [abs_of_nonneg hy0] at hym
    generalize maxFinite = M at hxm hym ⊢
    rw [abs_le]; constructor <;> linarith
  obtain ⟨he, hf⟩ := sub_eq_round x y hx hy (round_abs_lt_of_abs_le hxy)
  exact ⟨he.trans (RN_of_fmt hfmt), hf⟩

/-! ## Fast2Sum -/

/-- Dekker's Fast2Sum on native floats: `(a + b, b + (a - (a + b)))`. -/
def fast2Sum (a b : Float) : Float × Float :=
  let s := a + b
  (s, b + (a - s))

/-- **Fast2Sum is exact on native `Float`.** If `|b| ≤ |a| ≤ 2 ^ 1020`, both
outputs are finite and their real sum is exactly `a + b`. -/
theorem fast2Sum_exact (a b : Float) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hA : |toReal a| ≤ 2 ^ (1020 : ℤ)) (hba : |toReal b| ≤ |toReal a|) :
    (fast2Sum a b).1.isFinite = true ∧ (fast2Sum a b).2.isFinite = true ∧
      toReal (fast2Sum a b).1 + toReal (fast2Sum a b).2 = toReal a + toReal b := by
  have hB : |toReal b| ≤ 2 ^ (1020 : ℤ) := hba.trans hA
  -- s = a + b
  obtain ⟨hs, hsF, hsB⟩ := add_step (k := 1021) ha hb (by norm_num) (by norm_num)
    (abs_add_le_zpow' hA hB (by norm_num))
  -- z = a - s
  obtain ⟨hz, hzF, hzB⟩ := sub_step (k := 1022) ha hsF (by norm_num) (by norm_num)
    (abs_sub_le_zpow' (abs_le_zpow_mono hA (by norm_num)) hsB (by norm_num))
  -- e = b + z
  obtain ⟨he, heF, -⟩ := add_step (k := 1023) hb hzF (by norm_num) (by norm_num)
    (abs_add_le_zpow' (abs_le_zpow_mono hB (by norm_num)) hzB (by norm_num))
  refine ⟨hsF, heF, ?_⟩
  have key := Fast2Sum_correct (-1074) 53 neChoice (by norm_num)
    (by norm_num) ne_choice_symm (toReal a) (toReal b)
    (format_toReal a) (format_toReal b) hba
  simp only [fast2Sum]
  rw [he, hz, hs]
  exact key

/-! ## TwoSum -/

/-- Knuth's TwoSum on native floats. The second component is the rounding
error of the first. -/
def twoSum (a b : Float) : Float × Float :=
  let s := a + b
  let bb := s - a
  let ab := s - bb
  let da := a - ab
  let db := b - bb
  (s, da + db)

/-- **TwoSum is exact on native `Float`.** For finite `a` and `b` of magnitude
at most `2 ^ 1018`, both outputs of `twoSum a b` are finite and
`toReal s + toReal e = toReal a + toReal b`: `e` is exactly the rounding error
of `s = a + b`. No ordering of `a` and `b` is required. -/
theorem twoSum_exact (a b : Float) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hA : |toReal a| ≤ 2 ^ (1018 : ℤ)) (hB : |toReal b| ≤ 2 ^ (1018 : ℤ)) :
    (twoSum a b).1.isFinite = true ∧ (twoSum a b).2.isFinite = true ∧
      toReal (twoSum a b).1 + toReal (twoSum a b).2 = toReal a + toReal b := by
  -- s = a + b
  obtain ⟨hs, hsF, hsB⟩ := add_step (k := 1019) ha hb (by norm_num) (by norm_num)
    (abs_add_le_zpow' hA hB (by norm_num))
  -- bb = s - a
  obtain ⟨hbb, hbbF, hbbB⟩ := sub_step (k := 1020) hsF ha (by norm_num) (by norm_num)
    (abs_sub_le_zpow' hsB (abs_le_zpow_mono hA (by norm_num)) (by norm_num))
  -- ab = s - bb
  obtain ⟨hab, habF, habB⟩ := sub_step (k := 1021) hsF hbbF (by norm_num) (by norm_num)
    (abs_sub_le_zpow' (abs_le_zpow_mono hsB (by norm_num)) hbbB (by norm_num))
  -- da = a - ab
  obtain ⟨hda, hdaF, hdaB⟩ := sub_step (k := 1022) ha habF (by norm_num) (by norm_num)
    (abs_sub_le_zpow' (abs_le_zpow_mono hA (by norm_num)) habB (by norm_num))
  -- db = b - bb
  obtain ⟨hdb, hdbF, hdbB⟩ := sub_step (k := 1021) hb hbbF (by norm_num) (by norm_num)
    (abs_sub_le_zpow' (abs_le_zpow_mono hB (by norm_num)) hbbB (by norm_num))
  -- e = da + db
  obtain ⟨he, heF, -⟩ := add_step (k := 1023) hdaF hdbF (by norm_num) (by norm_num)
    (abs_add_le_zpow' hdaB (abs_le_zpow_mono hdbB (by norm_num)) (by norm_num))
  refine ⟨hsF, heF, ?_⟩
  have key := TwoSum_correct (-1074) 53 neChoice (by norm_num)
    (by norm_num) ne_choice_symm (toReal a) (toReal b)
    (format_toReal a) (format_toReal b)
  simp only [twoSum]
  rw [he, hda, hdb, hab, hbb, hs]
  exact key

end FloatSpec.Examples
