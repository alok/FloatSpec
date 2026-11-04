import FloatSpec.src.IEEE754.NativeFloat
import FloatSpec.src.Pff.Pff2Flocq

/-!
# Shared helpers for the worked examples

The worked examples under `FloatSpec/Examples` are about Lean's own `Float`
(IEEE 754 binary64), the type that `#eval` and compiled Lean code compute with.
They reach it through `FloatSpec.IEEE754.NativeFloat`, which proves that the
native `+`, `-`, `*`, `/` and `Float.sqrt` are correctly rounded over the reals,
and then reuse ported Flocq theorems about the rounding function.

This module collects the glue the examples share:

* `RN`, binary64 round-to-nearest-even on the reals, and `maxFinite`, the
  largest finite binary64 value;
* `format_toReal`: every native `Float` denotes a binary64 number;
* `add_step`, `sub_step`, `mul_step`: one native operation whose exact result is
  bounded by a power of two is correctly rounded, finite and obeys the same
  bound. Chaining them lets an algorithm be reasoned about as a chain of `RN`s;
* `RN_choice` and `ne_choice_symm`: the native rounding is Flocq's `Znearest`
  with the ties-to-even choice, which satisfies the symmetry hypothesis of
  Flocq's `Fast2Sum_correct` and `TwoSum_correct`.
-/

open FloatSpec.Core.FLT (FLT_exp)
open FloatSpec.IEEE754.BinarySingleNaN.Source (mode round_mode)
open FloatSpec.IEEE754.NativeFloat

-- As in `NativeFloat`: under Mathlib v4.36.0 `whnf` would otherwise unfold
-- `Real.lt` through `(2 : ℝ) ^ (1024 : ℤ)` and hit `maxRecDepth`.
attribute [local irreducible] Real.instLT

namespace FloatSpec.Examples

instance : Prec_gt_0 (53 : Int) := ⟨by norm_num⟩

/-- The binary64 format: radix 2, precision 53, smallest exponent `-1074`. -/
abbrev fmt (r : ℝ) : Prop :=
  FloatSpec.Core.Generic_fmt.generic_format 2 (FLT_exp (-1074) 53) r

/-- Binary64 rounding to nearest, ties to even, on the reals. -/
noncomputable abbrev RN (r : ℝ) : ℝ :=
  FloatSpec.Core.Generic_fmt.roundR 2 (FLT_exp (-1074) 53) (round_mode .mode_NE) r

/-- The largest finite binary64 value, `(2 ^ 53 - 1) * 2 ^ 971`. -/
noncomputable abbrev maxFinite : ℝ := (2 ^ 53 - 1) * 2 ^ (971 : ℤ)

/-- The ties-to-even choice function of `Znearest`. -/
def neChoice (t : Int) : Bool := !(decide (2 ∣ t))

theorem RN_choice :
    round_mode .mode_NE = FloatSpec.Core.Generic_fmt.Znearest neChoice := rfl

theorem ne_choice_symm (t : Int) : neChoice t = !neChoice (-(t + 1)) := by
  unfold neChoice
  by_cases h : (2 : Int) ∣ t
  · simp [h]; omega
  · simp [h]; omega

theorem two_zpow_le_maxFinite {k : ℤ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ maxFinite := by
  calc (2 : ℝ) ^ k ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
    _ = 2 ^ (52 : ℤ) * 2 ^ (971 : ℤ) := by
        rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    _ ≤ maxFinite := by
        unfold maxFinite
        exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) _)

/-- Every native `Float` denotes a binary64 number (infinities and NaN denote
`0`, which is one too). -/
theorem format_toReal (x : Float) : fmt (toReal x) := by
  have h := BinarySingleNaN.generic_format_B2R (toBinary x)
  simpa [fmt, toReal] using h

/-- No finite or infinite `Float` denotes a real above `maxFinite` in
magnitude. -/
theorem abs_toReal_le (x : Float) : |toReal x| ≤ maxFinite := by
  have h := BinarySingleNaN.abs_B2R_le_emax_minus_prec (toBinary x)
  have e : (2 : ℝ) ^ (1024 : ℤ) - 2 ^ (971 : ℤ) = maxFinite := by
    unfold maxFinite
    rw [sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)]
    norm_num
  simp only [FloatSpec.Core.Raux.bpow] at h
  rw [← e]
  convert h using 2 <;> rfl

@[simp] theorem toReal_zero : toReal (0 : Float) = 0 := by
  have h : toStandardFloat 0 = .S754_zero false := by decide +kernel
  rw [toReal_eq_SF2R, h]; rfl

theorem format_two_zpow {k : ℤ} (hk : -1074 ≤ k) : fmt ((2 : ℝ) ^ k) := by
  have h := FloatSpec.Core.Generic_fmt.generic_format_bpow 2 (FLT_exp (-1074) 53) k
    (by simp only [FloatSpec.Core.FLT.FLT_exp]; omega)
  simpa [fmt] using h

theorem RN_of_fmt {r : ℝ} (h : fmt r) : RN r = r :=
  FloatSpec.Core.Generic_fmt.round_generic 2 (FLT_exp (-1074) 53)
    (round_mode .mode_NE) r h

theorem abs_RN_le {r : ℝ} {k : ℤ} (hk : -1074 ≤ k) (h : |r| ≤ 2 ^ k) :
    |RN r| ≤ 2 ^ k :=
  FloatSpec.Core.Generic_fmt.abs_round_le_generic 2 (FLT_exp (-1074) 53)
    (round_mode .mode_NE) (format_two_zpow hk) h

/-! ## Interval arithmetic on powers of two -/

theorem abs_le_zpow_mono {u : ℝ} {k k' : ℤ} (h : |u| ≤ 2 ^ k) (hk : k ≤ k') :
    |u| ≤ 2 ^ k' :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) hk)

theorem abs_add_le_zpow {u v : ℝ} {k : ℤ} (hu : |u| ≤ 2 ^ k) (hv : |v| ≤ 2 ^ k) :
    |u + v| ≤ 2 ^ (k + 1) := by
  calc |u + v| ≤ |u| + |v| := abs_add_le u v
    _ ≤ 2 ^ k + 2 ^ k := add_le_add hu hv
    _ = 2 ^ (k + 1) := by rw [zpow_add_one₀ (two_ne_zero' ℝ)]; ring

theorem abs_sub_le_zpow {u v : ℝ} {k : ℤ} (hu : |u| ≤ 2 ^ k) (hv : |v| ≤ 2 ^ k) :
    |u - v| ≤ 2 ^ (k + 1) := by
  rw [sub_eq_add_neg]
  exact abs_add_le_zpow hu (by rwa [abs_neg])

theorem abs_add_le_zpow' {u v : ℝ} {k k' : ℤ} (hu : |u| ≤ 2 ^ k) (hv : |v| ≤ 2 ^ k)
    (h : k + 1 = k') : |u + v| ≤ 2 ^ k' :=
  h ▸ abs_add_le_zpow hu hv

theorem abs_sub_le_zpow' {u v : ℝ} {k k' : ℤ} (hu : |u| ≤ 2 ^ k) (hv : |v| ≤ 2 ^ k)
    (h : k + 1 = k') : |u - v| ≤ 2 ^ k' :=
  h ▸ abs_sub_le_zpow hu hv

/-! ## One native operation at a time -/

/-- A native addition whose exact result is at most `2 ^ k ≤ 2 ^ 1023` in
magnitude is correctly rounded, finite, and also at most `2 ^ k`. -/
theorem add_step {x y : Float} {k : ℤ} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hk : -1074 ≤ k) (hk' : k ≤ 1023) (h : |toReal x + toReal y| ≤ 2 ^ k) :
    toReal (x + y) = RN (toReal x + toReal y) ∧ (x + y).isFinite = true ∧
      |toReal (x + y)| ≤ 2 ^ k := by
  obtain ⟨he, hf⟩ := add_eq_round x y hx hy
    (round_abs_lt_of_abs_le (h.trans (two_zpow_le_maxFinite hk')))
  exact ⟨he, hf, he ▸ abs_RN_le hk h⟩

theorem sub_step {x y : Float} {k : ℤ} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hk : -1074 ≤ k) (hk' : k ≤ 1023) (h : |toReal x - toReal y| ≤ 2 ^ k) :
    toReal (x - y) = RN (toReal x - toReal y) ∧ (x - y).isFinite = true ∧
      |toReal (x - y)| ≤ 2 ^ k := by
  obtain ⟨he, hf⟩ := sub_eq_round x y hx hy
    (round_abs_lt_of_abs_le (h.trans (two_zpow_le_maxFinite hk')))
  exact ⟨he, hf, he ▸ abs_RN_le hk h⟩

theorem mul_step {x y : Float} {k : ℤ} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hk : -1074 ≤ k) (hk' : k ≤ 1023) (h : |toReal x * toReal y| ≤ 2 ^ k) :
    toReal (x * y) = RN (toReal x * toReal y) ∧ (x * y).isFinite = true ∧
      |toReal (x * y)| ≤ 2 ^ k := by
  obtain ⟨he, hf⟩ := mul_eq_round x y
    (round_abs_lt_of_abs_le (h.trans (two_zpow_le_maxFinite hk')))
  exact ⟨he, by rw [hf, hx, hy]; rfl, he ▸ abs_RN_le hk h⟩

end FloatSpec.Examples
