import FloatSpec.Examples.Basic

/-!
# The error of naive summation on Lean's `Float`

`fsum xs` adds a list of native floats left to right, the way
`xs.foldl (· + ·) 0` does at run time. The classical bound for this loop
(Wilkinson 1963; Higham, *Accuracy and Stability of Numerical Algorithms*,
§4.2) is

  `|fsum xs - Σ xs| ≤ ((1 + u) ^ n - 1) · Σ |xs|`, with `u = 2 ^ (-53)`,

where `n` is the length of the list and the sums on the right are exact real
sums. `fsum_error` proves it for the native `Float`, with no assumption beyond
finite inputs and a global no-overflow condition `(1 + u) ^ n · Σ |xs| ≤
maxFinite` that also guarantees the computed sum is finite.

Two facts carry the proof:

* the standard model for one native addition (`add_standard_model` in
  `NativeFloat`, from Flocq's `error_N_FLT`);
* subnormal sums are exact (`FLT_format_plus_small`, Flocq's
  `Plus_error.FLT_format_plus_small`), which removes the absolute
  underflow term from the standard model: for addition the error is purely
  relative, `|RN (x + y) - (x + y)| ≤ u · |x + y|` (`add_rel_error`).

Flocq has the ingredients but no summation theorem. In Rocq, LAProof (Kellison,
Appel, Tekriwal and Bindel, ARITH 2023) proves bounds of this kind on top of
Flocq and VCFloat; the Lean proof here is independent of it.
-/

open FloatSpec.IEEE754.BinarySingleNaN.Source (mode round_mode)
open FloatSpec.IEEE754.NativeFloat

-- As in `NativeFloat`: under Mathlib v4.36.0 `whnf` would otherwise unfold
-- `Real.lt` through `(2 : ℝ) ^ (1024 : ℤ)` and hit `maxRecDepth`.
attribute [local irreducible] Real.instLT

namespace FloatSpec.Examples

/-- The unit roundoff of binary64, `2 ^ (-53)`. -/
noncomputable abbrev u : ℝ := 2 ^ (-53 : ℤ)

theorem u_nonneg : 0 ≤ u := zpow_nonneg (by norm_num) _

/-- Rounding the sum of two binary64 numbers has a purely relative error: the
standard model's underflow term vanishes, because a sum in the subnormal range
is exact. -/
theorem add_rel_error {x y : ℝ} (hx : fmt x) (hy : fmt y) :
    |RN (x + y) - (x + y)| ≤ u * |x + y| := by
  by_cases hsmall : |x + y| ≤ FloatSpec.Core.Raux.bpow 2 (53 + -1074)
  · have hexact : fmt (x + y) :=
      FLT_format_plus_small 2 (-1074) 53 x y (by norm_num) hx hy hsmall
    rw [RN_of_fmt hexact, sub_self, abs_zero]
    exact mul_nonneg u_nonneg (abs_nonneg _)
  · rw [not_le] at hsmall
    have hbig : (2 : ℝ) ^ (-1021 : ℤ) < |x + y| := by
      simpa [FloatSpec.Core.Raux.bpow] using hsmall
    obtain ⟨ε, η, hε, hη, hεη, h⟩ := round_standard_model (x + y)
    rw [show RN (x + y) = (x + y) * (1 + ε) + η from h]
    rcases mul_eq_zero.mp hεη with h0 | h0
    · subst h0
      have hη' : |η| ≤ u * |x + y| := by
        calc |η| ≤ 2 ^ (-1075 : ℤ) := hη
          _ ≤ 2 ^ (-53 : ℤ) * 2 ^ (-1021 : ℤ) := by
              rw [← zpow_add₀ (two_ne_zero' ℝ)]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ u * |x + y| :=
              mul_le_mul_of_nonneg_left hbig.le u_nonneg
      simpa using hη'
    · subst h0
      have : (x + y) * (1 + ε) + 0 - (x + y) = (x + y) * ε := by ring
      rw [this, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hε (abs_nonneg _)

/-- Naive left-to-right summation of native floats. -/
def fsum (xs : List Float) : Float := xs.foldl (· + ·) 0

/-- The exact real sum of the values of a list of floats. -/
noncomputable def rsum (xs : List Float) : ℝ := (xs.map toReal).sum

/-- The exact real sum of the magnitudes. -/
noncomputable def asum (xs : List Float) : ℝ := (xs.map fun x => |toReal x|).sum

theorem asum_nonneg (xs : List Float) : 0 ≤ asum xs := by
  unfold asum
  exact List.sum_nonneg (by simp)

@[simp] theorem rsum_cons (x : Float) (xs : List Float) :
    rsum (x :: xs) = toReal x + rsum xs := by simp [rsum]

@[simp] theorem asum_cons (x : Float) (xs : List Float) :
    asum (x :: xs) = |toReal x| + asum xs := by simp [asum]

/-- The accumulator invariant of the summation loop. `acc` approximates the
exact partial sum `S` of `k` terms whose magnitudes sum to `A`. -/
theorem foldl_add_error (xs : List Float) :
    ∀ (acc : Float) (S A : ℝ) (k : ℕ),
      acc.isFinite = true → |S| ≤ A →
      |toReal acc - S| ≤ ((1 + u) ^ k - 1) * A →
      (∀ x ∈ xs, x.isFinite = true) →
      (1 + u) ^ (k + xs.length) * (A + asum xs) ≤ maxFinite →
      (xs.foldl (· + ·) acc).isFinite = true ∧
        |toReal (xs.foldl (· + ·) acc) - (S + rsum xs)| ≤
          ((1 + u) ^ (k + xs.length) - 1) * (A + asum xs) := by
  induction xs with
  | nil =>
      intro acc S A k hacc _ herr _ _
      refine ⟨hacc, ?_⟩
      simpa [rsum, asum] using herr
  | cons x xs ih =>
      intro acc S A k hacc hSA herr hfin hno
      have hx : x.isFinite = true := hfin x (by simp)
      have hpow1 : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith [u_nonneg])
      have hA0 : 0 ≤ A := (abs_nonneg _).trans hSA
      have hxs0 := asum_nonneg xs
      -- the accumulator is bounded by (1 + u) ^ k * A
      have hacc_le : |toReal acc| ≤ (1 + u) ^ k * A := by
        have := abs_sub_abs_le_abs_sub (toReal acc) S
        nlinarith [abs_nonneg S]
      have hr_le : |toReal acc + toReal x| ≤ (1 + u) ^ k * (A + |toReal x|) := by
        calc |toReal acc + toReal x| ≤ |toReal acc| + |toReal x| := abs_add_le _ _
          _ ≤ (1 + u) ^ k * A + (1 + u) ^ k * |toReal x| := by
              nlinarith [abs_nonneg (toReal x)]
          _ = (1 + u) ^ k * (A + |toReal x|) := by ring
      -- no overflow at this step
      have hmono : (1 + u) ^ k ≤ (1 + u) ^ (k + (x :: xs).length) :=
        pow_le_pow_right₀ (by linarith [u_nonneg]) (by simp)
      have hstep_le : |toReal acc + toReal x| ≤ maxFinite := by
        refine hr_le.trans (le_trans ?_ hno)
        simp only [asum_cons]
        have : A + |toReal x| ≤ A + (|toReal x| + asum xs) := by linarith
        exact mul_le_mul hmono this (by positivity) (by positivity)
      obtain ⟨heq, hfin'⟩ := add_eq_round acc x hacc hx (round_abs_lt_of_abs_le hstep_le)
      -- the new invariant
      have hrel := add_rel_error (format_toReal acc) (format_toReal x)
      have herr' : |toReal (acc + x) - (S + toReal x)| ≤
          ((1 + u) ^ (k + 1) - 1) * (A + |toReal x|) := by
        rw [heq]
        calc |RN (toReal acc + toReal x) - (S + toReal x)|
            ≤ |RN (toReal acc + toReal x) - (toReal acc + toReal x)| +
                |toReal acc - S| := by
              have := abs_add_le (RN (toReal acc + toReal x) - (toReal acc + toReal x))
                (toReal acc - S)
              convert this using 2; ring
          _ ≤ u * ((1 + u) ^ k * (A + |toReal x|)) + ((1 + u) ^ k - 1) * A := by
              gcongr
              exact hrel.trans (mul_le_mul_of_nonneg_left hr_le u_nonneg)
          _ ≤ ((1 + u) ^ (k + 1) - 1) * (A + |toReal x|) := by
              rw [pow_succ]
              nlinarith [abs_nonneg (toReal x), u_nonneg]
      have hSA' : |S + toReal x| ≤ A + |toReal x| :=
        (abs_add_le _ _).trans (by linarith)
      have hno' : (1 + u) ^ ((k + 1) + xs.length) * ((A + |toReal x|) + asum xs) ≤
          maxFinite := by
        have e1 : (k + 1) + xs.length = k + (x :: xs).length := by simp; omega
        rw [e1, add_assoc, ← asum_cons]
        exact hno
      obtain ⟨hF, hE⟩ := ih (acc + x) (S + toReal x) (A + |toReal x|) (k + 1)
        hfin' hSA' herr' (fun y hy => hfin y (by simp [hy])) hno'
      have e1 : (k + 1) + xs.length = k + (x :: xs).length := by simp; omega
      refine ⟨by simpa using hF, ?_⟩
      simp only [List.foldl_cons, rsum_cons, asum_cons]
      rw [e1] at hE
      convert hE using 2 <;> ring

/-- **The error of naive summation on native `Float`.** For a list of `n`
finite floats whose magnitudes sum to `A`, if `(1 + u) ^ n * A` does not exceed
the largest finite float, then `fsum xs` is finite and

  `|fsum xs - Σ xs| ≤ ((1 + u) ^ n - 1) * A`,  `u = 2 ^ (-53)`. -/
theorem fsum_error (xs : List Float) (hfin : ∀ x ∈ xs, x.isFinite = true)
    (hno : (1 + u) ^ xs.length * asum xs ≤ maxFinite) :
    (fsum xs).isFinite = true ∧
      |toReal (fsum xs) - rsum xs| ≤ ((1 + u) ^ xs.length - 1) * asum xs := by
  have h0 : toReal (0 : Float) = 0 := toReal_zero
  have := foldl_add_error xs 0 0 0 0 (by decide +kernel) (by simp) (by simp [h0]) hfin
    (by simpa using hno)
  simpa [fsum, h0] using this

end FloatSpec.Examples
