import FloatSpec.Examples.ErrorFree
import FloatSpec.Examples.Summation

/-!
# Compensated summation on Lean's `Float`

`sum2` is Ogita, Rump and Oishi's `Sum2` (*Accurate sum and dot product*, SIAM
J. Sci. Comput. 26(6), 2005), a cascade of `twoSum`s in the spirit of Kahan's
and Neumaier's compensated summation: it adds the list left to right as
`fsum` does, but collects the exact rounding error of every addition, computed
by `twoSum`, in a second accumulator, and adds it back at the end.

`sum2_error` proves the classical bound for it on the native `Float`:

  `|sum2 xs - Σ xs| ≤ u · |Σ xs| + (1 + u) · ((1 + u) ^ n - 1) ^ 2 · Σ |xs|`.

The first term is the unavoidable error of rounding the exact sum once. The
second is quadratic in `u`: the result is as accurate as if the sum had been
computed in twice the working precision and then rounded. Compare
`fsum_error`, whose bound is linear in `u`. The hypothesis
`(1 + u) ^ (2 * n) * Σ |xs| ≤ 2 ^ 1018` keeps every intermediate in the range
where `twoSum_exact` applies.

Ogita, Rump and Oishi state the second term as `γ_{n-1} ^ 2 · Σ |xs|`, with
`γ_k = k u / (1 - k u)`; the bound here is slightly weaker in the constant
(`n` steps instead of `n - 1`, and a factor `1 + u`) and has the same shape.
-/

open FloatSpec.IEEE754.BinarySingleNaN.Source (mode round_mode)
open FloatSpec.IEEE754.NativeFloat

-- As in `NativeFloat`: under Mathlib v4.36.0 `whnf` would otherwise unfold
-- `Real.lt` through `(2 : ℝ) ^ (1024 : ℤ)` and hit `maxRecDepth`.
attribute [local irreducible] Real.instLT

namespace FloatSpec.Examples

/-- One step of `Sum2`: add `x` to the running sum with `twoSum` and add the
rounding error to the running correction. -/
def sum2Step (st : Float × Float) (x : Float) : Float × Float :=
  let p := twoSum st.1 x
  (p.1, st.2 + p.2)

/-- Ogita–Rump–Oishi `Sum2`. -/
def sum2 (xs : List Float) : Float :=
  let st := xs.foldl sum2Step (0, 0)
  st.1 + st.2

theorem one_le_one_add_u_pow (k : ℕ) : 1 ≤ (1 + u) ^ k :=
  one_le_pow₀ (by linarith [u_nonneg])

theorem one_add_u_pow_mono {k l : ℕ} (h : k ≤ l) : (1 + u) ^ k ≤ (1 + u) ^ l :=
  pow_le_pow_right₀ (by linarith [u_nonneg]) h

/-- The loop invariant of `Sum2`. After `k` steps over terms whose magnitudes
sum to `A` and whose exact sum is `S`, the running sum is `s`, the running
correction is `c`, and the exact sum of the rounding errors so far is `E`, of
total magnitude `B`:

* `s + E = S` exactly (the error-free transformation);
* `c` approximates `E` like a naive sum: `|c - E| ≤ ((1 + u) ^ k - 1) * B`;
* `|s| ≤ (1 + u) ^ k * A` and `B ≤ ((1 + u) ^ k - 1) * A`. -/
theorem foldl_sum2Step (xs : List Float) :
    ∀ (s c : Float) (S A E B : ℝ) (k : ℕ),
      s.isFinite = true → c.isFinite = true →
      toReal s + E = S → |E| ≤ B →
      |toReal c - E| ≤ ((1 + u) ^ k - 1) * B →
      |toReal s| ≤ (1 + u) ^ k * A →
      0 ≤ A → B ≤ ((1 + u) ^ k - 1) * A →
      (∀ x ∈ xs, x.isFinite = true) →
      (1 + u) ^ (2 * (k + xs.length)) * (A + asum xs) ≤ 2 ^ (1018 : ℤ) →
      ∃ E' B' : ℝ,
        (xs.foldl sum2Step (s, c)).1.isFinite = true ∧
        (xs.foldl sum2Step (s, c)).2.isFinite = true ∧
        toReal (xs.foldl sum2Step (s, c)).1 + E' = S + rsum xs ∧
        |E'| ≤ B' ∧
        |toReal (xs.foldl sum2Step (s, c)).2 - E'| ≤
          ((1 + u) ^ (k + xs.length) - 1) * B' ∧
        |toReal (xs.foldl sum2Step (s, c)).1| ≤
          (1 + u) ^ (k + xs.length) * (A + asum xs) ∧
        B' ≤ ((1 + u) ^ (k + xs.length) - 1) * (A + asum xs) := by
  induction xs with
  | nil =>
      intro s c S A E B k hs hc hsE hEB hcE hsA _ hBA _ _
      exact ⟨E, B, by simpa using hs, by simpa using hc, by simpa [rsum] using hsE, hEB,
        by simpa using hcE, by simpa [asum] using hsA, by simpa [asum] using hBA⟩
  | cons x xs ih =>
      intro s c S A E B k hs hc hsE hEB hcE hsA hA0 hBA hfin hno
      have hx : x.isFinite = true := hfin x (by simp)
      have hxs0 := asum_nonneg xs
      set P := (1 + u) ^ k with hP
      have hP1 : 1 ≤ P := one_le_one_add_u_pow k
      have hB0 : 0 ≤ B := (abs_nonneg _).trans hEB
      -- everything is below 2 ^ 1018
      have hbig : (1 + u) ^ (k + 1) * (A + |toReal x|) ≤ 2 ^ (1018 : ℤ) := by
        refine le_trans ?_ hno
        simp only [asum_cons, List.length_cons]
        apply mul_le_mul (one_add_u_pow_mono (by omega)) (by linarith) (by positivity)
          (by positivity)
      have hx_le : |toReal x| ≤ 2 ^ (1018 : ℤ) := by
        refine le_trans ?_ hbig
        have := one_le_one_add_u_pow (k + 1)
        nlinarith [abs_nonneg (toReal x)]
      have hs_le : |toReal s| ≤ 2 ^ (1018 : ℤ) := by
        refine hsA.trans (le_trans ?_ hbig)
        have := one_add_u_pow_mono (show k ≤ k + 1 by omega)
        nlinarith [abs_nonneg (toReal x)]
      -- the twoSum step
      obtain ⟨h1F, h2F, hexact⟩ := twoSum_exact s x hs hx hs_le hx_le
      set s' := (twoSum s x).1
      set e := (twoSum s x).2
      -- s' is the rounded sum, so e is the rounding error
      have hs' : toReal s' = RN (toReal s + toReal x) := by
        have := add_step (k := 1019) hs hx (by norm_num) (by norm_num)
          (abs_add_le_zpow' hs_le hx_le (by norm_num))
        exact this.1
      have hrel := add_rel_error (format_toReal s) (format_toReal x)
      have he_eq : toReal e = (toReal s + toReal x) - RN (toReal s + toReal x) := by
        rw [← hs']; linarith
      have hr_le : |toReal s + toReal x| ≤ P * (A + |toReal x|) := by
        calc |toReal s + toReal x| ≤ |toReal s| + |toReal x| := abs_add_le _ _
          _ ≤ P * A + P * |toReal x| := by nlinarith [abs_nonneg (toReal x)]
          _ = P * (A + |toReal x|) := by ring
      have he_le : |toReal e| ≤ u * (P * (A + |toReal x|)) := by
        rw [he_eq, abs_sub_comm]
        exact hrel.trans (mul_le_mul_of_nonneg_left hr_le u_nonneg)
      have hs'_le : |toReal s'| ≤ (1 + u) ^ (k + 1) * (A + |toReal x|) := by
        rw [hs', pow_succ]
        have h := abs_sub_abs_le_abs_sub (RN (toReal s + toReal x)) (toReal s + toReal x)
        nlinarith [u_nonneg]
      -- the correction step c + e
      have hc_le : |toReal c| ≤ P * B := by
        have := abs_sub_abs_le_abs_sub (toReal c) E
        nlinarith
      have hce_le : |toReal c + toReal e| ≤ (1 + u) ^ (2 * (k + 1)) * (A + |toReal x|) := by
        have hBA' : B ≤ P * A := by nlinarith
        have hu1 : u ≤ 1 := by
          unfold u; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        calc |toReal c + toReal e| ≤ |toReal c| + |toReal e| := abs_add_le _ _
          _ ≤ P * (P * A) + u * (P * (A + |toReal x|)) := by
              gcongr
              exact hc_le.trans (mul_le_mul_of_nonneg_left hBA' (by linarith))
          _ ≤ (P * (1 + u)) * (P * (1 + u)) * (A + |toReal x|) := by
              have hX := abs_nonneg (toReal x)
              have hAX : 0 ≤ A + |toReal x| := by linarith
              have hP0 : 0 ≤ P := by linarith
              have h2P : 0 ≤ 2 * P - 1 := by linarith
              linarith [mul_nonneg (mul_nonneg hP0 hP0) hX,
                mul_nonneg (mul_nonneg (mul_nonneg u_nonneg hP0) hAX) h2P,
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg u_nonneg u_nonneg) hP0) hP0) hAX]
          _ = (1 + u) ^ (2 * (k + 1)) * (A + |toReal x|) := by
              rw [hP, ← pow_succ, ← pow_add]; ring_nf
      have hce_max : |toReal c + toReal e| ≤ maxFinite := by
        refine hce_le.trans (le_trans ?_ (two_zpow_le_maxFinite (by norm_num : (1018 : ℤ) ≤ 1023)))
        refine le_trans ?_ hno
        simp only [asum_cons, List.length_cons]
        apply mul_le_mul (one_add_u_pow_mono (by omega)) (by linarith) (by positivity)
          (by positivity)
      obtain ⟨hce, hceF⟩ := add_eq_round c e hc h2F (round_abs_lt_of_abs_le hce_max)
      -- the new invariant
      have hrel2 := add_rel_error (format_toReal c) (format_toReal e)
      have hcE' : |toReal (c + e) - (E + toReal e)| ≤
          ((1 + u) ^ (k + 1) - 1) * (B + |toReal e|) := by
        rw [hce]
        calc |RN (toReal c + toReal e) - (E + toReal e)|
            ≤ |RN (toReal c + toReal e) - (toReal c + toReal e)| + |toReal c - E| := by
              have := abs_add_le (RN (toReal c + toReal e) - (toReal c + toReal e))
                (toReal c - E)
              convert this using 2; ring
          _ ≤ u * (|E| + |toReal c - E| + |toReal e|) + (P - 1) * B := by
              gcongr
              refine hrel2.trans (mul_le_mul_of_nonneg_left ?_ u_nonneg)
              have := abs_add_le (toReal c - E + E) (toReal e)
              have h2 := abs_add_le (toReal c - E) E
              simp only [sub_add_cancel] at this h2
              linarith [abs_nonneg E]
          _ ≤ ((1 + u) ^ (k + 1) - 1) * (B + |toReal e|) := by
              rw [pow_succ, ← hP]
              have hP1' : 0 ≤ P - 1 := sub_nonneg.mpr hP1
              have hE' := abs_nonneg (toReal e)
              linarith [mul_le_mul_of_nonneg_left hEB u_nonneg,
                mul_le_mul_of_nonneg_left hcE u_nonneg,
                mul_nonneg (mul_nonneg u_nonneg hP1') hE', mul_nonneg hP1' hE']
      have hEB' : |E + toReal e| ≤ B + |toReal e| := (abs_add_le _ _).trans (by linarith)
      have hBA' : B + |toReal e| ≤ ((1 + u) ^ (k + 1) - 1) * (A + |toReal x|) := by
        rw [pow_succ, ← hP]
        linarith [mul_nonneg (sub_nonneg.mpr hP1) (abs_nonneg (toReal x))]
      have hsE' : toReal s' + (E + toReal e) = S + toReal x := by
        linarith
      have hno' : (1 + u) ^ (2 * ((k + 1) + xs.length)) * ((A + |toReal x|) + asum xs) ≤
          2 ^ (1018 : ℤ) := by
        have e1 : (k + 1) + xs.length = k + (x :: xs).length := by simp; omega
        rw [e1, add_assoc, ← asum_cons]
        exact hno
      obtain ⟨E', B', h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih s' (c + e) (S + toReal x) (A + |toReal x|) (E + toReal e) (B + |toReal e|)
          (k + 1) h1F hceF hsE' hEB' hcE' hs'_le (by positivity) hBA'
          (fun y hy => hfin y (by simp [hy])) hno'
      have e1 : (k + 1) + xs.length = k + (x :: xs).length := by simp; omega
      rw [e1] at h5 h6 h7
      refine ⟨E', B', ?_, ?_, ?_, h4, ?_, ?_, ?_⟩
      · simpa [sum2Step] using h1
      · simpa [sum2Step] using h2
      · simp only [List.foldl_cons, rsum_cons]
        have : S + toReal x + rsum xs = S + (toReal x + rsum xs) := by ring
        simpa [sum2Step, this] using h3
      · simpa [sum2Step] using h5
      · simp only [List.foldl_cons, asum_cons]
        have : A + |toReal x| + asum xs = A + (|toReal x| + asum xs) := by ring
        simpa [sum2Step, this] using h6
      · simp only [asum_cons]
        have : A + |toReal x| + asum xs = A + (|toReal x| + asum xs) := by ring
        rw [← this]; exact h7

/-- **Compensated summation on native `Float` is accurate to twice the working
precision.** -/
theorem sum2_error (xs : List Float) (hfin : ∀ x ∈ xs, x.isFinite = true)
    (hno : (1 + u) ^ (2 * xs.length) * asum xs ≤ 2 ^ (1018 : ℤ)) :
    (sum2 xs).isFinite = true ∧
      |toReal (sum2 xs) - rsum xs| ≤
        u * |rsum xs| + (1 + u) * ((1 + u) ^ xs.length - 1) ^ 2 * asum xs := by
  have h0 : toReal (0 : Float) = 0 := toReal_zero
  obtain ⟨E, B, hsF, hcF, hsE, hEB, hcE, hsA, hBA⟩ :=
    foldl_sum2Step xs 0 0 0 0 0 0 0 (by decide +kernel) (by decide +kernel)
      (by simp [h0]) (by simp) (by simp [h0]) (by simp [h0]) le_rfl (by simp) hfin
      (by simpa using hno)
  simp only [zero_add] at hsE hsA hBA hcE
  set s := (xs.foldl sum2Step (0, 0)).1
  set c := (xs.foldl sum2Step (0, 0)).2
  set n := xs.length
  have hA0 := asum_nonneg xs
  have hPn : 1 ≤ (1 + u) ^ n := one_le_one_add_u_pow n
  -- no overflow in the final addition
  have hfinal_le : |toReal s + toReal c| ≤ maxFinite := by
    have hbound : (1 + u) ^ (2 * n) * asum xs ≤ 2 ^ (1018 : ℤ) := hno
    have hc_le : |toReal c| ≤ (1 + u) ^ n * B := by
      have := abs_sub_abs_le_abs_sub (toReal c) E
      nlinarith
    have hP2 : (1 + u) ^ (2 * n) = (1 + u) ^ n * (1 + u) ^ n := by rw [two_mul, pow_add]
    have hB' : B ≤ (1 + u) ^ n * asum xs := by nlinarith
    have h1 : |toReal s| + |toReal c| ≤ 2 * 2 ^ (1018 : ℤ) := by
      have hPP : (1 + u) ^ n ≤ (1 + u) ^ (2 * n) := one_add_u_pow_mono (by omega)
      have hs2 : |toReal s| ≤ 2 ^ (1018 : ℤ) :=
        hsA.trans (le_trans (mul_le_mul_of_nonneg_right hPP hA0) hno)
      have hc2 : |toReal c| ≤ 2 ^ (1018 : ℤ) := by
        refine hc_le.trans (le_trans ?_ hno)
        rw [hP2, mul_assoc]
        exact mul_le_mul_of_nonneg_left hB' (by linarith)
      linarith
    have h2 : 2 * (2 : ℝ) ^ (1018 : ℤ) ≤ maxFinite := by
      calc 2 * (2 : ℝ) ^ (1018 : ℤ) = 2 ^ ((1018 : ℤ) + 1) := by
            rw [zpow_add_one₀ (two_ne_zero' ℝ)]; ring
        _ ≤ maxFinite := two_zpow_le_maxFinite (by norm_num)
    exact (abs_add_le _ _).trans (h1.trans h2)
  obtain ⟨hres, hresF⟩ := add_eq_round s c hsF hcF (round_abs_lt_of_abs_le hfinal_le)
  refine ⟨by simpa [sum2] using hresF, ?_⟩
  have hrel := add_rel_error (format_toReal s) (format_toReal c)
  have hS : rsum xs = toReal s + E := by linarith
  show |toReal (s + c) - rsum xs| ≤ _
  rw [hres, hS]
  have hcE' : |toReal c - E| ≤ ((1 + u) ^ n - 1) ^ 2 * asum xs := by
    calc |toReal c - E| ≤ ((1 + u) ^ n - 1) * B := hcE
      _ ≤ ((1 + u) ^ n - 1) * (((1 + u) ^ n - 1) * asum xs) :=
          mul_le_mul_of_nonneg_left hBA (by linarith)
      _ = ((1 + u) ^ n - 1) ^ 2 * asum xs := by ring
  calc |RN (toReal s + toReal c) - (toReal s + E)|
      ≤ |RN (toReal s + toReal c) - (toReal s + toReal c)| + |toReal c - E| := by
        have := abs_add_le (RN (toReal s + toReal c) - (toReal s + toReal c)) (toReal c - E)
        convert this using 2; ring
    _ ≤ u * (|toReal s + E| + |toReal c - E|) + |toReal c - E| := by
        gcongr
        refine hrel.trans (mul_le_mul_of_nonneg_left ?_ u_nonneg)
        have := abs_add_le (toReal s + E) (toReal c - E)
        convert this using 2; ring
    _ = u * |toReal s + E| + (1 + u) * |toReal c - E| := by ring
    _ ≤ u * |toReal s + E| + (1 + u) * (((1 + u) ^ n - 1) ^ 2 * asum xs) := by
        gcongr
    _ = u * |toReal s + E| + (1 + u) * ((1 + u) ^ n - 1) ^ 2 * asum xs := by ring

end FloatSpec.Examples
