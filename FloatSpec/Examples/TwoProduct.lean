import FloatSpec.Examples.Basic

/-!
# The exact product of two `Float`s, without FMA

Lean 4's `Float` has no fused multiply-add. Dekker's 1971 `TwoProduct`
computes the rounding error of a floating-point product anyway, using
Veltkamp's splitting: each factor is split into a high half `h` and a low half
`t` of at most 26 significant bits, so that the four partial products `h * h'`,
`h * t'`, `t * h'` and `t * t'` are computed exactly, and the error of
`r := x * y` is recovered by three exact subtractions and additions.

`twoProduct_exact` proves this about the native operators: for finite `a` and
`b` with `|a| ≤ 2 ^ p`, `|b| ≤ 2 ^ q`, `0 ≤ p, q ≤ 992` and `p + q ≤ 959`,

* both outputs are finite;
* if `a * b = 0` or `|a * b| ≥ 2 ^ (-969)`, then `r + e = a * b` exactly;
* in every case `|a * b - (r + e)| ≤ 7 / 2 * 2 ^ (-1074)`.

The real-number theorem is Flocq's `Pff2Flocq.Dekker` (from Boldo's Pff
library), ported in `FloatSpec/src/Pff/Pff2Flocq.lean`. This file adds the
splitting constant `134217729 = 2 ^ 27 + 1` as an executable `Float`, the
no-overflow argument for each of the seventeen native operations, and the
transfer to `Float`. The bounds on `p` and `q` come from crude power-of-two
estimates of the intermediates and are not sharp.

The source writes the first correction step as `-r + x1y1`; here it is
`x1y1 - r`, the same real number, which avoids native negation (which
`NativeFloat` does not relate to the reals).
-/

open FloatSpec.IEEE754.BinarySingleNaN.Source (mode round_mode)
open FloatSpec.IEEE754.NativeFloat

-- As in `NativeFloat`: under Mathlib v4.36.0 `whnf` would otherwise unfold
-- `Real.lt` through `(2 : ℝ) ^ (1024 : ℤ)` and hit `maxRecDepth`.
attribute [local irreducible] Real.instLT

namespace FloatSpec.Examples

/-- Veltkamp's splitting constant for binary64, `2 ^ 27 + 1`. -/
def splitter : Float := 134217729

theorem splitter_isFinite : splitter.isFinite = true := by decide +kernel

theorem toStandardFloat_splitter :
    toStandardFloat splitter = .S754_finite false 4503599660924928 (-25) := by decide +kernel

theorem toReal_splitter : toReal splitter = FloatSpec.Core.Raux.bpow 2 27 + 1 := by
  rw [toReal_eq_SF2R, toStandardFloat_splitter]
  norm_num [SF2R, FloatSpec.Core.Defs.F2R, FloatSpec.Core.Raux.bpow]

theorem abs_toReal_splitter : |toReal splitter| ≤ 2 ^ (28 : ℤ) := by
  rw [toReal_splitter]
  norm_num [FloatSpec.Core.Raux.bpow]

/-- Dekker's TwoProduct on native floats. Returns `(r, e)` with `r = a * b`
rounded and `e` its rounding error. -/
def twoProduct (a b : Float) : Float × Float :=
  let px := a * splitter
  let qx := a - px
  let hx := qx + px
  let tx := a - hx
  let py := b * splitter
  let qy := b - py
  let hy := qy + py
  let ty := b - hy
  let r := a * b
  let t1 := hx * hy - r
  let t2 := t1 + hx * ty
  let t3 := t2 + tx * hy
  (r, t3 + tx * ty)

/-- The four Veltkamp steps that split one factor, with crude bounds. -/
theorem split_steps {a : Float} {p : ℤ} (ha : a.isFinite = true) (hp0 : 0 ≤ p)
    (hp : p ≤ 992) (hA : |toReal a| ≤ 2 ^ p) :
    let px := a * splitter
    let qx := a - px
    let hx := qx + px
    let tx := a - hx
    toReal px = RN (toReal a * toReal splitter) ∧
    toReal qx = RN (toReal a - toReal px) ∧
    toReal hx = RN (toReal qx + toReal px) ∧
    toReal tx = RN (toReal a - toReal hx) ∧
    hx.isFinite = true ∧ tx.isFinite = true ∧
    |toReal hx| ≤ 2 ^ (p + 30) ∧ |toReal tx| ≤ 2 ^ (p + 31) := by
  intro px qx hx tx
  have hprod : |toReal a * toReal splitter| ≤ 2 ^ (p + 28) := by
    rw [abs_mul, zpow_add₀ (two_ne_zero' ℝ)]
    exact mul_le_mul hA abs_toReal_splitter (abs_nonneg _) (zpow_nonneg (by norm_num) _)
  obtain ⟨hpx, hpxF, hpxB⟩ := mul_step (k := p + 28) ha splitter_isFinite (by omega)
    (by omega) hprod
  obtain ⟨hqx, hqxF, hqxB⟩ := sub_step (k := p + 29) ha hpxF (by omega) (by omega)
    (by
      have := abs_sub_le_zpow (abs_le_zpow_mono hA (by omega : p ≤ p + 28)) hpxB
      simpa [add_assoc] using this)
  obtain ⟨hhx, hhxF, hhxB⟩ := add_step (k := p + 30) hqxF hpxF (by omega) (by omega)
    (by
      have := abs_add_le_zpow hqxB (abs_le_zpow_mono hpxB (by omega : p + 28 ≤ p + 29))
      simpa [add_assoc] using this)
  obtain ⟨htx, htxF, htxB⟩ := sub_step (k := p + 31) ha hhxF (by omega) (by omega)
    (by
      have := abs_sub_le_zpow (abs_le_zpow_mono hA (by omega : p ≤ p + 30)) hhxB
      simpa [add_assoc] using this)
  exact ⟨hpx, hqx, hhx, htx, hhxF, htxF, hhxB, htxB⟩

theorem abs_mul_le_zpow {u v : ℝ} {k l : ℤ} (hu : |u| ≤ 2 ^ k) (hv : |v| ≤ 2 ^ l) :
    |u * v| ≤ 2 ^ (k + l) := by
  rw [abs_mul, zpow_add₀ (two_ne_zero' ℝ)]
  exact mul_le_mul hu hv (abs_nonneg _) (zpow_nonneg (by norm_num) _)

/-- **Dekker's TwoProduct is exact on native `Float`.** -/
theorem twoProduct_exact (a b : Float) (p q : ℤ) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ 992) (hq : q ≤ 992)
    (hpq : p + q ≤ 959) (hA : |toReal a| ≤ 2 ^ p) (hB : |toReal b| ≤ 2 ^ q) :
    (twoProduct a b).1.isFinite = true ∧ (twoProduct a b).2.isFinite = true ∧
      ((toReal a * toReal b = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |toReal a * toReal b|) →
        toReal (twoProduct a b).1 + toReal (twoProduct a b).2 = toReal a * toReal b) ∧
      |toReal a * toReal b - (toReal (twoProduct a b).1 + toReal (twoProduct a b).2)| ≤
        7 / 2 * 2 ^ (-1074 : ℤ) := by
  obtain ⟨hpx, hqx, hhx, htx, hhxF, htxF, hhxB, htxB⟩ := split_steps ha hp0 hp hA
  obtain ⟨hpy, hqy, hhy, hty, hhyF, htyF, hhyB, htyB⟩ := split_steps hb hq0 hq hB
  set P := p + q
  obtain ⟨hr, hrF, hrB⟩ := mul_step (k := P) ha hb (by omega) (by omega)
    (abs_mul_le_zpow hA hB)
  obtain ⟨h11, h11F, h11B⟩ := mul_step (k := P + 60) hhxF hhyF (by omega) (by omega)
    (by have := abs_mul_le_zpow hhxB hhyB; convert this using 2; ring)
  obtain ⟨h12, h12F, h12B⟩ := mul_step (k := P + 61) hhxF htyF (by omega) (by omega)
    (by have := abs_mul_le_zpow hhxB htyB; convert this using 2; ring)
  obtain ⟨h21, h21F, h21B⟩ := mul_step (k := P + 61) htxF hhyF (by omega) (by omega)
    (by have := abs_mul_le_zpow htxB hhyB; convert this using 2; ring)
  obtain ⟨h22, h22F, h22B⟩ := mul_step (k := P + 62) htxF htyF (by omega) (by omega)
    (by have := abs_mul_le_zpow htxB htyB; convert this using 2; ring)
  obtain ⟨ht1, ht1F, ht1B⟩ := sub_step (k := P + 61) h11F hrF (by omega) (by omega)
    (abs_sub_le_zpow' h11B (abs_le_zpow_mono hrB (by omega)) (by omega))
  obtain ⟨ht2, ht2F, ht2B⟩ := add_step (k := P + 62) ht1F h12F (by omega) (by omega)
    (abs_add_le_zpow' ht1B h12B (by omega))
  obtain ⟨ht3, ht3F, ht3B⟩ := add_step (k := P + 63) ht2F h21F (by omega) (by omega)
    (abs_add_le_zpow' ht2B (abs_le_zpow_mono h21B (by omega)) (by omega))
  obtain ⟨ht4, ht4F, -⟩ := add_step (k := P + 64) ht3F h22F (by omega) (by omega)
    (abs_add_le_zpow' ht3B (abs_le_zpow_mono h22B (by omega)) (by omega))
  have key := Dekker 2 (-1074) 53 neChoice (toReal a) (toReal b) (by norm_num)
    (by norm_num) (format_toReal a) (format_toReal b) (Or.inl rfl)
  simp only [show (53 : ℤ) - 53 / 2 = 27 by norm_num] at key
  rw [← toReal_splitter] at key
  have hneg : ∀ r z : ℝ, -r + z = z - r := fun r z => by ring
  simp only [hneg] at key
  simp only [twoProduct]
  refine ⟨hrF, ht4F, ?_⟩
  rw [ht4, h22, ht3, h21, ht2, h12, ht1, h11, hr, htx, hty, hhx, hhy, hqx, hqy, hpx, hpy]
  have e1 : (2 : ℝ) ^ (-969 : ℤ) = FloatSpec.Core.Raux.bpow 2 (-1074 + 2 * 53 - 1) := by
    norm_num [FloatSpec.Core.Raux.bpow]
  have e2 : (2 : ℝ) ^ (-1074 : ℤ) = FloatSpec.Core.Raux.bpow 2 (-1074) := by
    norm_num [FloatSpec.Core.Raux.bpow]
  rw [e1, e2]
  exact ⟨fun h => (key.1 h).symm, key.2⟩

end FloatSpec.Examples
