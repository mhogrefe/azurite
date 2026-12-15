/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section21
public import Azurite.Texts.DLMF.Chapter6.Section6

@[expose] public section

/-!
# DLMF §8.21: `Si(a, z)`, `Ci(a, z)`

In 8.21.2, `γ(a, ze^{∓πi/2})` is the continuation of `γ(a, ·)` on the Riemann surface of the
logarithm, `γ(a, ζ) = ζ^a F(a, ζ)` with the entire `F(a, ζ) = ∑ (−ζ)ᵏ/(k!(a + k))`
(`incGammaSeries`, 8.7.1), and `(ze^{∓πi/2})^a = z^a e^{∓πia/2}`. So
`Ci(a, z) ± i Si(a, z) = z^a F(a, ∓iz)`, which is the definition used here. The terms of `F`
with `a + k = 0` cancel in `Si` for even `k` and in `Ci` for odd `k`, so the definition is also
right at the removable points (`Si` at `a = 0, −2, …`, `Ci` at `a = −1, −3, …`).

* **8.21.2** (`genSi`, `genCi`, `dlmf_8_21_2`, `dlmf_8_21_2_principal`).
* **8.21.3** (`dlmf_8_21_3`), **8.21.6**, **8.21.7** (`dlmf_8_21_6`, `dlmf_8_21_7`).
* **8.21.8**, **8.21.9** (`dlmf_8_21_8`, `dlmf_8_21_9`), for `a ≠ 0, −1, −2, …`.
* **8.21.11** (`dlmf_8_21_11`).
* **8.21.12**, **8.21.13** (`dlmf_8_21_12`, `dlmf_8_21_13`) need `ℜa < 1`, which DLMF omits:
  `Si(1, x) = 1 − cos x` has no limit (`dlmf_8_21_12_fails`).
* **8.21.14**, **8.21.15** (`dlmf_8_21_14`, `dlmf_8_21_15`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- **DLMF 8.21.2**: `Ci(a, z)`, principal value. -/
noncomputable def genCi (a z : ℂ) : ℂ :=
  z ^ a * ((incGammaSeries a (-I * z) + incGammaSeries a (I * z)) / 2)

/-- **DLMF 8.21.2**: `Si(a, z)`, principal value. -/
noncomputable def genSi (a z : ℂ) : ℂ :=
  z ^ a * ((incGammaSeries a (-I * z) - incGammaSeries a (I * z)) / (2 * I))

theorem div_two_mul_I (x : ℂ) : x / (2 * I) = -(x * I) / 2 := by
  rw [div_eq_div_iff (by simp) (by norm_num)]
  linear_combination (2 * x) * I_sq

/-- **DLMF 8.21.2**: `Ci(a, z) ± i Si(a, z) = e^{±πia/2} γ(a, ze^{∓πi/2}) = z^a F(a, ∓iz)`. -/
theorem dlmf_8_21_2 (a z : ℂ) :
    genCi a z + I * genSi a z = z ^ a * incGammaSeries a (-I * z) ∧
      genCi a z - I * genSi a z = z ^ a * incGammaSeries a (I * z) := by
  rw [genCi, genSi, div_two_mul_I]
  constructor
  · linear_combination (-(z ^ a * (incGammaSeries a (-I * z) - incGammaSeries a (I * z)) / 2)) * I_sq
  · linear_combination (z ^ a * (incGammaSeries a (-I * z) - incGammaSeries a (I * z)) / 2) * I_sq

theorem differentiable_incGammaSeries (a : ℂ) : Differentiable ℂ (incGammaSeries a) := by
  intro z
  have h : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, (-w) ^ k / (k ! * (a + k)))
      (Metric.ball 0 (‖z‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_norm_incGammaSeries a ((‖z‖ + 1 : ℝ) : ℂ)) (fun k => ?_) Metric.isOpen_ball
      fun k w hw => ?_
    · exact ((differentiable_id.neg.pow k).div_const _).differentiableOn
    · rw [norm_div, norm_div, norm_pow, norm_pow, norm_neg, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
      gcongr
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; linarith))

theorem cpow_I_mul {z : ℂ} (hz : 0 < z.re) (a : ℂ) :
    (-I * z) ^ a = z ^ a * cexp (-(π / 2 * I * a)) ∧ (I * z) ^ a = z ^ a * cexp (π / 2 * I * a) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  constructor
  · rw [cpow_def_of_ne_zero (neg_I_mul_ne_zero hz0), (log_I_mul hz).2, cpow_def_of_ne_zero hz0,
      ← Complex.exp_add]
    congr 1; ring
  · rw [cpow_def_of_ne_zero (I_mul_ne_zero hz0), (log_I_mul hz).1, cpow_def_of_ne_zero hz0,
      ← Complex.exp_add]
    congr 1; ring

theorem cpow_mul_incGammaSeries_of_re_pos {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ}
    (hz : 0 < z.re) :
    z ^ a * incGammaSeries a (-I * z) = cexp (π / 2 * I * a) * Gamma a - genTrig (-1) a z ∧
      z ^ a * incGammaSeries a (I * z) = cexp (-(π / 2 * I * a)) * Gamma a - genTrig 1 a z := by
  have hE : cexp (π / 2 * I * a) * cexp (-(π / 2 * I * a)) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · have hs := incGammaLowerCont_eq_series ha (neg_I_mul_mem_slitPlane hz)
    rw [incGammaLowerCont, (cpow_I_mul hz a).1] at hs
    have hg := genTrig_of_re_pos a (Or.inr rfl) hz
    rw [show (-1 : ℂ) * I * z = -I * z by ring,
      show -(-1 * (π / 2 * I) * a) = π / 2 * I * a by ring] at hg
    rw [hg]
    linear_combination (-cexp (π / 2 * I * a)) * hs -
      (z ^ a * incGammaSeries a (-I * z)) * hE
  · have hs := incGammaLowerCont_eq_series ha (I_mul_mem_slitPlane hz)
    rw [incGammaLowerCont, (cpow_I_mul hz a).2] at hs
    have hg := genTrig_of_re_pos a (Or.inl rfl) hz
    rw [show (1 : ℂ) * I * z = I * z by ring,
      show -(1 * (π / 2 * I) * a) = -(π / 2 * I * a) by ring] at hg
    rw [hg]
    linear_combination (-cexp (-(π / 2 * I * a))) * hs -
      (z ^ a * incGammaSeries a (I * z)) * hE

/-- `γ(a, ze^{∓πi/2}) = Γ(a) − Γ(a, ze^{∓πi/2})` on the Riemann surface: for `a ≠ 0, −1, …` and
`|ph z| < π`, `z^a F(a, ∓iz) = e^{±πia/2} Γ(a) − e^{±πia/2} Γ(a, ze^{∓πi/2})`. -/
theorem cpow_mul_incGammaSeries_I {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ a * incGammaSeries a (-I * z) = cexp (π / 2 * I * a) * Gamma a - genTrig (-1) a z ∧
      z ^ a * incGammaSeries a (I * z) = cexp (-(π / 2 * I * a)) * Gamma a - genTrig 1 a z := by
  have hpow : DifferentiableOn ℂ (fun w : ℂ => w ^ a) slitPlane := fun w hw =>
    ((hasDerivAt_id w).cpow_const hw).differentiableAt.differentiableWithinAt
  have hF : ∀ c : ℂ, DifferentiableOn ℂ (fun w : ℂ => w ^ a * incGammaSeries a (c * w)) slitPlane :=
    fun c => hpow.mul (((differentiable_incGammaSeries a).comp
      (differentiable_id.const_mul c)).differentiableOn)
  constructor
  · exact eqOn_slitPlane_of_re_pos (hF (-I))
      ((differentiableOn_const _).sub (differentiableOn_genTrig a (Or.inr rfl)))
      (fun w hw => (cpow_mul_incGammaSeries_of_re_pos ha hw).1) hz
  · exact eqOn_slitPlane_of_re_pos (hF I)
      ((differentiableOn_const _).sub (differentiableOn_genTrig a (Or.inl rfl)))
      (fun w hw => (cpow_mul_incGammaSeries_of_re_pos ha hw).2) hz

/-- **DLMF 8.21.2** for `ℜz > 0` (in particular `ph z = 0`) and `a ≠ 0, −1, −2, …`, with the
principal `γ(a, ∓iz) = Γ(a) − Γ(a, ∓iz)`. -/
theorem dlmf_8_21_2_principal {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : 0 < z.re) :
    genCi a z + I * genSi a z = cexp (π / 2 * I * a) * incGammaLowerCont a (-I * z) ∧
      genCi a z - I * genSi a z = cexp (-(π / 2 * I * a)) * incGammaLowerCont a (I * z) := by
  have hE : cexp (π / 2 * I * a) * cexp (-(π / 2 * I * a)) = 1 := by
    rw [← Complex.exp_add]; simp
  obtain ⟨h1, h2⟩ := dlmf_8_21_2 a z
  rw [h1, h2, incGammaLowerCont_eq_series ha (neg_I_mul_mem_slitPlane hz),
    incGammaLowerCont_eq_series ha (I_mul_mem_slitPlane hz), (cpow_I_mul hz a).1,
    (cpow_I_mul hz a).2]
  constructor
  · linear_combination (-(z ^ a * incGammaSeries a (-I * z))) * hE
  · linear_combination (-(z ^ a * incGammaSeries a (I * z))) * hE

/-! ### 8.21.8, 8.21.9 -/

/-- **DLMF 8.21.8**: `Si(a, z) = Γ(a) sin(½πa) − si(a, z)`, `a ≠ 0, −1, −2, …`. (At
`a = 0, −2, −4, …` the first term is the limit of `Γ(a) sin(½πa)`; for `a = 0` see
`dlmf_8_21_8_zero`.) -/
theorem dlmf_8_21_8 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    genSi a z = Gamma a * Complex.sin (π / 2 * a) - gensi a z := by
  obtain ⟨h1, h2⟩ := cpow_mul_incGammaSeries_I ha hz
  have e1 : cexp (-(π / 2 * a) * I) = cexp (-(π / 2 * I * a)) := by congr 1; ring
  have e2 : cexp (π / 2 * a * I) = cexp (π / 2 * I * a) := by congr 1; ring
  rw [genSi, gensi, Complex.sin, e1, e2, div_two_mul_I, div_two_mul_I]
  linear_combination (-I / 2) * h1 + (I / 2) * h2

/-- **DLMF 8.21.9**: `Ci(a, z) = Γ(a) cos(½πa) − ci(a, z)`, `a ≠ 0, −1, −2, …`. -/
theorem dlmf_8_21_9 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    genCi a z = Gamma a * Complex.cos (π / 2 * a) - genci a z := by
  obtain ⟨h1, h2⟩ := cpow_mul_incGammaSeries_I ha hz
  have e1 : cexp (-(π / 2 * a) * I) = cexp (-(π / 2 * I * a)) := by congr 1; ring
  have e2 : cexp (π / 2 * a * I) = cexp (π / 2 * I * a) := by congr 1; ring
  rw [genCi, genci, Complex.cos, e1, e2]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

/-! ### 8.21.14, 8.21.15 -/

theorem hasSum_incGammaSeries (a z : ℂ) :
    HasSum (fun k : ℕ => (-z) ^ k / (k ! * (a + k))) (incGammaSeries a z) :=
  (summable_norm_incGammaSeries a z).of_norm.hasSum

/-- **DLMF 8.21.14**: `Si(a, z) = z^a ∑_{k≥0} (−1)ᵏ z^{2k+1}/((2k + a + 1)(2k + 1)!)`,
`a ≠ −1, −3, −5, …`. -/
theorem dlmf_8_21_14 (a z : ℂ) :
    HasSum (fun k : ℕ => z ^ a * ((-1) ^ k * z ^ (2 * k + 1) /
      ((2 * k + a + 1) * ((2 * k + 1)! : ℂ)))) (genSi a z) := by
  set f : ℕ → ℂ := fun m => ((-(-I * z)) ^ m / (m ! * (a + m)) -
    (-(I * z)) ^ m / (m ! * (a + m))) / (2 * I) with hf
  have hs : HasSum f ((incGammaSeries a (-I * z) - incGammaSeries a (I * z)) / (2 * I)) :=
    ((hasSum_incGammaSeries a (-I * z)).sub (hasSum_incGammaSeries a (I * z))).div_const _
  have hg : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
  have hzero : ∀ m ∉ Set.range (fun k : ℕ => 2 * k + 1), f m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ : Even m := by
      rcases Nat.even_or_odd m with h | ⟨k, rfl⟩
      · exact h
      · exact absurd ⟨k, rfl⟩ hm
    simp only [hf]
    rw [show -(-I * z) = I * z by ring, (Even.add_self k).neg_pow]
    simp
  rw [← hg.hasSum_iff hzero] at hs
  rw [genSi]
  refine (hs.mul_left (z ^ a)).congr_fun fun k => ?_
  simp only [hf, Function.comp]
  congr 1
  rw [show -(-I * z) = I * z by ring, (odd_two_mul_add_one k).neg_pow, ← sub_div, div_right_comm]
  congr 1
  · rw [mul_pow, pow_succ I, I_pow_two_mul]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp
    ring
  · push_cast
    ring

/-- **DLMF 8.21.15**: `Ci(a, z) = z^a ∑_{k≥0} (−1)ᵏ z^{2k}/((2k + a)(2k)!)`,
`a ≠ 0, −2, −4, …`. -/
theorem dlmf_8_21_15 (a z : ℂ) :
    HasSum (fun k : ℕ => z ^ a * ((-1) ^ k * z ^ (2 * k) / ((2 * k + a) * ((2 * k)! : ℂ))))
      (genCi a z) := by
  set f : ℕ → ℂ := fun m => ((-(-I * z)) ^ m / (m ! * (a + m)) +
    (-(I * z)) ^ m / (m ! * (a + m))) / 2 with hf
  have hs : HasSum f ((incGammaSeries a (-I * z) + incGammaSeries a (I * z)) / 2) :=
    ((hasSum_incGammaSeries a (-I * z)).add (hasSum_incGammaSeries a (I * z))).div_const _
  have hg : Function.Injective fun k : ℕ => 2 * k := fun a b h => by simpa using h
  have hzero : ∀ m ∉ Set.range (fun k : ℕ => 2 * k), f m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ : Odd m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | h
      · exact absurd ⟨k, by ring⟩ hm
      · exact h
    simp only [hf]
    rw [show -(-I * z) = I * z by ring, (odd_two_mul_add_one k).neg_pow]
    simp
    ring
  rw [← hg.hasSum_iff hzero] at hs
  rw [genCi]
  refine (hs.mul_left (z ^ a)).congr_fun fun k => ?_
  simp only [hf, Function.comp]
  congr 1
  rw [show -(-I * z) = I * z by ring, (even_two_mul k).neg_pow, ← add_div, div_right_comm]
  congr 1
  · rw [mul_pow, I_pow_two_mul]
    ring
  · push_cast
    ring

/-! ### 8.21.11 -/

/-- **DLMF 8.21.11**: `Si(0, z) = Si(z)`. -/
theorem dlmf_8_21_11 (z : ℂ) : genSi 0 z = Si z := by
  refine (dlmf_8_21_14 0 z).unique ((dlmf_6_6_5 z).congr_fun fun k => ?_)
  rw [cpow_zero, one_mul, add_zero, mul_comm (((2 * k + 1)! : ℂ))]

/-- **DLMF 8.21.8** at `a = 0`, where `Γ(a) sin(½πa) → ½π`: `Si(0, z) = ½π − si(0, z)`. -/
theorem dlmf_8_21_8_zero {z : ℂ} (hz : z ∈ slitPlane) : genSi 0 z = π / 2 - gensi 0 z := by
  rw [dlmf_8_21_11, (dlmf_8_21_10 hz).1, (dlmf_6_2_10 z).2]
  ring

/-! ### 8.21.6, 8.21.7 -/

theorem segment_integrand_eq (a : ℂ) {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    (z * s) ^ (a - 1) * w * z = z ^ a * ((s : ℂ) ^ (a - 1) * w) := by
  rw [mul_ofReal_cpow z (a - 1) hs, show z ^ a = z ^ (a - 1) * z by
    rw [cpow_sub _ _ hz, cpow_one, div_mul_cancel₀ _ hz] ]
  ring

theorem cexp_neg_I_mul (z : ℂ) (t : ℝ) :
    cexp (-(-I * z * t)) = cexp (z * t * I) ∧ cexp (-(I * z * t)) = cexp (-(z * t) * I) := by
  constructor <;> · congr 1; ring

/-- `∫_0^1 t^b cos(zt) dt = ½(J_b(−iz) + J_b(iz))`. -/
theorem integral_cpow_mul_cos {b : ℂ} (hb : -1 < b.re) (z : ℂ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ b * Complex.cos (z * t) =
      (incGammaJ b (-I * z) + incGammaJ b (I * z)) / 2 := by
  rw [incGammaJ, incGammaJ, ← intervalIntegral.integral_add (intervalIntegrable_incGammaJ hb _)
    (intervalIntegrable_incGammaJ hb _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [(cexp_neg_I_mul z t).1, (cexp_neg_I_mul z t).2, Complex.cos]
  ring

/-- `∫_0^1 t^b sin(zt) dt = (J_b(−iz) − J_b(iz))/(2i)`. -/
theorem integral_cpow_mul_sin {b : ℂ} (hb : -1 < b.re) (z : ℂ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ b * Complex.sin (z * t) =
      (incGammaJ b (-I * z) - incGammaJ b (I * z)) / (2 * I) := by
  rw [incGammaJ, incGammaJ, ← intervalIntegral.integral_sub (intervalIntegrable_incGammaJ hb _)
    (intervalIntegrable_incGammaJ hb _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [(cexp_neg_I_mul z t).1, (cexp_neg_I_mul z t).2, Complex.sin, div_two_mul_I]
  ring

/-- **DLMF 8.21.7**: `Ci(a, z) = ∫_0^z t^{a−1} cos t dt`, `ℜa > 0`, along the segment `t = zs`. -/
theorem dlmf_8_21_7 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ s in (0 : ℝ)..1, (z * s) ^ (a - 1) * Complex.cos (z * s) * z = genCi a z := by
  have hb : -1 < (a - 1).re := by simp; linarith
  rw [genCi, ← incGammaJ_eq_series ha, ← incGammaJ_eq_series ha, ← integral_cpow_mul_cos hb,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact segment_integrand_eq a hz hs.1 _

theorem sincC_mul_self (w : ℂ) : sincC w * w = Complex.sin w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [sincC_of_ne hw, div_mul_cancel₀ _ hw]

/-- Integration by parts: `∫_0^1 t^{a−1} sin(zt) dt = (sin z − z ∫_0^1 t^a cos(zt) dt)/a`,
`ℜa > −1`, `a ≠ 0`. -/
theorem integral_cpow_sub_one_mul_sin {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) (z : ℂ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.sin (z * t) =
      (Complex.sin z - z * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ a * Complex.cos (z * t)) / a := by
  set G : ℝ → ℂ := fun t => (t : ℂ) ^ a / a * Complex.sin (z * t) with hG
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt G ((t : ℂ) ^ (a - 1) * Complex.sin (z * t) +
      (t : ℂ) ^ a / a * (Complex.cos (z * t) * z)) t := by
    intro t ht
    have h1 := (hasDerivAt_ofReal_cpow_const (x := t) (r := a) ht.ne' ha0).div_const a
    rw [mul_div_cancel_left₀ _ ha0] at h1
    have h2 : HasDerivAt (fun y : ℝ => Complex.sin (z * y)) (Complex.cos (z * t) * z) t := by
      have := ((Complex.hasDerivAt_sin (z * t)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).const_mul z)).comp_ofReal
      simpa using this
    exact h1.mul h2
  have hcos : Continuous fun t : ℝ => Complex.cos (z * t) * z := by fun_prop
  have hsinc : Continuous fun t : ℝ => sincC (z * t) * z :=
    (continuous_sincC.comp (by fun_prop)).mul continuous_const
  have ib : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ a / a * (Complex.cos (z * t) * z))
      volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_cpow' ha).div_const a).mul_continuousOn
      hcos.continuousOn
  have eqs : ∀ t : ℝ, 0 < t →
      (t : ℂ) ^ a * (sincC (z * t) * z) = (t : ℂ) ^ (a - 1) * Complex.sin (z * t) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [← sincC_mul_self (z * t), cpow_sub _ _ ht0, cpow_one]
    field_simp
  have ia : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.sin (z * t))
      volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) ha).mul_continuousOn
      hsinc.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
    exact h.congr_fun (fun t ht => eqs t ht.1) measurableSet_Ioc
  have hlim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hH : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (a + 1) * (sincC (z * t) * z / a)) 0 :=
      (Complex.continuousAt_ofReal_cpow_const 0 (a + 1) (Or.inl (by simp; linarith))).mul
        (hsinc.div_const a).continuousAt
    have h0 : (fun t : ℝ => (t : ℂ) ^ (a + 1) * (sincC (z * t) * z / a)) 0 = 0 := by
      have : a + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this; linarith
      simp [zero_cpow this]
    have h := hH.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [h0] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    simp only [hG]
    rw [← sincC_mul_self (z * t), cpow_add _ _ ht0, cpow_one]
    ring
  have hlim1 : Tendsto G (𝓝[<] 1) (𝓝 (Complex.sin z / a)) := by
    have h := (hderiv 1 one_pos).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    have e : G 1 = Complex.sin z / a := by simp [hG]; ring
    rwa [e] at h
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht => hderiv t ht.1) (ia.add ib) hlim0 hlim1
  rw [intervalIntegral.integral_add ia ib] at key
  have e2 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ a / a * (Complex.cos (z * t) * z) =
      z / a * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ a * Complex.cos (z * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [e2] at key
  have k2 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * Complex.sin (z * t) = Complex.sin z / a -
      z / a * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ a * Complex.cos (z * t) := by
    linear_combination key
  rw [k2]
  ring

/-- `Si(a, z) = z^a (sin z − z ∫_0^1 t^a cos(zt) dt)/a` for `ℜa > −1`, `a ≠ 0` (the recurrence of
`F`). -/
theorem genSi_eq_of_ne_zero {a : ℂ} (ha : -1 < a.re) (ha0 : a ≠ 0) (z : ℂ) :
    genSi a z = z ^ a *
      ((Complex.sin z - z * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ a * Complex.cos (z * t)) / a) := by
  have han : ∀ n : ℕ, a ≠ -n := by
    intro n h
    rcases n with _ | n
    · exact ha0 (by simpa using h)
    · have := congrArg Complex.re h
      simp at this
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have ha1 : 0 < (a + 1).re := by simp; linarith
  have r1 := incGammaSeries_rec han (-I * z)
  have r2 := incGammaSeries_rec han (I * z)
  have e1 : cexp (-(-I * z)) = cexp (z * I) := by congr 1; ring
  have e2 : cexp (-(I * z)) = cexp (-z * I) := by congr 1; ring
  rw [e1] at r1
  rw [e2] at r2
  have hJ : ∀ ζ : ℂ, incGammaJ a ζ = incGammaSeries (a + 1) ζ := fun ζ => by
    rw [← incGammaJ_eq_series ha1, add_sub_cancel_right]
  rw [genSi, integral_cpow_mul_cos ha, hJ, hJ, Complex.sin, div_two_mul_I]
  congr 1
  rw [eq_div_iff ha0]
  linear_combination (I / 2) * r2 - (I / 2) * r1 +
    (z * (incGammaSeries (a + 1) (I * z) + incGammaSeries (a + 1) (-I * z)) / 2) * I_sq

/-- **DLMF 8.21.6**: `Si(a, z) = ∫_0^z t^{a−1} sin t dt`, `ℜa > −1`, along the segment
`t = zs`. -/
theorem dlmf_8_21_6 {a : ℂ} (ha : -1 < a.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ s in (0 : ℝ)..1, (z * s) ^ (a - 1) * Complex.sin (z * s) * z = genSi a z := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [dlmf_8_21_11, Si]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [zero_sub, cpow_neg_one]
    ring
  · rw [genSi_eq_of_ne_zero ha ha0, ← integral_cpow_sub_one_mul_sin ha ha0,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact segment_integrand_eq a hz hs.1 _

/-! ### 8.21.3 -/

theorem integral_cpow_mul_cexp (b c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ b * cexp (-(c * t)) = (R : ℂ) ^ (b + 1) * incGammaJ b (c * R) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ => (t : ℂ) ^ b * cexp (-(c * t))) hR.ne'
  rw [mul_zero, mul_one] at h
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have e : ∫ x in (0 : ℝ)..1, ((R * x : ℝ) : ℂ) ^ b * cexp (-(c * (R * x : ℝ))) =
      (R : ℂ) ^ b * incGammaJ b (c * R) := by
    rw [incGammaJ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hR.le hx.1, mul_assoc c]
    ring
  rw [e] at h
  have h2 : ∫ t in (0 : ℝ)..R, (t : ℂ) ^ b * cexp (-(c * t)) =
      (R : ℂ) * ((R : ℂ) ^ b * incGammaJ b (c * R)) := by
    rw [h, Complex.real_smul, ofReal_inv, mul_inv_cancel_left₀ hR0]
  rw [h2, cpow_add _ _ hR0, cpow_one]
  ring

/-- **DLMF 8.21.3**: `∫_0^∞ t^{a−1} e^{±it} dt = e^{±πia/2} Γ(a)`, `0 < ℜa < 1` (the limit of
`∫_0^R`). -/
theorem dlmf_8_21_3 {a : ℂ} (ha0 : 0 < a.re) (ha1 : a.re < 1) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (a - 1) * cexp (t * I)) atTop
        (𝓝 (cexp (π / 2 * I * a) * Gamma a)) ∧
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (a - 1) * cexp (-t * I)) atTop
        (𝓝 (cexp (-(π / 2 * I * a)) * Gamma a)) := by
  have han : ∀ n : ℕ, a ≠ -n := fun n h => by
    have := congrArg Complex.re h
    simp at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have ht : ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → Tendsto (fun R : ℝ => genTrig σ a R) atTop (𝓝 0) :=
    fun σ hσ => by simpa using tendsto_genTrig_ray ha1 hσ 0
  constructor
  · have h := (tendsto_const_nhds (x := cexp (π / 2 * I * a) * Gamma a)).sub (ht (-1) (Or.inr rfl))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [← (cpow_mul_incGammaSeries_I han (ofReal_mem_slitPlane.2 hR)).1,
      ← incGammaJ_eq_series ha0,
      show (R : ℂ) ^ a = (R : ℂ) ^ (a - 1 + 1) by rw [sub_add_cancel],
      ← integral_cpow_mul_cexp (a - 1) (-I) hR]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2; ring
  · have h := (tendsto_const_nhds (x := cexp (-(π / 2 * I * a)) * Gamma a)).sub
      (ht 1 (Or.inl rfl))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [← (cpow_mul_incGammaSeries_I han (ofReal_mem_slitPlane.2 hR)).2,
      ← incGammaJ_eq_series ha0,
      show (R : ℂ) ^ a = (R : ℂ) ^ (a - 1 + 1) by rw [sub_add_cancel],
      ← integral_cpow_mul_cexp (a - 1) I hR]
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 2; ring

/-! ### 8.21.12, 8.21.13 -/

/-- **DLMF 8.21.12**: `Si(a, ∞) = Γ(a) sin(½πa)`, for `ℜa < 1`, `a ≠ 0, −1, −2, …`. -/
theorem dlmf_8_21_12 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (ha1 : a.re < 1) :
    Tendsto (fun x : ℝ => genSi a x) atTop (𝓝 (Gamma a * Complex.sin (π / 2 * a))) := by
  have h0 : Tendsto (fun R : ℝ => gensi a R) atTop (𝓝 0) := by
    simpa using tendsto_gensi_ray ha1 0
  have h := (tendsto_const_nhds (x := Gamma a * Complex.sin (π / 2 * a))).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (dlmf_8_21_8 ha (ofReal_mem_slitPlane.2 hx)).symm

/-- **DLMF 8.21.12** at `a = 0`: `Si(0, ∞) = ½π`, the limit of `Γ(a) sin(½πa)`. -/
theorem dlmf_8_21_12_zero : Tendsto (fun x : ℝ => genSi 0 x) atTop (𝓝 (π / 2)) := by
  simp only [dlmf_8_21_11, Si_eq_fun]
  exact tendsto_SiF_atTop

/-- **DLMF 8.21.13**: `Ci(a, ∞) = Γ(a) cos(½πa)`, for `ℜa < 1`, `a ≠ 0, −1, −2, …`. -/
theorem dlmf_8_21_13 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (ha1 : a.re < 1) :
    Tendsto (fun x : ℝ => genCi a x) atTop (𝓝 (Gamma a * Complex.cos (π / 2 * a))) := by
  have h0 : Tendsto (fun R : ℝ => genci a R) atTop (𝓝 0) := by
    simpa using tendsto_genci_ray ha1 0
  have h := (tendsto_const_nhds (x := Gamma a * Complex.cos (π / 2 * a))).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (dlmf_8_21_9 ha (ofReal_mem_slitPlane.2 hx)).symm

/-- `Si(1, x) = 1 − cos x`. -/
theorem genSi_one {x : ℝ} (hx : 0 < x) : genSi 1 x = 1 - Complex.cos x := by
  rw [← dlmf_8_21_6 (a := 1) (by simp) (ofReal_ne_zero.2 hx.ne')]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => -Complex.cos ((x : ℂ) * s))
      (((x : ℂ) * s) ^ ((1 : ℂ) - 1) * Complex.sin ((x : ℂ) * s) * x) s := fun s _ => by
    have := (((Complex.hasDerivAt_cos ((x : ℂ) * s)).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).const_mul (x : ℂ))).comp_ofReal).fun_neg
    simpa using this
  have hc : Continuous fun s : ℝ =>
      ((x : ℂ) * s) ^ ((1 : ℂ) - 1) * Complex.sin ((x : ℂ) * s) * x := by
    simp only [sub_self, cpow_zero, one_mul]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp
  ring

/-- **DLMF 8.21.12 without `ℜa < 1`** is false: `Si(1, x) = 1 − cos x` has no limit as
`x → ∞` (DLMF would give `Si(1, ∞) = Γ(1) sin(½π) = 1`). -/
theorem dlmf_8_21_12_fails : ¬ ∃ L : ℂ, Tendsto (fun x : ℝ => genSi 1 x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have s1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have s2 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π) + π) atTop atTop :=
    tendsto_atTop_add_const_right _ _ s1
  have h1 : L = 0 := by
    refine tendsto_nhds_unique (hL.comp s1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) * (2 * π) := by positivity
    simp only [Function.comp]
    rw [genSi_one hpos, ← ofReal_cos, Real.cos_nat_mul_two_pi]
    simp
  have h2 : L = 2 := by
    refine tendsto_nhds_unique (hL.comp s2) (tendsto_const_nhds.congr' ?_)
    filter_upwards with n
    have hpos : (0 : ℝ) < (n : ℝ) * (2 * π) + π := by positivity
    simp only [Function.comp]
    rw [genSi_one hpos, ← ofReal_cos, Real.cos_nat_mul_two_pi_add_pi]
    norm_num
  rw [h1] at h2
  norm_num at h2

end Azurite.DLMF
