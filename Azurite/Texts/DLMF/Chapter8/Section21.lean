/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11
public import Azurite.Texts.DLMF.Chapter6.Section7Aux

@[expose] public section

/-!
# DLMF §8.21: generalized sine and cosine integrals `si(a, z)`, `ci(a, z)`

* `genTrig σ a z = e^{−σπia/2} Γ(a, z e^{σπi/2})`, `σ = ±1`, with `Γ(a, ·)` on the Riemann surface
  of the logarithm (`incGammaUpperW`), at `ln z + σπi/2` for the principal `ln z`. For `ph z = 0`
  (indeed `ℜz > 0`) this is the principal `Γ(a, ±iz)` (`genTrig_of_re_pos`), and it is analytic
  in the cut plane (`hasDerivAt_genTrig`): the principal values of §8.21(ii).
* **8.21.1** (`gensi`, `genci`, `dlmf_8_21_1`, `dlmf_8_21_1_principal`).
* `genTrig σ a z = z^a E_{1−a}(z e^{σπi/2})` (`genTrig_eq_genExpInt`), so §2.11(ii) gives the
  expansion `genTrig_expansion` in `|ph z + σπ/2| ≤ 3π/2 − δ`, and the bound `norm_genTrig_le`.
* **8.21.4**, **8.21.5** (`dlmf_8_21_4`, `dlmf_8_21_5`): `∫_z^∞ t^{a−1} sin t dt`, along
  `t = z + s`, as the limit of `∫_0^R`, for `ℜa < 1` and `|ph z| < π`.
* **8.21.10** (`dlmf_8_21_10`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `e^{−σπia/2} Γ(a, z e^{σπi/2})` for `σ = ±1`: `ci(a, z) − σ i si(a, z)`. -/
noncomputable def genTrig (σ a z : ℂ) : ℂ :=
  cexp (-(σ * (π / 2 * I) * a)) * incGammaUpperW a (log z + σ * (π / 2 * I))

/-- **DLMF 8.21.1**: `si(a, z)`, principal value. -/
noncomputable def gensi (a z : ℂ) : ℂ := (genTrig (-1) a z - genTrig 1 a z) / (2 * I)

/-- **DLMF 8.21.1**: `ci(a, z)`, principal value. -/
noncomputable def genci (a z : ℂ) : ℂ := (genTrig (-1) a z + genTrig 1 a z) / 2

/-- **DLMF 8.21.1**: `ci(a, z) ± i si(a, z) = e^{±πia/2} Γ(a, z e^{∓πi/2})`. -/
theorem dlmf_8_21_1 (a z : ℂ) :
    genci a z + I * gensi a z =
        cexp (π / 2 * I * a) * incGammaUpperW a (log z - π / 2 * I) ∧
      genci a z - I * gensi a z =
        cexp (-(π / 2 * I * a)) * incGammaUpperW a (log z + π / 2 * I) := by
  have e1 : genTrig (-1) a z = cexp (π / 2 * I * a) * incGammaUpperW a (log z - π / 2 * I) := by
    rw [genTrig]; congr 2 <;> ring
  have e2 : genTrig 1 a z = cexp (-(π / 2 * I * a)) * incGammaUpperW a (log z + π / 2 * I) := by
    rw [genTrig]; congr 2 <;> ring
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  rw [← e1, ← e2, gensi, genci]
  constructor <;> · field_simp; ring

theorem genTrig_add_sub (a z : ℂ) :
    genci a z + I * gensi a z = genTrig (-1) a z ∧ genci a z - I * gensi a z = genTrig 1 a z := by
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  rw [gensi, genci]
  constructor <;> · field_simp; ring

/-- For `ℜz > 0` the incomplete gamma functions have their principal values. -/
theorem genTrig_of_re_pos (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) :
    genTrig σ a z = cexp (-(σ * (π / 2 * I) * a)) * incGammaUpper a (σ * I * z) := by
  rcases hσ with rfl | rfl
  · rw [genTrig, show log z + 1 * (π / 2 * I) = log z + π / 2 * I by ring, ← (log_I_mul hz).1,
      incGammaUpperW_log a (I_mul_mem_slitPlane hz), one_mul I]
  · rw [genTrig, show log z + -1 * (π / 2 * I) = log z - π / 2 * I by ring, ← (log_I_mul hz).2,
      incGammaUpperW_log a (neg_I_mul_mem_slitPlane hz), show (-1 : ℂ) * I = -I by ring]

/-- **DLMF 8.21.1** for `ℜz > 0` (in particular `ph z = 0`), principal incomplete gamma
functions. -/
theorem dlmf_8_21_1_principal (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genci a z + I * gensi a z = cexp (π / 2 * I * a) * incGammaUpper a (-I * z) ∧
      genci a z - I * gensi a z = cexp (-(π / 2 * I * a)) * incGammaUpper a (I * z) := by
  obtain ⟨h1, h2⟩ := genTrig_add_sub a z
  rw [h1, h2, genTrig_of_re_pos a (Or.inr rfl) hz, genTrig_of_re_pos a (Or.inl rfl) hz]
  constructor
  · congr 2 <;> ring
  · congr 2 <;> ring

theorem mul_I_mul_self {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : σ * I * (σ * I) = -1 := by
  rcases hσ with rfl | rfl <;> simp

theorem norm_mul_I {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : ‖σ * I‖ = 1 := by
  rcases hσ with rfl | rfl <;> simp

/-- `genTrig σ a z = z^a E_{1−a}(z e^{σπi/2})`, `E_p` on the Riemann surface. -/
theorem genTrig_eq_genExpInt (σ a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    genTrig σ a z = z ^ a * genExpInt (1 - a) (log z + σ * (π / 2 * I)) := by
  have e : cexp (-(σ * (π / 2 * I) * a)) =
      cexp (log z * a) * cexp ((1 - a - 1) * (log z + σ * (π / 2 * I))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [genTrig, incGammaUpperW, genExpInt, cpow_def_of_ne_zero hz, e, mul_assoc]

/-- `d/dz genTrig σ a z = −e^{−σiz} z^{a−1}`. -/
theorem hasDerivAt_genTrig (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (genTrig σ a) (-(cexp (-(σ * I * z)) * z ^ (a - 1))) z := by
  have hz0 := slitPlane_ne_zero hz
  have h : HasDerivAt (genTrig σ a) _ z :=
    ((hasDerivAt_eiP (1 - a) (log z + σ * (π / 2 * I))).comp z
      ((hasDerivAt_log hz).add_const (σ * (π / 2 * I)))).const_mul
        (cexp (-(σ * (π / 2 * I) * a)))
  refine h.congr_deriv ?_
  have e : cexp (-(σ * (π / 2 * I) * a)) * cexp (σ * (π / 2 * I) * a) = 1 := by
    rw [← Complex.exp_add]; simp
  have hw : eiF (1 - a) (log z + σ * (π / 2 * I)) =
      cexp (-(σ * I * z)) * (z ^ a * cexp (σ * (π / 2 * I) * a)) := by
    rw [eiF, exp_log_add_half_pi hz0 σ hσ, cpow_def_of_ne_zero hz0]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    ring
  have hA : ∀ A B X P zi : ℂ, A * B = 1 → A * (-(X * (P * B)) * zi) = -(X * (P * zi)) :=
    fun A B X P zi e => by linear_combination (-(X * P * zi)) * e
  rw [hw, cpow_sub _ _ hz0, cpow_one, div_eq_mul_inv]
  exact hA _ _ _ _ _ e

theorem differentiableOn_genTrig (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    DifferentiableOn ℂ (genTrig σ a) slitPlane := fun _ hz =>
  (hasDerivAt_genTrig a hσ hz).differentiableAt.differentiableWithinAt

/-- `d/dz si(a, z) = −z^{a−1} sin z`. -/
theorem hasDerivAt_gensi (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (gensi a) (-(z ^ (a - 1) * Complex.sin z)) z := by
  have h : HasDerivAt (gensi a) _ z :=
    ((hasDerivAt_genTrig a (Or.inr rfl) hz).sub (hasDerivAt_genTrig a (Or.inl rfl) hz)).div_const
      (2 * I)
  refine h.congr_deriv ?_
  have e1 : cexp (-(-1 * I * z)) = cexp (z * I) := by congr 1; ring
  have e2 : cexp (-(1 * I * z)) = cexp (-z * I) := by congr 1; ring
  rw [e1, e2, Complex.sin, div_eq_iff (by simp : (2 : ℂ) * I ≠ 0)]
  linear_combination (z ^ (a - 1) * (cexp (-z * I) - cexp (z * I))) * I_sq

/-- `d/dz ci(a, z) = −z^{a−1} cos z`. -/
theorem hasDerivAt_genci (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (genci a) (-(z ^ (a - 1) * Complex.cos z)) z := by
  have h : HasDerivAt (genci a) _ z :=
    ((hasDerivAt_genTrig a (Or.inr rfl) hz).add (hasDerivAt_genTrig a (Or.inl rfl) hz)).div_const 2
  refine h.congr_deriv ?_
  have e1 : cexp (-(-1 * I * z)) = cexp (z * I) := by congr 1; ring
  have e2 : cexp (-(1 * I * z)) = cexp (-z * I) := by congr 1; ring
  rw [e1, e2, Complex.cos]
  ring

/-! ### The expansion for large `z` -/

theorem im_log_add_half_pi (z : ℂ) :
    (log z + 1 * (π / 2 * I)).im = arg z + π / 2 ∧
      (log z + -1 * (π / 2 * I)).im = arg z - π / 2 := by
  constructor
  · simp [Complex.log_im]
  · simp [Complex.log_im]
    ring

theorem re_log_add_half_pi {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    (log z + σ * (π / 2 * I)).re = Real.log ‖z‖ := by
  rcases hσ with rfl | rfl <;> simp [Complex.log_re]

/-- The expansion of `e^{σiz} genTrig σ a z` (that is, of `g(a, z) − σ i f(a, z)`) for large `z`
in `|ph z + σπ/2| ≤ 3π/2 − δ`. -/
theorem genTrig_expansion (a : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → ∀ z : ℂ, 1 ≤ ‖z‖ →
      |(log z + σ * (π / 2 * I)).im| ≤ 3 * π / 2 - δ →
      ‖cexp (σ * I * z) * genTrig σ a z - z ^ a * (-(σ * I) / z) *
          ∑ s ∈ Finset.range n, (σ * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s‖ ≤
        C * ‖z ^ a‖ / ‖z‖ ^ (n + 1) := by
  obtain ⟨C, hC⟩ := dlmf_2_11_6 (1 - a) n hδ hδ'
  refine ⟨max C 0, le_max_right _ _, fun σ hσ z hz1 him => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hsI := mul_I_mul_self hσ
  have hsI0 : σ * I ≠ 0 := fun h => by rw [h, mul_zero] at hsI; norm_num at hsI
  have hre : 0 ≤ (log z + σ * (π / 2 * I)).re := by
    rw [re_log_add_half_pi hσ]; exact Real.log_nonneg hz1
  have h := hC _ him hre
  rw [exp_log_add_half_pi hz0 σ hσ] at h
  have hEE : cexp (σ * I * z) * cexp (-(σ * I * z)) = 1 := by rw [← Complex.exp_add]; simp
  have hnE : ‖cexp (σ * I * z)‖ * ‖cexp (-(σ * I * z))‖ = 1 := by
    rw [← norm_mul, hEE, norm_one]
  have hsum : ∑ s ∈ Finset.range n, (-1) ^ s * (ascPochhammer ℂ s).eval (1 - a) / (σ * I * z) ^ s =
      ∑ s ∈ Finset.range n, (σ * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsq : (σ * I) ^ s * (σ * I) ^ s = (-1) ^ s := by rw [← mul_pow, hsI]
    have h1 : (σ * I) ^ s ≠ 0 := pow_ne_zero _ hsI0
    have h2 : z ^ s ≠ 0 := pow_ne_zero _ hz0
    rw [mul_pow (σ * I) z s, div_eq_div_iff (mul_ne_zero h1 h2) h2]
    linear_combination (-((ascPochhammer ℂ s).eval (1 - a) * z ^ s)) * hsq
  have hinv : (1 : ℂ) / (σ * I * z) = -(σ * I) / z := by
    rw [div_eq_div_iff (mul_ne_zero hsI0 hz0) hz0]
    linear_combination z * hsI
  have key : cexp (σ * I * z) * genTrig σ a z - z ^ a * (-(σ * I) / z) *
        ∑ s ∈ Finset.range n, (σ * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s =
      cexp (σ * I * z) * z ^ a * (genExpInt (1 - a) (log z + σ * (π / 2 * I)) -
        cexp (-(σ * I * z)) / (σ * I * z) * ∑ s ∈ Finset.range n,
          (-1) ^ s * (ascPochhammer ℂ s).eval (1 - a) / (σ * I * z) ^ s) := by
    rw [hsum, genTrig_eq_genExpInt σ a hz0, ← hinv]
    linear_combination (z ^ a * (1 / (σ * I * z)) *
      ∑ s ∈ Finset.range n, (σ * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s) * hEE
  have hnz : ‖σ * I * z‖ = ‖z‖ := by rw [norm_mul, norm_mul_I hσ, one_mul]
  rw [key, norm_mul, norm_mul]
  rw [hnz] at h
  calc ‖cexp (σ * I * z)‖ * ‖z ^ a‖ * ‖genExpInt (1 - a) (log z + σ * (π / 2 * I)) -
        cexp (-(σ * I * z)) / (σ * I * z) * ∑ s ∈ Finset.range n,
          (-1) ^ s * (ascPochhammer ℂ s).eval (1 - a) / (σ * I * z) ^ s‖
      ≤ ‖cexp (σ * I * z)‖ * ‖z ^ a‖ * (max C 0 * (‖cexp (-(σ * I * z))‖ / ‖z‖ ^ (n + 1))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max C 0 * ‖z ^ a‖ / ‖z‖ ^ (n + 1) * (‖cexp (σ * I * z)‖ * ‖cexp (-(σ * I * z))‖) := by
        ring
    _ = max C 0 * ‖z ^ a‖ / ‖z‖ ^ (n + 1) := by rw [hnE, mul_one]

theorem norm_cpow_le_rpow {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    ‖z ^ a‖ ≤ ‖z‖ ^ a.re * Real.exp (π * |a.im|) := by
  rw [norm_cpow_of_ne_zero hz, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : |arg z * a.im| ≤ π * |a.im| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  linarith [neg_abs_le (arg z * a.im)]

/-- `|genTrig σ a z| ≤ C |z|^{ℜa−1} |e^{−σiz}|` for `|z| ≥ 1`, `|ph z + σπ/2| ≤ π`. -/
theorem norm_genTrig_le (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → ∀ z : ℂ, 1 ≤ ‖z‖ →
      |(log z + σ * (π / 2 * I)).im| ≤ π →
      ‖genTrig σ a z‖ ≤ C * ‖z‖ ^ (a.re - 1) * ‖cexp (-(σ * I * z))‖ := by
  obtain ⟨C, hC0, hC⟩ := genTrig_expansion a 0 (δ := π / 2) (by positivity)
    (by linarith [Real.pi_pos])
  refine ⟨C * Real.exp (π * |a.im|), by positivity, fun σ hσ z hz1 him => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h := hC σ hσ z hz1 (by linarith)
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, zero_add, pow_one] at h
  have hEE : cexp (-(σ * I * z)) * cexp (σ * I * z) = 1 := by rw [← Complex.exp_add]; simp
  have e : genTrig σ a z = cexp (-(σ * I * z)) * (cexp (σ * I * z) * genTrig σ a z) := by
    rw [← mul_assoc, hEE, one_mul]
  rw [e, norm_mul]
  calc ‖cexp (-(σ * I * z))‖ * ‖cexp (σ * I * z) * genTrig σ a z‖
      ≤ ‖cexp (-(σ * I * z))‖ * (C * ‖z ^ a‖ / ‖z‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ ‖cexp (-(σ * I * z))‖ * (C * (‖z‖ ^ a.re * Real.exp (π * |a.im|)) / ‖z‖) := by
        gcongr; exact norm_cpow_le_rpow hz0 a
    _ = C * Real.exp (π * |a.im|) * ‖z‖ ^ (a.re - 1) * ‖cexp (-(σ * I * z))‖ := by
        rw [Real.rpow_sub_one hzpos.ne']; ring

theorem norm_cexp_neg_mul_I_mul {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    ‖cexp (-(σ * I * z))‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  rcases hσ with rfl | rfl
  · simpa using le_abs_self z.im
  · simpa using neg_le_abs z.im

/-- `genTrig σ a (z + R) → 0` as `R → +∞`, for `ℜa < 1`. -/
theorem tendsto_genTrig_ray {a : ℂ} (ha : a.re < 1) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    Tendsto (fun R : ℝ => genTrig σ a (z + R)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := norm_genTrig_le a
  have hnorm : Tendsto (fun R : ℝ => ‖z + (R : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun R => ?_) (tendsto_atTop_add_const_left _ z.re tendsto_id)
    have := Complex.re_le_norm (z + (R : ℂ))
    simpa using this
  have h0 : Tendsto (fun R : ℝ => C * ‖z + (R : ℂ)‖ ^ (-(1 - a.re)) * Real.exp |z.im|) atTop
      (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.2 ha)).comp hnorm).const_mul C).mul_const
      (Real.exp |z.im|)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (1 - z.re), eventually_ge_atTop (-z.re)] with R hR1 hR2
  have hre : 0 ≤ (z + (R : ℂ)).re := by simp; linarith
  have h1 : 1 ≤ ‖z + (R : ℂ)‖ := by
    have := Complex.re_le_norm (z + (R : ℂ))
    simp at this; linarith
  have harg : |arg (z + (R : ℂ))| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hre
  have him : |(log (z + (R : ℂ)) + σ * (π / 2 * I)).im| ≤ π := by
    have hb := abs_le.1 harg
    rcases hσ with rfl | rfl
    · rw [(im_log_add_half_pi _).1, abs_le]; constructor <;> linarith [Real.pi_pos]
    · rw [(im_log_add_half_pi _).2, abs_le]; constructor <;> linarith [Real.pi_pos]
  refine (hC σ hσ _ h1 him).trans ?_
  rw [show a.re - 1 = -(1 - a.re) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_cexp_neg_mul_I_mul hσ _).trans (le_of_eq ?_))
    (by positivity)
  simp

theorem tendsto_gensi_ray {a : ℂ} (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun R : ℝ => gensi a (z + R)) atTop (𝓝 0) := by
  simpa [gensi] using ((tendsto_genTrig_ray ha (Or.inr rfl) z).sub
    (tendsto_genTrig_ray ha (Or.inl rfl) z)).div_const (2 * I)

theorem tendsto_genci_ray {a : ℂ} (ha : a.re < 1) (z : ℂ) :
    Tendsto (fun R : ℝ => genci a (z + R)) atTop (𝓝 0) := by
  simpa [genci] using ((tendsto_genTrig_ray ha (Or.inr rfl) z).add
    (tendsto_genTrig_ray ha (Or.inl rfl) z)).div_const 2

/-! ### 8.21.4, 8.21.5 -/

/-- The fundamental theorem of calculus along the ray `t = z + s` in the cut plane. -/
theorem ray_integral_eq_sub {Fn f : ℂ → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hF : ∀ u ∈ slitPlane, HasDerivAt Fn (f u) u) (hf : ContinuousOn f slitPlane) {R : ℝ}
    (hR : 0 ≤ R) : ∫ s in (0 : ℝ)..R, f (z + s) = Fn (z + R) - Fn z := by
  have hmem : ∀ s ∈ uIcc 0 R, z + (s : ℂ) ∈ slitPlane := fun s hs =>
    add_ofReal_mem_slitPlane hz (by rw [uIcc_of_le hR] at hs; exact hs.1)
  have hd : ∀ s ∈ uIcc 0 R, HasDerivAt (fun y : ℝ => Fn (z + y)) (f (z + s)) s := fun s hs => by
    have h2 := ((hF _ (hmem s hs)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_add z)).comp_ofReal
    simpa using h2
  have hc : ContinuousOn (fun s : ℝ => f (z + s)) (uIcc 0 R) := fun s hs =>
    (hf _ (hmem s hs)).comp (f := fun s : ℝ => z + (s : ℂ))
      (by fun_prop : Continuous fun s : ℝ => z + (s : ℂ)).continuousWithinAt
      (fun t ht => hmem t ht)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa using this

theorem continuousOn_cpow_const_slitPlane (b : ℂ) : ContinuousOn (fun u : ℂ => u ^ b) slitPlane :=
  fun _ hu => (continuousAt_cpow_const hu).continuousWithinAt

/-- **DLMF 8.21.4**: `si(a, z) = ∫_z^∞ t^{a−1} sin t dt`, `ℜa < 1`, along `t = z + s` (the limit
of `∫_0^R`), `|ph z| < π`. -/
theorem dlmf_8_21_4 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, (z + s) ^ (a - 1) * Complex.sin (z + s)) atTop
      (𝓝 (gensi a z)) := by
  have h := (tendsto_const_nhds (x := gensi a z)).sub (tendsto_gensi_ray ha z)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have := ray_integral_eq_sub hz (fun u hu => hasDerivAt_gensi a hu)
    (((continuousOn_cpow_const_slitPlane (a - 1)).mul Complex.continuous_sin.continuousOn).neg) hR
  rw [intervalIntegral.integral_neg] at this
  linear_combination this

/-- **DLMF 8.21.5**: `ci(a, z) = ∫_z^∞ t^{a−1} cos t dt`, `ℜa < 1`, along `t = z + s`,
`|ph z| < π`. -/
theorem dlmf_8_21_5 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, (z + s) ^ (a - 1) * Complex.cos (z + s)) atTop
      (𝓝 (genci a z)) := by
  have h := (tendsto_const_nhds (x := genci a z)).sub (tendsto_genci_ray ha z)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have := ray_integral_eq_sub hz (fun u hu => hasDerivAt_genci a hu)
    (((continuousOn_cpow_const_slitPlane (a - 1)).mul Complex.continuous_cos.continuousOn).neg) hR
  rw [intervalIntegral.integral_neg] at this
  linear_combination this

/-! ### 8.21.10 -/

/-- **DLMF 8.21.10**: `si(0, z) = −si(z)`, `ci(0, z) = −Ci(z)`. -/
theorem dlmf_8_21_10 {z : ℂ} (hz : z ∈ slitPlane) :
    gensi 0 z = -si z ∧ genci 0 z = -Ci z := by
  constructor
  · have h1 := dlmf_8_21_4 (a := 0) (by simp) hz
    have h2 := (dlmf_6_2_10 z).1
    have h3 : gensi 0 z = π / 2 - Si z := by
      refine tendsto_nhds_unique (h1.congr fun R => ?_) h2
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [zero_sub, cpow_neg_one]
      ring
    rw [h3, (dlmf_6_2_10 z).2]; ring
  · have h1 := dlmf_8_21_5 (a := 0) (by simp) hz
    have h2 := (dlmf_6_2_13 hz).1
    have h3 : genci 0 z = -CiG z := by
      refine tendsto_nhds_unique (h1.congr fun R => ?_) h2
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [zero_sub, cpow_neg_one]
      ring
    rw [h3, (dlmf_6_2_13 hz).2, CiG]

end Azurite.DLMF
