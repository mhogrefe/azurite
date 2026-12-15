/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Paris
public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# Paris's expansion: the Gaussian moments

`parisMoment k b z = ∫₀^∞ τᵏ e^{−bτ − zτ²/2} dτ` (`ℜz > 0`).

* `integrableOn_pow_mul_exp_mul_gauss`: `τᵖ e^{cτ} e^{−κτ²}` is integrable on `(0, ∞)`;
  `integrableOn_of_gauss_bound`.
* `parisMoment_rec_zero`, `parisMoment_rec`: `b M₀ + z M₁ = 1`,
  `(k + 1) M_k − b M_{k+1} − z M_{k+2} = 0` (integration by parts).
* **`parisMoment_eq`**: `M_k = k! z^{−(k+1)/2} (p_k(χ) d(χ) − q_k(χ))`, `χ = b/z^{1/2}`: the
  functions `d_k = e^{χ²/4} D_{−k−1}(χ)` of Paris in terms of `erfc`. The case `k = 0` is DLMF
  7.7.6.
-/

open Complex Finset Filter Topology MeasureTheory Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Integrability -/

/-- `τᵖ e^{cτ} e^{−κτ²}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_mul_gauss (p : ℕ) (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun τ : ℝ => τ ^ p * Real.exp (c * τ) * Real.exp (-(κ * τ ^ 2))) (Ioi 0) := by
  have hbase := (integrableOn_rpow_mul_exp_neg_mul_sq (b := κ / 2) (by positivity)
    (s := (p : ℝ)) (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])).const_mul
      (Real.exp (c ^ 2 / (2 * κ)))
  refine Integrable.mono' hbase (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ0 : (0 : ℝ) < τ := hτ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_natCast]
  have hexp : Real.exp (c * τ) * Real.exp (-(κ * τ ^ 2)) ≤
      Real.exp (c ^ 2 / (2 * κ)) * Real.exp (-(κ / 2) * τ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h : 0 ≤ κ / 2 * (τ - c / κ) ^ 2 := by positivity
    have e : κ / 2 * (τ - c / κ) ^ 2 = κ / 2 * τ ^ 2 - c * τ + c ^ 2 / (2 * κ) := by
      field_simp; ring
    linarith
  calc τ ^ p * Real.exp (c * τ) * Real.exp (-(κ * τ ^ 2))
      = τ ^ p * (Real.exp (c * τ) * Real.exp (-(κ * τ ^ 2))) := by ring
    _ ≤ τ ^ p * (Real.exp (c ^ 2 / (2 * κ)) * Real.exp (-(κ / 2) * τ ^ 2)) := by gcongr
    _ = _ := by ring

/-- A continuous function bounded by `A τᵖ e^{cτ} e^{−κτ²}` on `(0, ∞)` is integrable there. -/
theorem integrableOn_of_gauss_bound {f : ℝ → ℂ} (hf : Continuous f) (A : ℝ) (p : ℕ) (c : ℝ)
    {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ τ : ℝ, 0 < τ → ‖f τ‖ ≤ A * (τ ^ p * Real.exp (c * τ) * Real.exp (-(κ * τ ^ 2)))) :
    IntegrableOn f (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_pow_mul_exp_mul_gauss p c hκ).const_mul A)
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact hb τ hτ

/-! ### The kernel and the moments -/

/-- `e^{−bτ − zτ²/2}`. -/
noncomputable def parisKernel (b z : ℂ) (τ : ℝ) : ℂ := cexp (-(b * τ) - z * τ ^ 2 / 2)

theorem norm_parisKernel (b z : ℂ) (τ : ℝ) :
    ‖parisKernel b z τ‖ = Real.exp (-(b.re * τ)) * Real.exp (-(z.re / 2 * τ ^ 2)) := by
  rw [parisKernel, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [pow_two]
  ring

theorem continuous_parisKernel (b z : ℂ) : Continuous (parisKernel b z) := by
  unfold parisKernel; fun_prop

theorem hasDerivAt_parisKernel (b z : ℂ) (τ : ℝ) :
    HasDerivAt (parisKernel b z) ((-b - z * τ) * parisKernel b z τ) τ := by
  have h1 : HasDerivAt (fun u : ℂ => cexp (-(b * u) - z * u ^ 2 / 2))
      (cexp (-(b * τ) - z * (τ : ℂ) ^ 2 / 2) * (-b - z * τ)) (τ : ℂ) := by
    refine HasDerivAt.cexp ?_
    have h1 := (hasDerivAt_id' (τ : ℂ)).const_mul b
    have h2 := ((hasDerivAt_pow 2 (τ : ℂ)).const_mul z).div_const 2
    exact (h1.neg.sub h2).congr_deriv (by push_cast; ring)
  have := h1.comp_ofReal
  rw [mul_comm] at this
  exact this

/-- `M_k(b, z) = ∫₀^∞ τᵏ e^{−bτ − zτ²/2} dτ`. -/
noncomputable def parisMoment (k : ℕ) (b z : ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (τ : ℂ) ^ k * parisKernel b z τ

theorem integrableOn_pow_mul_parisKernel (k : ℕ) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun τ : ℝ => (τ : ℂ) ^ k * parisKernel b z τ) (Ioi 0) := by
  refine integrableOn_of_gauss_bound (by have := continuous_parisKernel b z; fun_prop) 1 k
    (-b.re) (κ := z.re / 2) (by positivity) fun τ hτ => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, norm_parisKernel,
    one_mul, neg_mul, mul_assoc]

theorem tendsto_pow_mul_parisKernel (k : ℕ) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun τ : ℝ => (τ : ℂ) ^ k * parisKernel b z τ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  filter_upwards [eventually_ge_atTop (2 * (|b.re| + 1) / z.re), eventually_gt_atTop 0] with τ hτ h0
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, norm_parisKernel,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : 2 * (|b.re| + 1) ≤ τ * z.re := (div_le_iff₀ hz).mp hτ
  have h2 : -b.re ≤ |b.re| := neg_le_abs _
  nlinarith

/-- `b M₀ + z M₁ = 1`. -/
theorem parisMoment_rec_zero (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    b * parisMoment 0 b z + z * parisMoment 1 b z = 1 := by
  have hA : IntegrableOn (fun τ : ℝ => -b * ((τ : ℂ) ^ 0 * parisKernel b z τ)) (Ioi 0) :=
    (integrableOn_pow_mul_parisKernel 0 b hz).const_mul _
  have hB : IntegrableOn (fun τ : ℝ => z * ((τ : ℂ) ^ 1 * parisKernel b z τ)) (Ioi 0) :=
    (integrableOn_pow_mul_parisKernel 1 b hz).const_mul _
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (f := parisKernel b z)
    (f' := fun τ : ℝ => -b * ((τ : ℂ) ^ 0 * parisKernel b z τ) -
      z * ((τ : ℂ) ^ 1 * parisKernel b z τ)) (m := 0)
    (continuous_parisKernel b z).continuousWithinAt
    (fun τ _ => (hasDerivAt_parisKernel b z τ).congr_deriv (by ring))
    (hA.sub hB) (by simpa using tendsto_pow_mul_parisKernel 0 b hz)
  rw [integral_sub hA hB, integral_const_mul, integral_const_mul] at hF
  have h0 : parisKernel b z 0 = 1 := by simp [parisKernel]
  rw [h0] at hF
  simp only [parisMoment]
  linear_combination -hF

/-- `(k + 1) M_k − b M_{k+1} − z M_{k+2} = 0`. -/
theorem parisMoment_rec (k : ℕ) (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    ((k : ℂ) + 1) * parisMoment k b z - b * parisMoment (k + 1) b z -
      z * parisMoment (k + 2) b z = 0 := by
  have hA : IntegrableOn (fun τ : ℝ => ((k : ℂ) + 1) * ((τ : ℂ) ^ k * parisKernel b z τ))
      (Ioi 0) := (integrableOn_pow_mul_parisKernel k b hz).const_mul _
  have hB : IntegrableOn (fun τ : ℝ => b * ((τ : ℂ) ^ (k + 1) * parisKernel b z τ)) (Ioi 0) :=
    (integrableOn_pow_mul_parisKernel (k + 1) b hz).const_mul _
  have hC : IntegrableOn (fun τ : ℝ => z * ((τ : ℂ) ^ (k + 2) * parisKernel b z τ)) (Ioi 0) :=
    (integrableOn_pow_mul_parisKernel (k + 2) b hz).const_mul _
  have hAB : IntegrableOn (fun τ : ℝ => ((k : ℂ) + 1) * ((τ : ℂ) ^ k * parisKernel b z τ) -
      b * ((τ : ℂ) ^ (k + 1) * parisKernel b z τ)) (Ioi 0) := hA.sub hB
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (τ : ℂ) ^ (k + 1) * parisKernel b z τ)
      (((k : ℂ) + 1) * ((τ : ℂ) ^ k * parisKernel b z τ) -
        b * ((τ : ℂ) ^ (k + 1) * parisKernel b z τ) -
        z * ((τ : ℂ) ^ (k + 2) * parisKernel b z τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) ^ (k + 1)) (((k : ℂ) + 1) * (τ : ℂ) ^ k) τ := by
      have := (hasDerivAt_pow (k + 1) (τ : ℂ)).comp_ofReal
      simpa using this
    exact (h1.mul (hasDerivAt_parisKernel b z τ)).congr_deriv (by ring)
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (f := fun τ : ℝ => (τ : ℂ) ^ (k + 1) * parisKernel b z τ) (m := 0)
    (by have := continuous_parisKernel b z; exact (by fun_prop : Continuous _).continuousWithinAt)
    (fun τ _ => hd τ) (hAB.sub hC) (tendsto_pow_mul_parisKernel (k + 1) b hz)
  rw [integral_sub hAB hC, integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const_mul] at hF
  simpa [parisMoment] using hF

/-! ### The closed form -/

/-- **DLMF 7.7.6** at `x = 0`: `M₀ = z^{−1/2} d(b/z^{1/2})`. -/
theorem parisMoment_zero (b : ℂ) {z : ℂ} (hz : 0 < z.re) :
    parisMoment 0 b z = parisD (b / z ^ (1 / 2 : ℂ)) / z ^ (1 / 2 : ℂ) := by
  obtain ⟨hs2, hsre, -⟩ := cpow_half_props hz
  set s := z ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have harg : z.arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.mp h).1; linarith
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h22 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h20 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hA : (z / 2) ^ (1 / 2 : ℂ) = s / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num), ofReal_cpow_half (by norm_num),
      show Real.sqrt (1 / 2) = 1 / Real.sqrt 2 by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
    push_cast; ring
  have hB : ((π : ℂ) / (z / 2)) ^ (1 / 2 : ℂ) = 2 * ((Real.sqrt (π / 2) : ℝ) : ℂ) / s := by
    rw [show (π : ℂ) / (z / 2) = ((2 * π : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp,
      ofReal_pos_mul_cpow (by positivity), ofReal_cpow_half (by positivity),
      Complex.inv_cpow _ _ harg,
      show Real.sqrt (2 * π) = 2 * Real.sqrt (π / 2) by
        rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]]
    push_cast; ring
  have h := dlmf_7_7_6 (a := z / 2) (by simp; linarith) (b / 2) 0 0
  have hL : parisMoment 0 b z = ∫ t in Ioi (0 : ℝ), cexp (-(z / 2 * t ^ 2 + 2 * (b / 2) * t + 0)) := by
    rw [parisMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [pow_zero, one_mul, parisKernel]
    congr 1; ring
  rw [hL, h, hA, hB, parisD]
  have e1 : ((b / 2) ^ 2 - z / 2 * 0) / (z / 2) = (b / s) ^ 2 / 2 := by
    rw [← hs2]; field_simp; ring
  have e2 : s / ((Real.sqrt 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) + b / 2 / (s / ((Real.sqrt 2 : ℝ) : ℂ)) =
      b / s / ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, zero_add]
    field_simp
    linear_combination b * h22
  rw [e1, e2]
  ring

/-- **`M_k = k! z^{−(k+1)/2} (p_k(χ) d(χ) − q_k(χ))`**, `χ = b/z^{1/2}`. -/
theorem parisMoment_eq (b : ℂ) {z : ℂ} (hz : 0 < z.re) : ∀ k : ℕ,
    parisMoment k b z = (k ! : ℂ) / (z ^ (1 / 2 : ℂ)) ^ (k + 1) *
      (parisP k (b / z ^ (1 / 2 : ℂ)) * parisD (b / z ^ (1 / 2 : ℂ)) -
        parisQ k (b / z ^ (1 / 2 : ℂ))) := by
  obtain ⟨hs2, hsre, -⟩ := cpow_half_props hz
  set s := z ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h0 : parisMoment 0 b z = parisD (b / s) / s := parisMoment_zero b hz
  have h1 : parisMoment 1 b z = (1 - b / s * parisD (b / s)) / s ^ 2 := by
    have := parisMoment_rec_zero b hz
    rw [h0] at this
    rw [eq_div_iff (pow_ne_zero 2 hs0)]
    linear_combination this + parisMoment 1 b z * hs2
  intro k
  induction k using Nat.twoStepInduction with
  | zero => rw [h0]; simp [parisP, parisQ]; ring
  | one => rw [h1]; simp [parisP, parisQ]; ring
  | more k ih0 ih1 =>
    have hrec := parisMoment_rec k b hz
    rw [ih0, ih1] at hrec
    have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    rw [parisP, parisQ]
    have hf2 : ((k + 2) ! : ℂ) = ((k : ℂ) + 2) * (((k : ℂ) + 1) * (k ! : ℂ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf1 : ((k + 1) ! : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf2]
    rw [hf1] at hrec
    have hzs : z = s ^ 2 := hs2.symm
    have key : z * parisMoment (k + 2) b z =
        ((k : ℂ) + 1) * ((k ! : ℂ) / s ^ (k + 1) *
          (parisP k (b / s) * parisD (b / s) - parisQ k (b / s))) -
        b * (((k : ℂ) + 1) * (k ! : ℂ) / s ^ (k + 1 + 1) *
          (parisP (k + 1) (b / s) * parisD (b / s) - parisQ (k + 1) (b / s))) := by
      linear_combination -hrec
    have : parisMoment (k + 2) b z = (((k : ℂ) + 1) * ((k ! : ℂ) / s ^ (k + 1) *
          (parisP k (b / s) * parisD (b / s) - parisQ k (b / s))) -
        b * (((k : ℂ) + 1) * (k ! : ℂ) / s ^ (k + 1 + 1) *
          (parisP (k + 1) (b / s) * parisD (b / s) - parisQ (k + 1) (b / s)))) / s ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hs0), ← key, hzs]; ring
    rw [this]
    field_simp
    ring

end Azurite.DLMF
