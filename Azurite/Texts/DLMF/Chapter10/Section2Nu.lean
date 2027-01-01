/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# DLMF §10.2(ii): `J_ν(z)` as a function of `ν`

* For fixed `z ≠ 0` each branch of `J_ν(z)` is entire in `ν` (`dlmf_10_2_2_entire_nu`,
  `dlmf_10_2_2_entire_nu_branch`): `E_ν(z) = ∑ c_k(ν)(¼z²)^k` is differentiated termwise in `ν`
  (`hasDerivAt_besselE_nu`), with the uniform bound on `1/Γ`.
* `∂J_ν(z)/∂ν = ln(½z) J_ν(z) + (½z)^ν ∑ c_k′(ν)(¼z²)^k` (`hasDerivAt_besselJ_nu`,
  `besselJD_eq`); the coefficients `c_k′` are again those of an entire series (Cauchy's estimate,
  `besselCD_entire`), and differentiating `k(ν+k)c_k = −c_{k−1}` gives
  `z² D″ + z D′ + (z² − ν²) D = 2ν J_ν` for `D = ∂J_ν/∂ν` (`besselJD_ode`). This is what makes
  the limiting value `Y_n` of 10.2.4 a solution of 10.2.1.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The coefficients as functions of `ν` -/

theorem differentiable_besselC (k : ℕ) : Differentiable ℂ fun μ => besselC μ k := by
  have e : (fun μ : ℂ => besselC μ k) = fun μ => (-1) ^ k / (k ! : ℂ) * (Gamma (μ + k + 1))⁻¹ :=
    funext fun μ => by rw [besselC]; ring
  rw [e]
  exact (differentiable_one_div_Gamma.comp
    ((differentiable_id.add_const (k : ℂ)).add_const 1)).const_mul _

/-- `c_k′(ν)`. -/
noncomputable def besselCD (ν : ℂ) (k : ℕ) : ℂ := deriv (fun μ => besselC μ k) ν

theorem hasDerivAt_besselC (ν : ℂ) (k : ℕ) :
    HasDerivAt (fun μ => besselC μ k) (besselCD ν k) ν :=
  (differentiable_besselC k ν).hasDerivAt

/-- `(k+1) c_{k+1} + (k+1)(ν+k+1) c_{k+1}′ = −c_k′`: the derivative of `besselC_rec`. -/
theorem besselCD_rec (ν : ℂ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * besselC ν (k + 1) +
      ((k + 1 : ℕ) : ℂ) * (ν + (k + 1 : ℕ)) * besselCD ν (k + 1) = -besselCD ν k := by
  have h1 : HasDerivAt (fun μ => -besselC μ k) (((k + 1 : ℕ) : ℂ) * besselC ν (k + 1) +
      ((k + 1 : ℕ) : ℂ) * (ν + (k + 1 : ℕ)) * besselCD ν (k + 1)) ν := by
    have h := (((hasDerivAt_id' ν).add_const ((k + 1 : ℕ) : ℂ)).const_mul
      ((k + 1 : ℕ) : ℂ)).mul (hasDerivAt_besselC ν (k + 1))
    have e : (fun μ => -besselC μ k) =
        fun μ => ((k + 1 : ℕ) : ℂ) * (μ + ((k + 1 : ℕ) : ℂ)) * besselC μ (k + 1) :=
      funext fun μ => (besselC_rec μ k).symm
    rw [e]; exact h.congr_deriv (by ring)
  exact h1.unique (hasDerivAt_besselC ν k).neg

theorem besselCD_entire (ν : ℂ) : IsEntireCoeff (besselCD ν) := by
  intro R hR
  obtain ⟨B, hB⟩ := exists_norm_inv_Gamma_le (‖ν‖ + 1)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_pow_div_factorial R).mul_left B) ?_
  filter_upwards [eventually_ge_atTop ⌈‖ν‖ + 1⌉₊] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hd : ‖besselCD ν k‖ ≤ B / k ! / 1 :=
    norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (differentiable_besselC k).diffContOnCl
      fun μ hμ => by
        rw [norm_besselC_le]
        have hμ' : ‖μ‖ ≤ ‖ν‖ + 1 := by
          rw [mem_sphere_iff_norm] at hμ
          have := norm_le_norm_add_norm_sub' μ ν
          linarith
        exact div_le_div_of_nonneg_right (hB μ hμ' k hk) hf.le
  rw [div_one] at hd
  calc ‖besselCD ν k‖ * R ^ k ≤ B / k ! * R ^ k := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = B * (R ^ k / k !) := by ring

/-! ### `E_ν(z)` and `J_ν(z)` in `ν` -/

/-- Termwise differentiation of `E_ν(z) = ∑ c_k(ν) uᵏ` in `ν`. -/
theorem hasDerivAt_besselE_nu (ν u : ℂ) :
    HasDerivAt (fun μ => pseries (besselC μ) u) (pseries (besselCD ν) u) ν := by
  refine (hasDerivAt_tsum_of_eventually_le (F := fun k μ => besselC μ k * u ^ k)
    (F' := fun k μ => besselCD μ k * u ^ k)
    (fun k μ => (hasDerivAt_besselC μ k).mul_const _) (fun R => ?_) ν).2
  obtain ⟨B, hB⟩ := exists_norm_inv_Gamma_le R
  refine ⟨fun k => B * (‖u‖ ^ k / k !), (Real.summable_pow_div_factorial ‖u‖).mul_left B, ⌈R⌉₊,
    fun k hk μ hμ => ?_⟩
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_pow, norm_besselC_le]
  calc ‖(Gamma (μ + k + 1))⁻¹‖ / k ! * ‖u‖ ^ k ≤ B / k ! * ‖u‖ ^ k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hB μ hμ k hk) hf.le)
          (by positivity)
    _ = B * (‖u‖ ^ k / k !) := by ring

theorem differentiable_besselE_nu (z : ℂ) : Differentiable ℂ fun ν => besselE ν z :=
  fun ν => (hasDerivAt_besselE_nu ν (1 / 4 * z ^ 2)).differentiableAt

/-- `∂J_ν(z)/∂ν`. -/
noncomputable def besselJD (ν z : ℂ) : ℂ := deriv (fun μ => besselJ μ z) ν

/-- `∂J_ν(z)/∂ν = ln(½z) J_ν(z) + (½z)^ν ∑ c_k′(ν)(¼z²)^k` for `z ≠ 0`. -/
theorem hasDerivAt_besselJ_nu (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun μ => besselJ μ z)
      (log (1 / 2 * z) * besselJ ν z + (1 / 2 * z) ^ ν * qser (besselCD ν) z) ν := by
  have hq : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
  have e : (fun μ => besselJ μ z) =
      fun μ => exp (log (1 / 2 * z) * μ) * pseries (besselC μ) (1 / 4 * z ^ 2) :=
    funext fun μ => by rw [besselJ_eq_mul_besselE, cpow_def_of_ne_zero hq]; rfl
  rw [e]
  have := (((hasDerivAt_id ν).const_mul (log (1 / 2 * z))).cexp).mul
    (hasDerivAt_besselE_nu ν (1 / 4 * z ^ 2))
  refine this.congr_deriv ?_
  rw [besselJ_eq_mul_besselE, cpow_def_of_ne_zero hq,
    show besselE ν z = pseries (besselC ν) (1 / 4 * z ^ 2) from rfl]
  simp only [id, mul_one, qser]
  ring

theorem besselJD_eq (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJD ν z = log (1 / 2 * z) * besselJ ν z + (1 / 2 * z) ^ ν * qser (besselCD ν) z :=
  (hasDerivAt_besselJ_nu ν hz).deriv

/-- **DLMF §10.2(ii)**: for fixed `z ≠ 0`, the principal branch of `J_ν(z)` is entire in `ν`. -/
theorem dlmf_10_2_2_entire_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => besselJ ν z :=
  fun ν => (hasDerivAt_besselJ_nu ν hz).differentiableAt

/-- **DLMF §10.2(ii)**: every branch `exp(ν(ln(½z) + 2πim)) E_ν(z)` of `J_ν(z)` (`m = 0` is the
principal one) is entire in `ν`. -/
theorem dlmf_10_2_2_entire_nu_branch (z : ℂ) (m : ℤ) :
    Differentiable ℂ fun ν => exp (ν * (log (1 / 2 * z) + 2 * π * I * m)) * besselE ν z :=
  ((differentiable_id.mul_const _).cexp).mul (differentiable_besselE_nu z)

theorem besselJ_eq_branch_zero {z : ℂ} (hz : z ≠ 0) (ν : ℂ) :
    besselJ ν z = exp (ν * (log (1 / 2 * z) + 2 * π * I * (0 : ℤ))) * besselE ν z := by
  rw [besselJ_eq_mul_besselE, cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hz)]
  simp [mul_comm]

/-! ### The equation satisfied by `∂J_ν/∂ν` -/

/-- A series identity: if `(k+1)(ν+k+1) b_{k+1} + b_k = d_k` then
`u B″ + (ν+1) B′ + B = D` for `B = ∑ bₖ uᵏ`, `D = ∑ dₖ uᵏ`. -/
theorem pseries_ode_of_rec {b d : ℕ → ℂ} (hb : IsEntireCoeff b) (hd : IsEntireCoeff d) (ν u : ℂ)
    (hr : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * (ν + (k + 1 : ℕ)) * b (k + 1) + b k = d k) :
    u * pseries (pshift (pshift b)) u + (ν + 1) * pseries (pshift b) u + pseries b u =
      pseries d u := by
  have h0 := hb.summable u
  have h1 := hb.shift.summable u
  have hD := hd.summable u
  have key : ∀ k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * b (k + 1) * u ^ k =
      d k * u ^ k - b k * u ^ k - (ν + 1) * (pshift b k * u ^ k) := by
    intro k
    have h := hr k
    simp only [pshift]
    push_cast at h
    linear_combination (u ^ k) * h
  have h3 : Summable fun k : ℕ => (k : ℂ) * ((k : ℂ) + 1) * b (k + 1) * u ^ k := by
    simp_rw [key]; exact (hD.sub h0).sub (h1.mul_left _)
  have hT : ∑' k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * b (k + 1) * u ^ k =
      u * pseries (pshift (pshift b)) u := by
    rw [h3.tsum_eq_zero_add, pseries, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, zero_add, pshift, Nat.cast_add, Nat.cast_one]
    exact tsum_congr fun k => by ring
  have hS : ∑' k : ℕ, (k : ℂ) * ((k : ℂ) + 1) * b (k + 1) * u ^ k =
      pseries d u - pseries b u - (ν + 1) * pseries (pshift b) u := by
    simp_rw [key]
    rw [pseries, pseries, pseries, (hD.sub h0).tsum_sub (h1.mul_left _), hD.tsum_sub h0,
      tsum_mul_left]
  rw [← hT, hS]; ring

theorem neg_pshift_entire {a : ℕ → ℂ} (ha : IsEntireCoeff a) :
    IsEntireCoeff fun k => -pshift a k := by
  intro R hR; simpa using ha.shift R hR

/-- `u H″ + (ν+1) H′ + H = −G′` for `H = ∑ c_k′(ν) uᵏ`, `G = ∑ c_k(ν) uᵏ`. -/
theorem besselH_ode (ν u : ℂ) :
    u * pseries (pshift (pshift (besselCD ν))) u + (ν + 1) * pseries (pshift (besselCD ν)) u +
      pseries (besselCD ν) u = -pseries (pshift (besselC ν)) u := by
  rw [pseries_ode_of_rec (besselCD_entire ν) (neg_pshift_entire (besselC_entire ν)) ν u
    (fun k => ?_)]
  · rw [pseries, pseries, ← tsum_neg]; exact tsum_congr fun k => by ring
  · have h := besselCD_rec ν k
    simp only [pshift]; push_cast at h ⊢
    linear_combination h

/-- `D_ν(z) = ln(½z) J_ν(z) + (½z)^ν H(¼z²)` as a function of `z`. -/
noncomputable def besselJDz (ν z : ℂ) : ℂ :=
  log (1 / 2 * z) * besselJ ν z + (1 / 2 * z) ^ ν * qser (besselCD ν) z

/-- `D_ν′`. -/
noncomputable def besselJDz1 (ν z : ℂ) : ℂ :=
  z⁻¹ * besselJ ν z + log (1 / 2 * z) * besselJ1 ν z +
    (ν * (1 / 2 * z) ^ (ν - 1) * (1 / 2) * qser (besselCD ν) z +
      (1 / 2 * z) ^ ν * qser1 (besselCD ν) z)

/-- `D_ν″`. -/
noncomputable def besselJDz2 (ν z : ℂ) : ℂ :=
  (-(z ^ 2)⁻¹ * besselJ ν z + z⁻¹ * besselJ1 ν z) +
      (z⁻¹ * besselJ1 ν z + log (1 / 2 * z) * besselJ2 ν z) +
    ((ν * ((ν - 1) * (1 / 2 * z) ^ (ν - 1 - 1) * (1 / 2)) * (1 / 2) * qser (besselCD ν) z +
        ν * (1 / 2 * z) ^ (ν - 1) * (1 / 2) * qser1 (besselCD ν) z) +
      (ν * (1 / 2 * z) ^ (ν - 1) * (1 / 2) * qser1 (besselCD ν) z +
        (1 / 2 * z) ^ ν * qser2 (besselCD ν) z))

theorem hasDerivAt_log_half {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => log (1 / 2 * w)) z⁻¹ z := by
  have h0 : HasDerivAt (fun w : ℂ => 1 / 2 * w) (1 / 2) z := by
    simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℂ)
  refine (HasDerivAt.clog h0 (half_mul_mem_slitPlane hz)).congr_deriv ?_
  have := slitPlane_ne_zero hz
  field_simp

theorem hasDerivAt_besselJDz (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJDz ν) (besselJDz1 ν z) z :=
  ((hasDerivAt_log_half hz).mul (hasDerivAt_besselJ ν hz)).add
    ((hasDerivAt_half_cpow ν hz).mul ((besselCD_entire ν).hasDerivAt_qser z))

theorem hasDerivAt_besselJDz1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJDz1 ν) (besselJDz2 ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
  have hP1 : HasDerivAt (fun w : ℂ => ν * (1 / 2 * w) ^ (ν - 1) * (1 / 2))
      (ν * ((ν - 1) * (1 / 2 * z) ^ (ν - 1 - 1) * (1 / 2)) * (1 / 2)) z :=
    ((hasDerivAt_half_cpow (ν - 1) hz).const_mul ν).mul_const (1 / 2 : ℂ)
  exact ((hinv.mul (hasDerivAt_besselJ ν hz)).add
    ((hasDerivAt_log_half hz).mul (hasDerivAt_besselJ1 ν hz))).add
    ((hP1.mul ((besselCD_entire ν).hasDerivAt_qser z)).add
      ((hasDerivAt_half_cpow ν hz).mul ((besselCD_entire ν).hasDerivAt_qser1 z)))

theorem besselJD_eventuallyEq (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (fun w => besselJD ν w) =ᶠ[𝓝 z] besselJDz ν :=
  Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun _ hw =>
    besselJD_eq ν (slitPlane_ne_zero hw)

/-- `z² D″ + z D′ + (z² − ν²) D = 2ν J_ν` for `D = ∂J_ν/∂ν` (in `z`), on the cut plane. -/
theorem besselJDz_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * besselJDz2 ν z + z * besselJDz1 ν z + (z ^ 2 - ν ^ 2) * besselJDz ν z =
      2 * ν * besselJ ν z := by
  have hz0 := slitPlane_ne_zero hz
  have hG := besselG_ode ν (1 / 4 * z ^ 2)
  have hH := besselH_ode ν (1 / 4 * z ^ 2)
  simp only [besselJDz, besselJDz1, besselJDz2, besselJ1, besselJ2, qser, qser1, qser2,
    half_cpow_sub_one hz0, besselJ_eq_mul_besselE, besselE_eq_qser]
  generalize log (1 / 2 * z) = L
  generalize (1 / 2 * z) ^ ν = p
  generalize pseries (besselC ν) (1 / 4 * z ^ 2) = G0 at hG ⊢
  generalize pseries (pshift (besselC ν)) (1 / 4 * z ^ 2) = G1 at hG hH ⊢
  generalize pseries (pshift (pshift (besselC ν))) (1 / 4 * z ^ 2) = G2 at hG ⊢
  generalize pseries (besselCD ν) (1 / 4 * z ^ 2) = H0 at hH ⊢
  generalize pseries (pshift (besselCD ν)) (1 / 4 * z ^ 2) = H1 at hH ⊢
  generalize pseries (pshift (pshift (besselCD ν))) (1 / 4 * z ^ 2) = H2 at hH ⊢
  field_simp
  linear_combination (4 * L * p * z ^ 2) * hG + (4 * p * z ^ 2) * hH

/-- The same with `deriv`: `∂J_ν(z)/∂ν` satisfies `z² D″ + z D′ + (z² − ν²) D = 2ν J_ν(z)`. -/
theorem besselJD_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv fun w => besselJD ν w) z + z * deriv (fun w => besselJD ν w) z +
      (z ^ 2 - ν ^ 2) * besselJD ν z = 2 * ν * besselJ ν z := by
  have e1 : deriv (fun w => besselJD ν w) =ᶠ[𝓝 z] besselJDz1 ν :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw => by
      rw [(besselJD_eventuallyEq ν hw).deriv_eq]; exact (hasDerivAt_besselJDz ν hw).deriv
  rw [e1.deriv_eq, (hasDerivAt_besselJDz1 ν hz).deriv, (besselJD_eventuallyEq ν hz).deriv_eq,
    (hasDerivAt_besselJDz ν hz).deriv, besselJD_eq ν (slitPlane_ne_zero hz)]
  exact besselJDz_ode ν hz

theorem hasDerivAt_besselJD (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => besselJD ν w) (besselJDz1 ν z) z :=
  (hasDerivAt_besselJDz ν hz).congr_of_eventuallyEq (besselJD_eventuallyEq ν hz)

end Azurite.DLMF
