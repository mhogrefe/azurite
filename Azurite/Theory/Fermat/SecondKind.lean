/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Assembly
public import Azurite.Theory.Fermat.SecondSum

@[expose] public section

/-!
# The quasi-periodic function of the conjugate character

`docs/schneider_beta_plan.md`, F8.3–F8.4.

* `Setup.fderiv_theta_eq`: implicit differentiation of `θ(U(Z_i(e)) − e) = 0`.
* `Setup.conj_sum_enum`: the residue formula `Good.conj_sum` for the enumerated zeros.
* `wS k = sg^r·cg^s = dx/fS k` and its derivative.
* `Setup.sum_ldD`: the derivative of the residue formula with respect to the pole.
* **`Setup.dd_Rf`**: the function `Rf(e) = Σ_g conj χ_k(g)·ld(U g φ₁ − e)(dU g φ₁)` has the
  algebraic derivative
  `∂_v Rf = wS(φ₁)dx(φ₁)·Σ_i conj χ_k(γ_i)·wS(Z_i)⁻¹·dx_i(v)·(qw(φ₁)·t_i + t_i²)`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-! ### The function `dx/fS` -/

/-- `u^r·v^s`. -/
noncomputable def wS (k : Idx N) (φ : ℂ) : ℂ := sg N φ ^ k.1.1.val * cg N φ ^ k.1.2.val

/-- The logarithmic derivative of `wS` with respect to `x`. -/
noncomputable def qw (k : Idx N) (φ : ℂ) : ℂ :=
  1 / (N : ℂ) * ((k.1.1.val : ℂ) * (sg N φ)⁻¹ ^ N - (k.1.2.val : ℂ) * (cg N φ)⁻¹ ^ N)

omit [NeZero N] in
theorem wS_ne_zero (k : Idx N) {φ : ℂ} (hφ : φ ∈ oS) : wS k φ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (sg_ne_zero hφ)) (pow_ne_zero _ (cg_ne_zero hφ))

omit [NeZero N] in
theorem cpow_neg_eα {x : ℂ} (hx : x ≠ 0) (k : Idx N) :
    x ^ ((-eα k : ℝ) : ℂ) = x / (x ^ ((2 : ℂ) / N)) ^ k.1.1.val := by
  have h : ((-eα k : ℝ) : ℂ) = 1 - (k.1.1.val : ℂ) * ((2 : ℂ) / N) := by
    simp only [eα, ea]
    push_cast
    ring
  rw [h, Complex.cpow_sub _ _ hx, Complex.cpow_one, Complex.cpow_nat_mul]

omit [NeZero N] in
theorem cpow_neg_eβ {x : ℂ} (hx : x ≠ 0) (k : Idx N) :
    x ^ ((-eβ k : ℝ) : ℂ) = x / (x ^ ((2 : ℂ) / N)) ^ k.1.2.val := by
  have h : ((-eβ k : ℝ) : ℂ) = 1 - (k.1.2.val : ℂ) * ((2 : ℂ) / N) := by
    simp only [eβ, eb]
    push_cast
    ring
  rw [h, Complex.cpow_sub _ _ hx, Complex.cpow_one, Complex.cpow_nat_mul]

omit [NeZero N] in
theorem fS_mul_wS (k : Idx N) {φ : ℂ} (hφ : φ ∈ oS) : fS k φ * wS k φ = dx φ := by
  have hs := sin_ne_zero_of_mem_oS hφ
  have hc := cos_ne_zero_of_mem_oS hφ
  have h1 := sg_ne_zero (N := N) hφ
  have h2 := cg_ne_zero (N := N) hφ
  simp only [fS, sF, wS, dx]
  rw [cpow_neg_eα hs, cpow_neg_eβ hc]
  simp only [sg, cg] at h1 h2 ⊢
  field_simp

theorem hasDerivAt_wS (k : Idx N) {φ : ℂ} (hφ : φ ∈ oS) :
    HasDerivAt (wS k) (wS k φ * (qw k φ * dx φ)) φ := by
  have h1 := hasDerivAt_pow_log (hasDerivAt_sg (N := N) hφ) k.1.1.val
  have h2 := hasDerivAt_pow_log (hasDerivAt_cg (N := N) hφ) k.1.2.val
  have h := hasDerivAt_mul_log h1 h2
  have h' : HasDerivAt (wS k) (sg N φ ^ k.1.1.val * cg N φ ^ k.1.2.val
      * (k.1.1.val * (1 / (N : ℂ) * (sg N φ)⁻¹ ^ N * dx φ)
        + k.1.2.val * -(1 / (N : ℂ) * (cg N φ)⁻¹ ^ N * dx φ))) φ := h
  convert h' using 1
  simp only [wS, qw]
  ring

theorem hasDerivAt_hP_pole {z φ₁ : ℂ} (hne : Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2 ≠ 0) :
    HasDerivAt (fun φ => hP φ z) (dx φ₁ * hP φ₁ z ^ 2) φ₁ := by
  have h := ((hasDerivAt_sin_sq φ₁).const_sub (Complex.sin z ^ 2)).inv hne
  have h' : HasDerivAt (fun φ => hP φ z)
      (-(-dx φ₁) / (Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) ^ 2) φ₁ := h
  convert h' using 1
  rw [hP]
  field_simp

namespace Setup

variable {T : FermatTheta N} (S : Setup T)

/-- Implicit differentiation of `θ(U(Z_i(e)) − e) = 0`. -/
theorem fderiv_theta_eq {e : Idx N → ℂ} (he : e ∈ S.O) (i : Idx N) (v : Idx N → ℂ) :
    fderiv ℂ T.θ (U (S.γ i) (S.Zf e i) - e) v
      = deriv (T.mθ e (S.γ i)) (S.Zf e i) * fderiv ℂ (fun e => S.Zf e i) e v := by
  have hmem := S.L.mem e he i
  have hZ := S.L.hasFDerivAt_coord he i
  have hU : HasFDerivAt (U (S.γ i))
      ((1 : ℂ →L[ℂ] ℂ).smulRight (dU (S.γ i) (S.Zf e i))) (S.Zf e i) :=
    (hasDerivAt_U _ (mem_Sdom_of_mem_oS hmem)).hasFDerivAt
  have hin : HasFDerivAt (fun e' => U (S.γ i) (S.Zf e' i) - e')
      (((1 : ℂ →L[ℂ] ℂ).smulRight (dU (S.γ i) (S.Zf e i))).comp
        (fderiv ℂ (fun e => S.Zf e i) e) - ContinuousLinearMap.id ℂ (Idx N → ℂ)) e := by
    have hcomp := HasFDerivAt.comp e hU hZ
    have hsub := hcomp.sub (hasFDerivAt_id e)
    exact hsub
  have hF : HasFDerivAt (fun e' => T.θ (U (S.γ i) (S.Zf e' i) - e'))
      ((fderiv ℂ T.θ (U (S.γ i) (S.Zf e i) - e)).comp
        (((1 : ℂ →L[ℂ] ℂ).smulRight (dU (S.γ i) (S.Zf e i))).comp
          (fderiv ℂ (fun e => S.Zf e i) e) - ContinuousLinearMap.id ℂ (Idx N → ℂ))) e :=
    (T.differentiable _).hasFDerivAt.comp e hin
  have hzero : (fun e' => T.θ (U (S.γ i) (S.Zf e' i) - e')) =ᶠ[𝓝 e] fun _ => 0 := by
    filter_upwards [S.L.isOpen.mem_nhds he] with e' he'
    exact ((S.zeros e' he').1 i).2
  have h0 := hF.unique ((hasFDerivAt_const (0 : ℂ) e).congr_of_eventuallyEq hzero)
  have h1 := congrArg (fun A : (Idx N → ℂ) →L[ℂ] ℂ => A v) h0
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    ContinuousLinearMap.id_apply, map_sub, map_smul, smul_eq_mul, zero_apply] at h1
  rw [(T.hasDerivAt_mθ e (S.γ i) (mem_Sdom_of_mem_oS hmem)).deriv]
  linear_combination -h1

theorem mθ_pole_ne {e : Idx N → ℂ} (he : e ∈ S.O) (m : Idx N) (g : Grp N) :
    T.mθ e g (S.φ m) ≠ 0 := by
  intro h0
  obtain ⟨k, -, hk2⟩ := (S.zeros e he).2.1 g (S.φ m) (S.hφS m) h0
  exact S.hφO e he k m hk2

/-- **The residue formula for the conjugate character, for the enumerated zeros.** -/
theorem conj_sum_enum (k : Idx N) {e : Idx N → ℂ} (he : e ∈ S.O) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) (v : Idx N → ℂ) :
    (∑ i, (starRingEnd ℂ) (chi k (S.γ i)) * (fS k (S.Zf e i) * hP φ₁ (S.Zf e i))
        * fderiv ℂ (fun e => S.Zf e i) e v)
      + ∑ g, (starRingEnd ℂ) (chi k g) * (fS k φ₁ / dx φ₁) * T.ld (U g φ₁ - e) v = 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := S.zeros e he
  have hgood := S.good e he
  obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g s, s ∈ Z g ↔ s ∈ oS ∧ T.mθ e g s = 0 :=
    ⟨fun g => (hgood.finite_zeros g).1.toFinset, fun g s => Set.Finite.mem_toFinset _⟩
  have hsimple : ∀ g, ∀ s ∈ Z g, (analyticOrderAt (T.mθ e g) s).toNat = 1 := fun g s hs => by
    obtain ⟨hso, hs0⟩ := (hZ g s).mp hs
    obtain ⟨k', rfl, rfl⟩ := h2 g s hso hs0
    exact h4 k'
  have h := hgood.conj_sum k hφ₁ hne v Z hZ hsimple
  have h5 : (∑ g, ∑ s ∈ Z g, (starRingEnd ℂ) (chi k g) * (fS k s * hP φ₁ s)
        * (fderiv ℂ T.θ (U g s - e) v / deriv (T.mθ e g) s))
      = ∑ g, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ)
        * ((starRingEnd ℂ) (chi k g) * (fS k s * hP φ₁ s)
          * (fderiv ℂ T.θ (U g s - e) v / deriv (T.mθ e g) s)) :=
    Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s hs => by
      rw [hsimple g s hs, Nat.cast_one, one_mul]
  rw [h5, FermatTheta.sum_zeros_eq h1 h2 h3 h4 hZ (fun g s =>
    (starRingEnd ℂ) (chi k g) * (fS k s * hP φ₁ s)
      * (fderiv ℂ T.θ (U g s - e) v / deriv (T.mθ e g) s))] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.fderiv_theta_eq he i v,
    mul_div_cancel_left₀ _ (FermatTheta.deriv_mθ_ne_zero e (S.γ i) (h1 i).1 (h1 i).2 (h4 i))]

/-- The residue formula solved for the logarithmic derivatives at the pole. -/
theorem sum_ld_eq (k : Idx N) {e : Idx N → ℂ} (he : e ∈ S.O) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) (v : Idx N → ℂ) :
    ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ₁ - e) v
      = -wS k φ₁ * ∑ i, (starRingEnd ℂ) (chi k (S.γ i)) * (wS k (S.Zf e i))⁻¹
        * fderiv ℂ (xf S.Zf i) e v * hP φ₁ (S.Zf e i) := by
  have h := S.conj_sum_enum k he hφ₁ hne v
  have hw := wS_ne_zero k hφ₁
  have hdx := dx_ne_zero hφ₁
  have hf : fS k φ₁ ≠ 0 := fun h0 => hdx (by rw [← fS_mul_wS k hφ₁, h0, zero_mul])
  have h1 : ∑ g, (starRingEnd ℂ) (chi k g) * (fS k φ₁ / dx φ₁) * T.ld (U g φ₁ - e) v
      = (wS k φ₁)⁻¹ * ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ₁ - e) v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← fS_mul_wS k hφ₁]
    field_simp
  have h2 : ∑ i, (starRingEnd ℂ) (chi k (S.γ i)) * (fS k (S.Zf e i) * hP φ₁ (S.Zf e i))
        * fderiv ℂ (fun e => S.Zf e i) e v
      = ∑ i, (starRingEnd ℂ) (chi k (S.γ i)) * (wS k (S.Zf e i))⁻¹
        * fderiv ℂ (xf S.Zf i) e v * hP φ₁ (S.Zf e i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwi := wS_ne_zero k (S.L.mem e he i)
    have hfi : fS k (S.Zf e i) ≠ 0 := fun h0 => dx_ne_zero (S.L.mem e he i)
      (by rw [← fS_mul_wS k (S.L.mem e he i), h0, zero_mul])
    rw [S.L.fderiv_xf he, smul_apply, smul_eq_mul, ← fS_mul_wS k (S.L.mem e he i)]
    field_simp
  rw [h1, h2] at h
  have h3 : ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ₁ - e) v
      = wS k φ₁ * ((wS k φ₁)⁻¹ * ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ₁ - e) v) := by
    rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  rw [h3]
  linear_combination wS k φ₁ * h

/-- **The derivative of the residue formula with respect to the pole.** -/
theorem sum_ldD (k : Idx N) {e : Idx N → ℂ} (he : e ∈ S.O) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) (v : Idx N → ℂ) :
    ∑ g, (starRingEnd ℂ) (chi k g) * T.ldD (U g φ₁ - e) (dU g φ₁) v
      = -(wS k φ₁ * dx φ₁) * ∑ i, (starRingEnd ℂ) (chi k (S.γ i)) * (wS k (S.Zf e i))⁻¹
        * fderiv ℂ (xf S.Zf i) e v
        * (qw k φ₁ * hP φ₁ (S.Zf e i) + hP φ₁ (S.Zf e i) ^ 2) := by
  obtain ⟨c, hcdef⟩ : ∃ c : Idx N → ℂ, c = fun i =>
      (starRingEnd ℂ) (chi k (S.γ i)) * (wS k (S.Zf e i))⁻¹ * fderiv ℂ (xf S.Zf i) e v :=
    ⟨_, rfl⟩
  have hev : (fun φ => ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ - e) v)
      =ᶠ[𝓝 φ₁] fun φ => -wS k φ * ∑ i, c i * hP φ (S.Zf e i) := by
    have h1 : ∀ᶠ φ in 𝓝 φ₁, ∀ g, T.mθ e g φ ≠ 0 := eventually_all.mpr fun g =>
      ((T.differentiableOn_mθ e g).continuousOn.continuousAt
        (isOpen_oS.mem_nhds hφ₁)).eventually_ne (hne g)
    filter_upwards [isOpen_oS.mem_nhds hφ₁, h1] with φ hφ hφne
    rw [S.sum_ld_eq k he hφ hφne v, hcdef]
  have hL : HasDerivAt (fun φ => ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g φ - e) v)
      (∑ g, (starRingEnd ℂ) (chi k g) * T.ldD (U g φ₁ - e) (dU g φ₁) v) φ₁ :=
    HasDerivAt.fun_sum fun g _ => (T.hasDerivAt_ld_comp
      ((hasDerivAt_U g (mem_Sdom_of_mem_oS hφ₁)).sub_const e) (hne g) v).const_mul _
  have hZne : ∀ i, Complex.sin (S.Zf e i) ^ 2 - Complex.sin φ₁ ^ 2 ≠ 0 := fun i =>
    sin_sq_sub_ne_zero (oS_subset_cS (S.L.mem e he i)) hφ₁ fun h => by
      have := ((S.zeros e he).1 i).2
      rw [h] at this
      exact hne _ this
  have hR : HasDerivAt (fun φ => -wS k φ * ∑ i, c i * hP φ (S.Zf e i))
      (-(wS k φ₁ * (qw k φ₁ * dx φ₁)) * (∑ i, c i * hP φ₁ (S.Zf e i))
        + -wS k φ₁ * ∑ i, c i * (dx φ₁ * hP φ₁ (S.Zf e i) ^ 2)) φ₁ :=
    (hasDerivAt_wS k hφ₁).neg.mul
      (HasDerivAt.fun_sum fun i _ => (hasDerivAt_hP_pole (hZne i)).const_mul (c i))
  have h := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [h, hcdef]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quasi-periodic function of the conjugate character. -/
noncomputable def Rf (k m₁ : Idx N) (e : Idx N → ℂ) : ℂ :=
  ∑ g, (starRingEnd ℂ) (chi k g) * T.ld (U g (S.φ m₁) - e) (dU g (S.φ m₁))

theorem hasFDerivAt_ld_sub {a e : Idx N → ℂ} (hz : T.θ (a - e) ≠ 0) (w : Idx N → ℂ) :
    ∃ D : (Idx N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun e => T.ld (a - e) w) D e ∧
      ∀ v, D v = -T.ldD (a - e) v w := by
  have h1 := T.hasFDerivAt_ld_apply hz w
  have h2 : HasFDerivAt (fun e : Idx N → ℂ => a - e)
      (0 - ContinuousLinearMap.id ℂ (Idx N → ℂ)) e :=
    (hasFDerivAt_const a e).sub (hasFDerivAt_id e)
  refine ⟨_, h1.comp e h2, fun v => ?_⟩
  rw [ContinuousLinearMap.comp_apply, T.hasFDerivAt_ld_apply_apply]
  have h3 : (0 - ContinuousLinearMap.id ℂ (Idx N → ℂ)) v = -v := by simp
  rw [h3]
  exact T.ldD_neg_left _ _ _

/-- **The derivative of the quasi-periodic function is algebraic.** -/
theorem dd_Rf (k m₁ : Idx N) {e : Idx N → ℂ} (he : e ∈ S.O) (v : Idx N → ℂ) :
    DifferentiableAt ℂ (S.Rf k m₁) e ∧ dd v (S.Rf k m₁) e
      = (wS k (S.φ m₁) * dx (S.φ m₁)) * ∑ i, (starRingEnd ℂ) (chi k (S.γ i))
        * (wS k (S.Zf e i))⁻¹ * fderiv ℂ (xf S.Zf i) e v
        * (qw k (S.φ m₁) * hP (S.φ m₁) (S.Zf e i) + hP (S.φ m₁) (S.Zf e i) ^ 2) := by
  have hne : ∀ g, T.θ (U g (S.φ m₁) - e) ≠ 0 := fun g => S.mθ_pole_ne he m₁ g
  have hD := fun g => hasFDerivAt_ld_sub (hne g) (dU g (S.φ m₁))
  choose D hD1 hD2 using hD
  have hR : HasFDerivAt (S.Rf k m₁) (∑ g, (starRingEnd ℂ) (chi k g) • D g) e :=
    HasFDerivAt.fun_sum fun g _ => (hD1 g).const_mul _
  refine ⟨hR.differentiableAt, ?_⟩
  simp only [dd]
  rw [hR.fderiv, sum_apply]
  simp only [smul_apply, smul_eq_mul, hD2]
  have h := S.sum_ldD k he (S.hφS m₁) (fun g => S.mθ_pole_ne he m₁ g) v
  have h3 : ∑ g, (starRingEnd ℂ) (chi k g) * -T.ldD (U g (S.φ m₁) - e) v (dU g (S.φ m₁))
      = -∑ g, (starRingEnd ℂ) (chi k g) * T.ldD (U g (S.φ m₁) - e) (dU g (S.φ m₁)) v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ => by rw [T.ldD_symm]; ring
  rw [h3, h]
  ring

end Setup

end Azurite.Fermat
