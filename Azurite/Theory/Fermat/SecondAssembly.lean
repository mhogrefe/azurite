/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.SecondKind

@[expose] public section

/-!
# Schneider's theorem for the Fermat curve: the periods of the second kind

`docs/schneider_beta_plan.md`, F8.5–F8.6.  **`transcendental_pi_div_Bc`**: the numbers
`π/B(r/N, s/N)` (`r, s ≥ 1`, `r + s < N`) are transcendental.  By the reflection formula these
are the algebraic multiples of `B(1 − r/N, 1 − s/N)`, the periods of the second kind.

The proof is that of `transcendental_Bc`, with the coordinate function replaced by the
quasi-periodic theta quotient `E(z) = (Rf(e₀ + z) − Rf(e₀))/K₁` (`Setup.dd_Rf`), whose
quasi-periods `−π·h_k·N²·sF_k(φ₁)·conj(lam g k)/K₁` are algebraic multiples of `π/Bc k`.
The differential system is that of `System.lean` extended by `E` and one algebraic constant
(`gen2`, unknowns `Var N ⊕ Bool`).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory MvPolynomial Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-! ### Algebraic numbers -/

theorem conj_psi_eq_pow (t : ZMod N) : (starRingEnd ℂ) (psi t) = psi t ^ (N - 1) := by
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : psi t ^ (N - 1) * psi t = 1 := by rw [← pow_succ, hN, psi_pow]
  rw [psi_conj]
  exact (eq_inv_of_mul_eq_one_left h1).symm

theorem conj_chi_eq_pow (k : Idx N) (g : Grp N) :
    (starRingEnd ℂ) (chi k g) = chi k g ^ (N - 1) := conj_psi_eq_pow _

theorem isAlgebraic_conj_psi (t : ZMod N) : IsAlgebraic ℚ ((starRingEnd ℂ) (psi t)) := by
  rw [← psi_neg]
  exact isAlgebraic_psi _

theorem isAlgebraic_sin_pi {t : ℝ} (h : IsAlgebraic ℚ (cexp (π * I * t))) :
    IsAlgebraic ℚ ((Real.sin (π * t) : ℝ) : ℂ) := by
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  have hI : I ∈ algebraicClosure ℚ ℂ := by
    have := isAlgebraic_ratCast_add_mul_I 0 1
    simpa using hmem.mpr this
  rw [sin_eq, ← hmem]
  exact div_mem (sub_mem (hmem.mpr h) (inv_mem (hmem.mpr h)))
    (mul_mem (ofNat_mem _ 2) hI)

theorem isAlgebraic_cexp_ea (k : Idx N) : IsAlgebraic ℚ (cexp (π * I * ea k)) :=
  IsAlgebraic.of_pow (n := 2) two_pos (by rw [← psi_fst]; exact isAlgebraic_psi _)

theorem isAlgebraic_cexp_eb (k : Idx N) : IsAlgebraic ℚ (cexp (π * I * eb k)) :=
  IsAlgebraic.of_pow (n := 2) two_pos (by rw [← psi_snd]; exact isAlgebraic_psi _)

theorem isAlgebraic_cexp_ea_add_eb (k : Idx N) :
    IsAlgebraic ℚ (cexp (π * I * ((ea k + eb k : ℝ) : ℂ))) := by
  have h : cexp (π * I * ((ea k + eb k : ℝ) : ℂ)) = cexp (π * I * ea k) * cexp (π * I * eb k) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  exact (isAlgebraic_cexp_ea k).mul (isAlgebraic_cexp_eb k)

theorem isAlgebraic_qw (k : Idx N) {φ : ℂ} (hφ : IsAlgebraic ℚ (Complex.sin φ ^ 2)) :
    IsAlgebraic ℚ (qw k φ) := by
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  rw [← hmem]
  unfold qw
  rw [inv_pow, inv_pow, sg_pow, cg_pow, Complex.cos_sq']
  exact mul_mem (div_mem (one_mem _) (natCast_mem _ N))
    (sub_mem (mul_mem (natCast_mem _ _) (inv_mem (hmem.mpr hφ)))
      (mul_mem (natCast_mem _ _) (inv_mem (sub_mem (one_mem _) (hmem.mpr hφ)))))

/-! ### The extended system -/

/-- The right-hand sides of the extended system: `inr false` is the quasi-periodic function,
`inr true` the constant `qw k₀ (φ k₀)`. -/
noncomputable def gen2 (k₀ l : Idx N) : Var N ⊕ Bool → MvPolynomial (Var N ⊕ Bool) ℤ :=
  Sum.elim (fun v => rename Sum.inl (genv k₀ l v)) fun b =>
    if b then 0 else
      ∑ i, X (Sum.inl (.chiv k₀ i)) ^ (N - 1) * X (Sum.inl (.si i)) ^ k₀.1.1.val
        * X (Sum.inl (.ci i)) ^ k₀.1.2.val * X (Sum.inl (.Y i l))
        * (X (Sum.inr true) * X (Sum.inl (.t i k₀)) + X (Sum.inl (.t i k₀)) ^ 2)

namespace Setup

variable {T : FermatTheta N} (S : Setup T)

/-- The normalization of the quasi-periodic function. -/
noncomputable def K₁ (k₀ : Idx N) : ℂ := wS k₀ (S.φ k₀) * dx (S.φ k₀)

theorem K₁_ne_zero (k₀ : Idx N) : S.K₁ k₀ ≠ 0 :=
  mul_ne_zero (wS_ne_zero k₀ (S.hφS k₀)) (dx_ne_zero (S.hφS k₀))

/-- The functions of the extended system. -/
noncomputable def f2 (k₀ : Idx N) : Var N ⊕ Bool → (Idx N → ℂ) → ℂ :=
  Sum.elim (fun v z => Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + z)) fun b z =>
    if b then qw k₀ (S.φ k₀)
    else (S.K₁ k₀)⁻¹ * (S.Rf k₀ k₀ (S.e₀ + z) - S.Rf k₀ k₀ S.e₀)

/-- **The extended differential system.** -/
theorem hode2 (k₀ l : Idx N) {z : Idx N → ℂ} (hz : S.e₀ + z ∈ S.O) (s : Var N ⊕ Bool) :
    dd (Pi.single l 1) (S.f2 k₀ s) z
      = eval₂ (Int.castRingHom ℂ) (fun s => S.f2 k₀ s z) (gen2 k₀ l s) := by
  rcases s with v | b
  · have h1 : dd (Pi.single l 1) (fun z => Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + z)) z
        = dd (Pi.single l 1) (Fv S.γ S.Zf S.φ k₀ S.e₀ v) (S.e₀ + z) := by
      simp only [dd]
      rw [fderiv_comp_add_left]
    show dd (Pi.single l 1) (fun z => Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + z)) z
      = eval₂ (Int.castRingHom ℂ) (fun s => S.f2 k₀ s z) (rename Sum.inl (genv k₀ l v))
    rw [h1, S.L.hode S.hφS S.hφO k₀ S.e₀ hz l v, eval₂_rename]
    rfl
  · cases b with
    | true =>
      show fderiv ℂ (fun _ : Idx N → ℂ => qw k₀ (S.φ k₀)) z (Pi.single l 1) = _
      simp [gen2]
    | false =>
      obtain ⟨hdiff, hdd⟩ := S.dd_Rf k₀ k₀ hz (Pi.single l 1)
      have hT : HasFDerivAt (fun z : Idx N → ℂ => S.e₀ + z)
          (ContinuousLinearMap.id ℂ (Idx N → ℂ)) z := (hasFDerivAt_id z).const_add _
      have hc := HasFDerivAt.comp z hdiff.hasFDerivAt hT
      have hfin := (hc.sub_const (S.Rf k₀ k₀ S.e₀)).const_mul (S.K₁ k₀)⁻¹
      have hfin' : HasFDerivAt
          (fun z => (S.K₁ k₀)⁻¹ * (S.Rf k₀ k₀ (S.e₀ + z) - S.Rf k₀ k₀ S.e₀))
          ((S.K₁ k₀)⁻¹ • (fderiv ℂ (S.Rf k₀ k₀) (S.e₀ + z)).comp
            (ContinuousLinearMap.id ℂ (Idx N → ℂ))) z := hfin
      show fderiv ℂ (fun z => (S.K₁ k₀)⁻¹ * (S.Rf k₀ k₀ (S.e₀ + z) - S.Rf k₀ k₀ S.e₀)) z
        (Pi.single l 1) = _
      rw [hfin'.fderiv]
      simp only [dd] at hdd
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, hdd]
      have hK := S.K₁_ne_zero k₀
      rw [show wS k₀ (S.φ k₀) * dx (S.φ k₀) = S.K₁ k₀ from rfl, ← mul_assoc,
        inv_mul_cancel₀ hK, one_mul]
      simp only [gen2, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, eval₂_sum, eval₂_mul,
        eval₂_pow, eval₂_X, eval₂_add, f2, Sum.elim_inl, Fv]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conj_chi_eq_pow, wS, mul_inv, inv_pow, inv_pow]
      ring

theorem contDiffAt_ld_sub {a e : Idx N → ℂ} (hz : T.θ (a - e) ≠ 0) (w : Idx N → ℂ) :
    ContDiffAt ℂ ω (fun e => T.ld (a - e) w) e := by
  have h1 : ContDiffAt ℂ ω (fun z => T.ld z w) (a - e) := by
    have hfun : (fun z => T.ld z w) = fun z => (T.θ z)⁻¹ * dd w T.θ z := by
      funext z
      simp [FermatTheta.ld, dd]
    rw [hfun]
    exact ((T.hθ _).inv hz).mul (contDiffAt_dd (T.hθ _) w)
  exact h1.comp e (contDiffAt_const.sub contDiffAt_id)

theorem contDiffAt_Rf (k m₁ : Idx N) {e : Idx N → ℂ} (he : e ∈ S.O) :
    ContDiffAt ℂ ω (S.Rf k m₁) e :=
  ContDiffAt.sum fun g _ => contDiffAt_const.mul
    (contDiffAt_ld_sub (S.mθ_pole_ne he m₁ g) _)

theorem contDiffAt_f2 (k₀ : Idx N) (s : Var N ⊕ Bool) : ContDiffAt ℂ ω (S.f2 k₀ s) 0 := by
  have htr : ContDiffAt ℂ ω (fun z : Idx N → ℂ => S.e₀ + z) 0 :=
    contDiffAt_const.add contDiffAt_id
  rcases s with v | b
  · have h : ContDiffAt ℂ ω (Fv S.γ S.Zf S.φ k₀ S.e₀ v) (S.e₀ + 0) := by
      rw [add_zero]
      exact S.L.contDiffAt_Fv S.hφS S.hφO k₀ S.e₀ S.he₀ v
    exact h.comp 0 htr
  · cases b with
    | true => exact contDiffAt_const
    | false =>
      have h : ContDiffAt ℂ ω (S.Rf k₀ k₀) (S.e₀ + 0) := by
        rw [add_zero]
        exact S.contDiffAt_Rf k₀ k₀ S.he₀
      exact contDiffAt_const.mul ((h.comp 0 htr).sub contDiffAt_const)

theorem isAlgebraic_f2 (k₀ : Idx N) (s : Var N ⊕ Bool) : IsAlgebraic ℚ (S.f2 k₀ s 0) := by
  rcases s with v | b
  · show IsAlgebraic ℚ (Fv S.γ S.Zf S.φ k₀ S.e₀ v (S.e₀ + 0))
    rw [add_zero]
    exact S.L.isAlgebraic_Fv k₀ S.he₀ S.halg S.hφalg v
  · cases b with
    | true => exact isAlgebraic_qw k₀ (S.hφalg k₀)
    | false =>
      show IsAlgebraic ℚ ((S.K₁ k₀)⁻¹ * (S.Rf k₀ k₀ (S.e₀ + 0) - S.Rf k₀ k₀ S.e₀))
      rw [add_zero, sub_self, mul_zero]
      exact isAlgebraic_zero

/-! ### The quasi-periodic function as a theta quotient -/

/-- The vectors of the numerator of the quasi-periodic function. -/
noncomputable def vE (k₀ : Idx N) : Idx N × Grp N → Idx N → ℂ := by
  classical
  exact fun j => if j.1 = k₀ then (starRingEnd ℂ) (chi k₀ j.2) • dU j.2 (S.φ k₀) else 0

/-- The numerator of the quasi-periodic function. -/
noncomputable def ΨE (k₀ : Idx N) : (Idx N → ℂ) → ℂ := by
  classical
  exact fun z => -(S.K₁ k₀)⁻¹ * T.Num S.a (S.vE k₀) (S.Rf k₀ k₀ S.e₀) z

theorem vE_apply (k₀ m' : Idx N) (g' : Grp N) : S.vE k₀ (m', g')
    = if m' = k₀ then (starRingEnd ℂ) (chi k₀ g') • dU g' (S.φ k₀) else 0 := by
  classical
  simp only [vE]

theorem sum_vE (k₀ : Idx N) :
    ∑ j, S.vE k₀ j = Pi.single k₀ ((N : ℂ) ^ 2 * sF (eα k₀) (eβ k₀) (S.φ k₀)) := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [S.vE_apply]
  rw [Finset.sum_eq_single k₀ (fun m' _ hm => by simp [hm]) (by simp)]
  simp only [↓reduceIte]
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dU, Pi.single_apply]
  have h : ∀ g' : Grp N, (starRingEnd ℂ) (chi k₀ g') * (chi l g' * sF (eα l) (eβ l) (S.φ k₀))
      = sF (eα l) (eβ l) (S.φ k₀) * ((starRingEnd ℂ) (chi k₀ g') * chi l g') := fun g' => by ring
  simp_rw [h]
  rw [← Finset.mul_sum, sum_conj_chi_mul_chi]
  by_cases hl : l = k₀
  · subst hl
    simp only [↓reduceIte]
    ring
  · simp [hl, Ne.symm hl]

theorem contDiffAt_ΨE (k₀ : Idx N) (z : Idx N → ℂ) : ContDiffAt ℂ ω (S.ΨE k₀) z := by
  classical
  exact contDiffAt_const.mul (T.contDiffAt_Num S.a (S.vE k₀) _ z)

theorem ΨE_div (k₀ : Idx N) {z : Idx N → ℂ} (hz : T.Den S.a z ≠ 0) :
    S.ΨE k₀ z / T.Den S.a z
      = (S.K₁ k₀)⁻¹ * (S.Rf k₀ k₀ (S.e₀ + z) - S.Rf k₀ k₀ S.e₀) := by
  classical
  have h1 : ∑ j, T.ld (S.a j - z) (S.vE k₀ j) = S.Rf k₀ k₀ (S.e₀ + z) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k₀
      (fun m' _ hm => by
        refine Finset.sum_eq_zero fun g' _ => ?_
        rw [S.vE_apply]
        simp only [hm, ↓reduceIte, map_zero])
      (by simp)]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [S.vE_apply]
    simp only [↓reduceIte]
    rw [S.a_sub, map_smul, smul_eq_mul]
  rw [ΨE, mul_div_assoc, T.Num_div_Den S.a (S.vE k₀) _ hz, h1]
  ring

/-- The quasi-periods of the quasi-periodic function. -/
noncomputable def ηE (k₀ : Idx N) (x : Idx N → ℂ) : ℂ :=
  -(S.K₁ k₀)⁻¹ * (2 * π * I * T.ell x (∑ j, S.vE k₀ j))

theorem ΨE_shift (k₀ : Idx N) {x : Idx N → ℂ} (hx : x ∈ (PD N).Λ) {z : Idx N → ℂ}
    (hz : T.Den S.a z ≠ 0) :
    S.ΨE k₀ (z + x) / T.Den S.a (z + x) = S.ΨE k₀ z / T.Den S.a z + S.ηE k₀ x := by
  classical
  simp only [ΨE]
  rw [mul_div_assoc, T.quot_add S.a (S.vE k₀) _ hx hz, ηE]
  ring

theorem sF_pole_eq (k₀ : Idx N) : sF (eα k₀) (eβ k₀) (S.φ k₀)
    = S.K₁ k₀ * ((sg N (S.φ k₀))⁻¹ ^ N * (cg N (S.φ k₀))⁻¹ ^ N) := by
  have h := dU_eq k₀ (0 : Grp N) (S.hφS k₀)
  simp only [dU, mkv, chi_zero, one_mul] at h
  rw [h, K₁, wS]
  ring

theorem ηE_lam (k₀ : Idx N) (g : Grp N) : S.ηE k₀ ((PD N).lam g)
    = -(((sg N (S.φ k₀))⁻¹ ^ N * (cg N (S.φ k₀))⁻¹ ^ N)
        * (π * ((PD N).hw k₀ : ℂ) * (N : ℂ) ^ 2 * (starRingEnd ℂ) ((PD N).lam g k₀))) := by
  have hK := S.K₁_ne_zero k₀
  rw [ηE, S.sum_vE, T.ell_lam_single, S.sF_pole_eq]
  field_simp

theorem ηE_lam_ne_zero (k₀ : Idx N) (g : Grp N) : S.ηE k₀ ((PD N).lam g) ≠ 0 := by
  rw [S.ηE_lam]
  have h1 : ((PD N).hw k₀ : ℂ) ≠ 0 := by exact_mod_cast ((PD N).hw_pos k₀).ne'
  have h2 : (N : ℂ) ≠ 0 := natCast_ne_zero'
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (starRingEnd ℂ) ((PD N).lam g k₀) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (lam_apply_ne_zero g k₀)
  have h5 := sg_ne_zero (N := N) (S.hφS k₀)
  have h6 := cg_ne_zero (N := N) (S.hφS k₀)
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h5))
    (pow_ne_zero _ (inv_ne_zero h6)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h1) (pow_ne_zero _ h2)) h4))

/-- **The quasi-periods are algebraic multiples of `π/Bc k₀`.** -/
theorem isAlgebraic_ηE {k₀ : Idx N} (hk : IsAlgebraic ℚ ((π : ℂ) / ((Bc k₀ : ℝ) : ℂ)))
    (g : Grp N) : IsAlgebraic ℚ (S.ηE k₀ ((PD N).lam g)) := by
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  have hB : ((Bc k₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (consts_spec k₀).1.ne'
  have hN : (N : ℂ) ≠ 0 := natCast_ne_zero'
  have hs1 : ((Real.sin (π * ea k₀) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sin_ea_pos k₀).ne'
  have hs2 : ((Real.sin (π * eb k₀) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sin_eb_pos k₀).ne'
  have hform : S.ηE k₀ ((PD N).lam g)
      = -(((sg N (S.φ k₀))⁻¹ ^ N * (cg N (S.φ k₀))⁻¹ ^ N)
        * (((Real.sin (π * (ea k₀ + eb k₀)) : ℝ) : ℂ)
          / (((Real.sin (π * ea k₀) : ℝ) : ℂ) * ((Real.sin (π * eb k₀) : ℝ) : ℂ)))
        * ((starRingEnd ℂ) (chi k₀ g) * ((1 - (starRingEnd ℂ) (psi k₀.1.1))
          * (1 - (starRingEnd ℂ) (psi k₀.1.2)))))
        * ((π : ℂ) / ((Bc k₀ : ℝ) : ℂ)) := by
    rw [S.ηE_lam]
    have hw : ((PD N).hw k₀ : ℂ) = ((Real.sin (π * (ea k₀ + eb k₀)) : ℝ) : ℂ)
        / ((N : ℂ) ^ 2 * ((Real.sin (π * ea k₀) : ℝ) : ℂ) * ((Real.sin (π * eb k₀) : ℝ) : ℂ)
          * ((Bc k₀ : ℝ) : ℂ) ^ 2) := by
      simp only [PeriodData.hw, PD]
      push_cast
      rfl
    have hl : (starRingEnd ℂ) ((PD N).lam g k₀) = (starRingEnd ℂ) (chi k₀ g)
        * ((1 - (starRingEnd ℂ) (psi k₀.1.1)) * (1 - (starRingEnd ℂ) (psi k₀.1.2)))
        * ((Bc k₀ : ℝ) : ℂ) := by
      simp only [PeriodData.lam, PeriodData.beta, PD, map_mul, map_sub, map_one,
        Complex.conj_ofReal]
      ring
    rw [hw, hl]
    field_simp
  rw [hform, ← hmem]
  have hx : (sg N (S.φ k₀))⁻¹ ^ N * (cg N (S.φ k₀))⁻¹ ^ N ∈ algebraicClosure ℚ ℂ := by
    rw [inv_pow, inv_pow, sg_pow, cg_pow, Complex.cos_sq']
    exact mul_mem (inv_mem (hmem.mpr (S.hφalg k₀)))
      (inv_mem (sub_mem (one_mem _) (hmem.mpr (S.hφalg k₀))))
  have hsin : ((Real.sin (π * (ea k₀ + eb k₀)) : ℝ) : ℂ)
      / (((Real.sin (π * ea k₀) : ℝ) : ℂ) * ((Real.sin (π * eb k₀) : ℝ) : ℂ))
      ∈ algebraicClosure ℚ ℂ :=
    div_mem (hmem.mpr (isAlgebraic_sin_pi (isAlgebraic_cexp_ea_add_eb k₀)))
      (mul_mem (hmem.mpr (isAlgebraic_sin_pi (isAlgebraic_cexp_ea k₀)))
        (hmem.mpr (isAlgebraic_sin_pi (isAlgebraic_cexp_eb k₀))))
  have hchi : (starRingEnd ℂ) (chi k₀ g) ∈ algebraicClosure ℚ ℂ :=
    hmem.mpr (isAlgebraic_conj_psi _)
  have hpsi : (1 - (starRingEnd ℂ) (psi k₀.1.1)) * (1 - (starRingEnd ℂ) (psi k₀.1.2))
      ∈ algebraicClosure ℚ ℂ :=
    mul_mem (sub_mem (one_mem _) (hmem.mpr (isAlgebraic_conj_psi _)))
      (sub_mem (one_mem _) (hmem.mpr (isAlgebraic_conj_psi _)))
  exact mul_mem (neg_mem (mul_mem (mul_mem hx hsin) (mul_mem hchi hpsi))) (hmem.mpr hk)

end Setup

namespace FermatTheta

/-- **The periods of the second kind of the Fermat curve are transcendental.** -/
theorem false_of_isAlgebraic_pi_div (T : FermatTheta N) {k₀ : Idx N}
    (hk : IsAlgebraic ℚ ((π : ℂ) / ((Bc k₀ : ℝ) : ℂ))) : False := by
  classical
  obtain ⟨S⟩ := exists_setup T
  obtain ⟨g, cf, hcf⟩ := exists_period_basis (N := N)
  obtain ⟨cgA, hcgA⟩ := S.exists_growthA
  obtain ⟨cgE, hcgE⟩ := T.exists_growth S.a (S.vE k₀) (S.Rf k₀ k₀ S.e₀)
  obtain ⟨cK, hcK⟩ : ∃ cK : ℕ, ‖(S.K₁ k₀)⁻¹‖ ≤ cK := ⟨⌈‖(S.K₁ k₀)⁻¹‖⌉₊, Nat.le_ceil _⟩
  obtain ⟨cg, hcgdef⟩ : ∃ cg : ℕ, cg = cgA + cgE + cK := ⟨_, rfl⟩
  have hmono : ∀ (n : ℕ) (z : Idx N → ℂ), n ≤ cg →
      Real.exp (n * (1 + ‖z‖ ^ 2)) ≤ Real.exp (cg * (1 + ‖z‖ ^ 2)) := fun n z hn =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  -- the functions
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Option (Idx N) → (Idx N → ℂ) → ℂ, Ψ = fun j =>
      j.elim (S.ΨE k₀) fun m => S.ΨA m := ⟨_, rfl⟩
  have hΨs : ∀ m, Ψ (some m) = S.ΨA m := fun m => by rw [hΨdef]; rfl
  have hΨn : Ψ none = S.ΨE k₀ := by rw [hΨdef]; rfl
  have hΘan : ∀ z, ContDiffAt ℂ ω (T.Den S.a) z := T.contDiffAt_Den S.a
  have hΨan : ∀ j z, ContDiffAt ℂ ω (Ψ j) z := by
    rintro (_ | m) z
    · rw [hΨn]
      exact S.contDiffAt_ΨE k₀ z
    · rw [hΨs]
      exact S.contDiffAt_ΨA m z
  have hgerm : ∀ j : Option (Idx N), (fun z => Ψ j z / T.Den S.a z)
      =ᶠ[𝓝 0] S.f2 k₀ (j.elim (Sum.inr false) fun m => Sum.inl (.A m)) := by
    rintro (_ | m)
    · filter_upwards [S.eventually_Den] with z hz
      rw [hΨn, S.ΨE_div k₀ hz]
      rfl
    · filter_upwards [S.eventually_Den, S.eventually_mem] with z hz hzO
      rw [hΨs]
      exact S.ΨA_germ m hzO hz
  have hperΛ : ∀ l, (PD N).lam (g l) ∈ (PD N).Λ := fun l => (PD N).lam_mem (g l)
  have hshiftD : ∀ l z, T.Den S.a z ≠ 0 → T.Den S.a (z + (PD N).lam (g l)) ≠ 0 := fun l z hz =>
    T.Den_add_ne_zero (hperΛ l) hz
  have hshift : ∀ (l : Idx N) (j : Option (Idx N)) (z : Idx N → ℂ), T.Den S.a z ≠ 0 →
      Ψ j (z + (PD N).lam (g l)) / T.Den S.a (z + (PD N).lam (g l))
        = Ψ j z / T.Den S.a z + j.elim (S.ηE k₀ ((PD N).lam (g l))) fun _ => 0 := by
    rintro l (_ | m) z hz
    · rw [hΨn]
      exact S.ΨE_shift k₀ (hperΛ l) hz
    · rw [hΨs]
      show _ = _ + (0 : ℂ)
      rw [S.ΨA_shift m (hperΛ l) hz, add_zero]
  let A : SatzAlg (Idx N) (Var N ⊕ Bool) :=
    { gen := gen2 k₀
      f := S.f2 k₀
      idx := fun j => j.elim (Sum.inr false) fun m => Sum.inl (.A m)
      Θ := T.Den S.a
      Ψ := Ψ
      per := fun l => (PD N).lam (g l)
      cf := cf
      η := fun l j => j.elim (S.ηE k₀ ((PD N).lam (g l))) fun _ => 0
      cg := cg
      ϱ := 2
      hf := S.contDiffAt_f2 k₀
      hode := fun l s => by
        filter_upwards [S.eventually_mem] with z hz
        exact S.hode2 k₀ l hz s
      ha := S.isAlgebraic_f2 k₀
      hη := by
        rintro l (_ | m)
        · exact S.isAlgebraic_ηE hk (g l)
        · exact isAlgebraic_zero
      hΘ := hΘan
      hΨ := hΨan
      hΘ0 := S.Den_grid_ne g
      hgerm := hgerm
      hper := fun l j gg => by
        filter_upwards [(hΘan _).continuousAt.eventually_ne (S.Den_grid_ne g gg)] with z hz
        exact hshift l j z hz
      hcf := hcf
      hgrowΘ := fun z => by
        refine ((hcgA z).1.trans (hmono _ z (by omega))).trans ?_
        norm_num
      hgrowΨ := by
        rintro (_ | m) z
        · rw [hΨn]
          show ‖-(S.K₁ k₀)⁻¹ * T.Num S.a (S.vE k₀) (S.Rf k₀ k₀ S.e₀) z‖ ≤ _
          have h1 : ‖-(S.K₁ k₀)⁻¹‖ ≤ Real.exp (cK * (1 + ‖z‖ ^ 2)) := by
            rw [norm_neg]
            have h2 : (cK : ℝ) ≤ cK * (1 + ‖z‖ ^ 2) :=
              le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith [sq_nonneg ‖z‖])
            have h3 := Real.add_one_le_exp (cK * (1 + ‖z‖ ^ 2))
            linarith
          have h4 : Real.exp (cK * (1 + ‖z‖ ^ 2)) * Real.exp (cgE * (1 + ‖z‖ ^ 2))
              = Real.exp (((cK + cgE : ℕ) : ℝ) * (1 + ‖z‖ ^ 2)) := by
            rw [← Real.exp_add]
            push_cast
            ring_nf
          rw [norm_mul]
          refine (mul_le_mul h1 (hcgE z).2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
          rw [h4]
          refine (hmono _ z (by omega)).trans ?_
          norm_num
        · rw [hΨs]
          refine (((hcgA z).2 m).trans (hmono _ z (by omega))).trans ?_
          norm_num
      hindep := indep_of_shift hΘan hΨan S.Den_zero_ne ((PD N).lam (g k₀))
        (S.ηE_lam_ne_zero k₀ (g k₀)) (hshiftD k₀)
        (fun z hz i => by
          have := hshift k₀ (some i) z hz
          simpa using this)
        (fun z hz => hshift k₀ none z hz)
        (fun Q hQ => by
          simp_rw [hΨs]
          exact S.indepA k₀ Q hQ) }
  have : Nonempty (Idx N) := ⟨k₀⟩
  exact A.contradiction

end FermatTheta

/-- **Schneider's theorem for the periods of the second kind of the Fermat curve**:
`π/B(r/N, s/N)` is transcendental. -/
theorem transcendental_pi_div_Bc (k : Idx N) :
    Transcendental ℚ ((π : ℂ) / ((Bc k : ℝ) : ℂ)) := fun h =>
  (exists_fermatTheta (N := N)).some.false_of_isAlgebraic_pi_div h

end Azurite.Fermat
