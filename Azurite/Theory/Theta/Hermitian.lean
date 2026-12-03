/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Theta.Polarized

@[expose] public section

/-!
# Theta functions in the Hermitian normalization

`docs/schneider_beta_plan.md`, F8.1.  The theta function of `Polarized.lean` has the exponents
`ℓ_λ(z) = Σ_j E(e_j, λ)·ζ_j(z)`.  The difference `ℓ_x(z) − H(z, x)/(2i)` is a symmetric
`ℂ`-bilinear form `B` (`H` is real on the `e_j`), so `θ(z)·exp(−πi·B(z, z))` is a theta function
with the exponents `H(z, λ)/(2i)`, conjugate-linear in the period:

* **`exists_thetaFn_herm`**: `θ(z + λ) = exp(2πi(H(z, λ)/(2i) + q_λ))·θ(z)`.
* `hermL h x`: the functional `z ↦ H(z, x)/(2i)`.
* `sum_herm_smul`: if `Σ_t E(v, c_t)·D_t = v` for all `v`, then `Σ_t (H(z, c_t)/(2i))·D_t = z`.
-/

namespace Azurite.Theta

open Complex Module
open scoped ContDiff

theorem ofReal_im_eq (w : ℂ) : ((w.im : ℝ) : ℂ) = (w - (starRingEnd ℂ) w) / (2 * I) := by
  rw [Complex.sub_conj]
  push_cast
  field_simp

/-- The functional `z ↦ H(z, x)/(2i)`. -/
noncomputable def hermL {ι : Type*} [Fintype ι] (h : ι → ℝ) (x : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  (1 / (2 * I)) • ∑ k, ((h k : ℂ) * (starRingEnd ℂ) (x k)) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k

theorem hermL_apply {ι : Type*} [Fintype ι] (h : ι → ℝ) (x z : ι → ℂ) :
    hermL h x z = herm h z x / (2 * I) := by
  simp only [hermL, herm, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- If `Σ_t E(v, c_t)·D_t = v` for all `v`, then `Σ_t (H(z, c_t)/(2i))·D_t = z`. -/
theorem sum_herm_smul {ι τ : Type*} [Fintype ι] [Fintype τ] (h : ι → ℝ) (c D : τ → ι → ℂ)
    (hkey : ∀ v, ∑ t, (altForm h v (c t) : ℝ) • D t = v) (z : ι → ℂ) :
    ∑ t, (herm h z (c t) / (2 * I)) • D t = z := by
  have h1 : ∀ v : ι → ℂ, ∑ t, (herm h v (c t) / (2 * I)) • D t
      - ∑ t, (herm h (c t) v / (2 * I)) • D t = v := by
    intro v
    conv_rhs => rw [← hkey v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sub_smul, ← Complex.coe_smul, altForm_apply, ofReal_im_eq, herm_conj, sub_div]
  have h2 := h1 z
  have h3 := h1 (I • z)
  simp only [herm_smul_left, herm_smul_right, Complex.conj_I] at h3
  have h4 : ∑ t, (herm h z (c t) / (2 * I)) • D t
      + ∑ t, (herm h (c t) z / (2 * I)) • D t = z := by
    have h5 : ∑ t, (I * herm h z (c t) / (2 * I)) • D t
        - ∑ t, (-I * herm h (c t) z / (2 * I)) • D t
        = I • (∑ t, (herm h z (c t) / (2 * I)) • D t
          + ∑ t, (herm h (c t) z / (2 * I)) • D t) := by
      rw [smul_add, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
      · rw [smul_smul]
        congr 1
        ring
      · rw [smul_smul, ← neg_smul]
        congr 1
        ring
    rw [h5] at h3
    exact smul_right_injective _ Complex.I_ne_zero h3
  have h6 : (2 : ℂ) • ∑ t, (herm h z (c t) / (2 * I)) • D t = (2 : ℂ) • z := by
    have h7 : (2 : ℂ) • ∑ t, (herm h z (c t) / (2 * I)) • D t
        = (∑ t, (herm h z (c t) / (2 * I)) • D t - ∑ t, (herm h (c t) z / (2 * I)) • D t)
          + (∑ t, (herm h z (c t) / (2 * I)) • D t
            + ∑ t, (herm h (c t) z / (2 * I)) • D t) := by
      rw [two_smul]
      abel
    rw [h7, h2, h4, two_smul]
  exact smul_right_injective _ (two_ne_zero' ℂ) h6

/-- **The theta function of a polarized lattice, Hermitian normalization.** -/
theorem exists_thetaFn_herm {ι : Type} [Fintype ι] (h : ι → ℝ) (hh : ∀ k, 0 < h k)
    (Λ : AddSubgroup (ι → ℂ))
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, altForm h x y = k)
    (htot : ∀ v, (∀ x ∈ Λ, altForm h v x = 0) → v = 0) :
    ∃ θ : (ι → ℂ) → ℂ,
      (∀ z, ContDiffAt ℂ ω θ z) ∧
      (∃ C : ℝ, ∀ z, ‖θ z‖ ≤ C * Real.exp (C * ‖z‖ ^ 2)) ∧
      (∃ z, θ z ≠ 0) ∧
      ∀ x ∈ Λ, ∃ q : ℂ, ∀ z,
        θ (z + x) = cexp (2 * Real.pi * I * (herm h z x / (2 * I) + q)) * θ z := by
  classical
  obtain ⟨g, ⟨σ⟩⟩ : ∃ g : ℕ, Nonempty (Fin g ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  let R : (ι → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ σ
  have hR : ∀ z, R z = z ∘ σ := fun z => rfl
  have hRherm : ∀ z w, herm (h ∘ σ) (R z) (R w) = herm h z w := fun z w => by
    rw [hR, hR, herm_comp_equiv]
  have hRalt : ∀ z w, altForm (h ∘ σ) (R z) (R w) = altForm h z w := fun z w => by
    rw [altForm_apply, altForm_apply, hRherm]
  have hRalt' : ∀ (z' : Fin g → ℂ) w, altForm (h ∘ σ) z' (R w) = altForm h (R.symm z') w :=
    fun z' w => by rw [← hRalt, R.apply_symm_apply]
  obtain ⟨T, ζ, e, hζ, hreal, haut⟩ := exists_theta_of_polarization (h ∘ σ) (fun k => hh _)
    (Λ.map R.toAddMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hint x hx y hy
      exact ⟨k, by rw [← hk]; exact hRalt x y⟩)
    (by
      intro v hv
      have : R.symm v = 0 := htot _ fun x hx => by
        rw [← hRalt']
        exact hv _ ⟨x, hx, rfl⟩
      simpa using this)
  let Rc : (ι → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap R.toLinearMap
  have hRc : ∀ z, Rc z = R z := fun z => rfl
  have hζinj : Function.Injective ζ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [← hζ z, hz]
    simp
  have hζsurj : Function.Surjective ζ :=
    (LinearMap.injective_iff_surjective (f := ζ.toLinearMap)).mp hζinj
  -- the symmetric bilinear form
  obtain ⟨Hm, hHmdef⟩ : ∃ Hm : Fin g → Fin g → ℂ, Hm = fun j k => herm (h ∘ σ) (e j) (e k) :=
    ⟨_, rfl⟩
  have hHsym : ∀ j k, Hm j k = Hm k j := fun j k => by
    rw [hHmdef]
    show herm (h ∘ σ) (e j) (e k) = herm (h ∘ σ) (e k) (e j)
    rw [← herm_conj (h ∘ σ) (e j) (e k)]
    exact (Complex.conj_eq_iff_im.mpr (hreal j k)).symm
  obtain ⟨B, hBdef⟩ : ∃ B : (Fin g → ℂ) → (Fin g → ℂ) → ℂ,
      B = fun u w => -(1 / (2 * I)) * ∑ j, ∑ k, u j * w k * Hm j k := ⟨_, rfl⟩
  have hBsymm : ∀ u w, B u w = B w u := fun u w => by
    rw [hBdef]
    simp only
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
      rw [hHsym j k]
      ring
  have hBadd : ∀ u u' w, B (u + u') w = B u w + B u' w := fun u u' w => by
    rw [hBdef]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  have hkey : ∀ z' x' : Fin g → ℂ, ∑ j, (altForm (h ∘ σ) (e j) x' : ℂ) * ζ z' j
      = herm (h ∘ σ) z' x' / (2 * I) + B (ζ z') (ζ x') := by
    intro z' x'
    have h1 : herm (h ∘ σ) z' x' = ∑ j, ζ z' j * herm (h ∘ σ) (e j) x' := by
      conv_lhs => rw [← hζ z']
      rw [herm_sum_left]
      exact Finset.sum_congr rfl fun j _ => herm_smul_left _ _ _ _
    have h2 : ∀ j, herm (h ∘ σ) x' (e j) = ∑ k, ζ x' k * Hm k j := fun j => by
      conv_lhs => rw [← hζ x']
      rw [herm_sum_left, hHmdef]
      exact Finset.sum_congr rfl fun k _ => herm_smul_left _ _ _ _
    have h3 : ∀ j, (altForm (h ∘ σ) (e j) x' : ℂ)
        = (herm (h ∘ σ) (e j) x' - herm (h ∘ σ) x' (e j)) / (2 * I) := fun j => by
      rw [altForm_apply, ofReal_im_eq, herm_conj]
    simp_rw [h3, h2]
    rw [h1, hBdef]
    simp only [Finset.sum_div, Finset.mul_sum, sub_div, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul]
    rw [sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hHsym k j]
      ring
  obtain ⟨L, hLdef⟩ : ∃ L : (ι → ℂ) →L[ℂ] (Fin g → ℂ), L = ζ.comp Rc := ⟨_, rfl⟩
  have hL : ∀ z, L z = ζ (Rc z) := fun z => by rw [hLdef]; rfl
  have hBan : ContDiff ℂ ω (fun z => B (L z) (L z)) := by
    have hc : ∀ j, ContDiff ℂ ω (fun z => L z j) := fun j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).comp L).contDiff
    rw [hBdef]
    exact contDiff_const.mul (ContDiff.sum fun j _ => ContDiff.sum fun k _ =>
      ((hc j).mul (hc k)).mul contDiff_const)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖L‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ norm_nonneg _
  have hLz : ∀ z, ‖L z‖ ≤ M * ‖z‖ := fun z => hM ▸ L.le_opNorm z
  obtain ⟨CB, hCBdef⟩ : ∃ CB : ℝ, CB = ∑ j : Fin g, ∑ k : Fin g, ‖Hm j k‖ := ⟨_, rfl⟩
  have hCB0 : 0 ≤ CB := hCBdef ▸ Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBnorm : ∀ z, ‖B (L z) (L z)‖ ≤ CB * M ^ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [hBdef]
    simp only
    have h1 : ‖-(1 / (2 * I))‖ ≤ 1 := by
      rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I]
      norm_num
    have h2 : ‖∑ j, ∑ k, L z j * L z k * Hm j k‖ ≤ CB * (M * ‖z‖) ^ 2 := by
      rw [hCBdef, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h3 := (norm_le_pi_norm (L z) j).trans (hLz z)
      have h4 := (norm_le_pi_norm (L z) k).trans (hLz z)
      rw [sq]
      exact mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
    rw [norm_mul]
    calc ‖-(1 / (2 * I))‖ * ‖∑ j, ∑ k, L z j * L z k * Hm j k‖
        ≤ 1 * (CB * (M * ‖z‖) ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = CB * M ^ 2 * ‖z‖ ^ 2 := by ring
  refine ⟨fun z => T.theta (L z) * cexp (-(Real.pi * I) * B (L z) (L z)),
    fun z => ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ((T.contDiffAt_theta _).comp z L.contDiff.contDiffAt).mul
      (contDiff_exp.comp (contDiff_const.mul hBan)).contDiffAt
  · have hS0 : 0 ≤ T.S := tsum_nonneg fun n => (Real.exp_pos _).le
    have hc := T.hc
    obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * Real.pi * g * M ^ 2 / T.c + Real.pi * (CB * M ^ 2) :=
      ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hKdef]
      positivity
    refine ⟨max T.S K, fun z => ?_⟩
    have h2 : 2 * Real.pi * g * ‖L z‖ ^ 2 / T.c ≤ 2 * Real.pi * g * M ^ 2 / T.c * ‖z‖ ^ 2 := by
      have h3 : ‖L z‖ ^ 2 ≤ (M * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hLz z) 2
      have h4 : 0 ≤ 2 * Real.pi * g / T.c := by positivity
      calc 2 * Real.pi * g * ‖L z‖ ^ 2 / T.c
          = 2 * Real.pi * g / T.c * ‖L z‖ ^ 2 := by ring
        _ ≤ 2 * Real.pi * g / T.c * (M * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left h3 h4
        _ = _ := by ring
    have h5 : ‖cexp (-(Real.pi * I) * B (L z) (L z))‖
        ≤ Real.exp (Real.pi * (CB * M ^ 2) * ‖z‖ ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hBnorm z]) Real.pi_pos.le
    rw [norm_mul]
    calc ‖T.theta (L z)‖ * ‖cexp (-(Real.pi * I) * B (L z) (L z))‖
        ≤ T.S * Real.exp (2 * Real.pi * g * ‖L z‖ ^ 2 / T.c)
          * Real.exp (Real.pi * (CB * M ^ 2) * ‖z‖ ^ 2) :=
          mul_le_mul (T.norm_theta_le _) h5 (norm_nonneg _)
            (mul_nonneg hS0 (Real.exp_pos _).le)
      _ = T.S * Real.exp (2 * Real.pi * g * ‖L z‖ ^ 2 / T.c
          + Real.pi * (CB * M ^ 2) * ‖z‖ ^ 2) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ max T.S K * Real.exp (max T.S K * ‖z‖ ^ 2) := by
          refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (hS0.trans (le_max_left _ _))
          have h6 : K * ‖z‖ ^ 2 ≤ max T.S K * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
          have h7 : K * ‖z‖ ^ 2 = 2 * Real.pi * g * M ^ 2 / T.c * ‖z‖ ^ 2
              + Real.pi * (CB * M ^ 2) * ‖z‖ ^ 2 := by
            rw [hKdef]
            ring
          linarith
  · obtain ⟨w, hw⟩ := T.exists_theta_ne_zero
    obtain ⟨w', rfl⟩ := hζsurj w
    refine ⟨R.symm w', mul_ne_zero ?_ (Complex.exp_ne_zero _)⟩
    rw [hL, hRc, R.apply_symm_apply]
    exact hw
  · obtain ⟨q, hq⟩ := haut (R x) ⟨x, hx, rfl⟩
    refine ⟨q - B (L x) (L x) / 2, fun z => ?_⟩
    have h1 : T.theta (ζ (Rc z + R x))
        = cexp (2 * Real.pi * I * (herm h z x / (2 * I) + B (L z) (L x) + q))
          * T.theta (L z) := by
      have h0 := hq (Rc z)
      rw [hkey (Rc z) (R x)] at h0
      have e1 : herm (h ∘ σ) (Rc z) (R x) = herm h z x := hRherm z x
      have e2 : ζ (Rc z) = L z := (hL z).symm
      have e3 : ζ (R x) = L x := (hL x).symm
      rw [e1, e2, e3] at h0
      exact h0
    have h2 : B (L (z + x)) (L (z + x))
        = B (L z) (L z) + 2 * B (L z) (L x) + B (L x) (L x) := by
      rw [map_add, hBadd, hBsymm (L z) (L z + L x), hBsymm (L x) (L z + L x), hBadd, hBadd,
        hBsymm (L x) (L z)]
      ring
    have h3 : T.theta (L (z + x)) = T.theta (ζ (Rc z + R x)) := by
      rw [hL, map_add]
      rfl
    show T.theta (L (z + x)) * cexp (-(Real.pi * I) * B (L (z + x)) (L (z + x)))
      = cexp (2 * Real.pi * I * (herm h z x / (2 * I) + (q - B (L x) (L x) / 2)))
        * (T.theta (L z) * cexp (-(Real.pi * I) * B (L z) (L z)))
    rw [h3, h1, h2]
    have hexp : cexp (2 * Real.pi * I * (herm h z x / (2 * I) + B (L z) (L x) + q))
        * cexp (-(Real.pi * I) * (B (L z) (L z) + 2 * B (L z) (L x) + B (L x) (L x)))
        = cexp (2 * Real.pi * I * (herm h z x / (2 * I) + (q - B (L x) (L x) / 2)))
          * cexp (-(Real.pi * I) * B (L z) (L z)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    linear_combination T.theta (L z) * hexp

end Azurite.Theta
