/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.SecondForm

@[expose] public section

/-!
# The residue formula for the conjugate character

`docs/schneider_beta_plan.md`, F8.1 and F8.3.

* `sum_conj_chi_ell_cj`: `Σ_g conj χ_k(g)·ell (cj g) v = 0`.
* `ell_lam_single`: `ell (lam g) (c·e_k) = h_k·c·conj(lam g k)/(2i)`.
* `deriv_mθ_ne_zero`: at a simple zero the derivative does not vanish.
* **`Good.conj_sum`**: the master formula for the forms of `exists_isForm_fS`, at a parameter
  with simple zeros:
  `Σ_g Σ_s conj χ_k(g)·fS(s)·hP(s)·∂_vθ/∂_φθ + Σ_g conj χ_k(g)·(fS/dx)(φ₁)·ld(U g φ₁ − e)(v) = 0`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF Azurite.SchneiderBeta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem sum_chi_mul_cj (k l : Idx N) : ∑ g : Grp N, chi k g * (PD N).cj g l = 0 := by
  simp only [PeriodData.cj]
  have h : ∀ g : Grp N, chi k g * ((PD N).B l * (1 - psi (-l.1.2)) * (chi l g - chi l (0, g.2)))
      = (PD N).B l * (1 - psi (-l.1.2)) * (chi k g * chi l g - chi l (0, g.2) * chi k g) :=
    fun g => by ring
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_chi_mul_chi, sum_chi_snd_mul_chi, sub_zero,
    mul_zero]

namespace FermatTheta

variable (T : FermatTheta N)

/-- The right-hand side of the master formula vanishes for the conjugate character. -/
theorem sum_conj_chi_ell_cj (k : Idx N) (v : Idx N → ℂ) :
    ∑ g : Grp N, (starRingEnd ℂ) (chi k g) * T.ell ((PD N).cj g) v = 0 := by
  simp only [T.hell, Theta.herm]
  have h : ∀ g : Grp N, (starRingEnd ℂ) (chi k g)
      * ((∑ l, ((PD N).hw l : ℂ) * v l * (starRingEnd ℂ) ((PD N).cj g l)) / (2 * I))
      = ∑ l, ((PD N).hw l : ℂ) * v l / (2 * I)
        * (starRingEnd ℂ) (chi k g * (PD N).cj g l) := fun g => by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum, ← map_sum, sum_chi_mul_cj, map_zero, mul_zero]

/-- The quasi-periods of the logarithmic derivatives in a coordinate direction. -/
theorem ell_lam_single (g : Grp N) (k : Idx N) (c : ℂ) :
    T.ell ((PD N).lam g) (Pi.single k c)
      = ((PD N).hw k : ℂ) * c * (starRingEnd ℂ) ((PD N).lam g k) / (2 * I) := by
  classical
  rw [T.hell, Theta.herm]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

variable {T}

theorem deriv_mθ_ne_zero (e : Idx N → ℂ) (g : Grp N) {s : ℂ} (hs : s ∈ oS)
    (h0 : T.mθ e g s = 0) (h1 : (analyticOrderAt (T.mθ e g) s).toNat = 1) :
    deriv (T.mθ e g) s ≠ 0 := by
  have han : AnalyticAt ℂ (T.mθ e g) s :=
    (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS s hs
  have h := han.analyticOrderAt_deriv_add_one
  have hfun : (fun z => T.mθ e g z - T.mθ e g s) = T.mθ e g := by
    funext z
    rw [h0, sub_zero]
  rw [hfun, (ENat.toNat_eq_iff one_ne_zero).mp h1] at h
  intro hd
  have h2 : analyticOrderAt (deriv (T.mθ e g)) s ≠ 0 := han.deriv.analyticOrderAt_ne_zero.mpr hd
  have h3 : (1 : ℕ∞) ≤ analyticOrderAt (deriv (T.mθ e g)) s := Order.one_le_iff_ne_zero.mpr h2
  have h4 : (1 : ℕ∞) + 1 ≤ analyticOrderAt (deriv (T.mθ e g)) s + 1 := by gcongr
  rw [h] at h4
  exact absurd h4 (by decide)

theorem differentiableAt_fderiv_comp (e v : Idx N → ℂ) (g : Grp N) {z : ℂ} (hz : z ∈ oS) :
    DifferentiableAt ℂ (fun z => fderiv ℂ T.θ (U g z - e) v) z := by
  have h : DifferentiableAt ℂ ((dd v T.θ) ∘ fun z => U g z - e) z :=
    (differentiableAt_of (contDiffAt_dd (T.hθ (U g z - e)) v)).comp z
      ((hasDerivAt_U g (mem_Sdom_of_mem_oS hz)).sub_const e).differentiableAt
  exact h

/-- **The master formula for the conjugate character.** -/
theorem Good.conj_sum {e : Idx N → ℂ} (he : T.Good e) (k : Idx N) {φ₁ : ℂ} (hφ₁ : φ₁ ∈ oS)
    (hne : ∀ g, T.mθ e g φ₁ ≠ 0) (v : Idx N → ℂ) (Z : Grp N → Finset ℂ)
    (hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0)
    (hsimple : ∀ g, ∀ s ∈ Z g, (analyticOrderAt (T.mθ e g) s).toNat = 1) :
    (∑ g, ∑ s ∈ Z g, (starRingEnd ℂ) (chi k g) * (fS k s * hP φ₁ s)
        * (fderiv ℂ T.θ (U g s - e) v / deriv (T.mθ e g) s))
      + ∑ g, (starRingEnd ℂ) (chi k g) * (fS k φ₁ / dx φ₁) * T.ld (U g φ₁ - e) v = 0 := by
  classical
  obtain ⟨C, ε₁, hform⟩ := exists_isForm_fS (N := N) k hφ₁ v
  obtain ⟨S, hSdef⟩ : ∃ S : Grp N → Finset ℂ, S = fun g => insert φ₁ (Z g) := ⟨_, rfl⟩
  have hSmem : ∀ g s, s ∈ S g ↔ s = φ₁ ∨ s ∈ Z g := fun g s => by
    rw [hSdef]
    exact Finset.mem_insert
  have hS : ∀ g, ∀ s ∈ S g, s ∈ oS := fun g s hs => by
    rcases (hSmem g s).mp hs with rfl | h
    · exact hφ₁
    · exact ((hZ g s).mp h).1
  have hrad : ∀ g, ∃ R : ℂ → ℝ, ∀ s ∈ S g, 0 < R s ∧ ball s (R s) ⊆ oS ∧
      ∀ t ∈ S g, t ≠ s → R s ≤ dist t s := fun g => exists_radii (S g) (hS g)
  choose R₀ hR₀ using hrad
  -- radii on which the derivative does not vanish
  have hρ : ∀ (g : Grp N) (s : ℂ), ∃ ρ : ℝ, 0 < ρ ∧
      (s ∈ Z g → ∀ z ∈ ball s ρ, deriv (T.mθ e g) z ≠ 0) := by
    intro g s
    by_cases hs : s ∈ Z g
    · obtain ⟨hso, hs0⟩ := (hZ g s).mp hs
      have hc : ContinuousAt (deriv (T.mθ e g)) s :=
        (((T.differentiableOn_mθ e g).deriv isOpen_oS).continuousOn).continuousAt
          (isOpen_oS.mem_nhds hso)
      obtain ⟨ρ, hρ0, hρb⟩ := Metric.eventually_nhds_iff.mp
        (hc.eventually_ne (deriv_mθ_ne_zero e g hso hs0 (hsimple g s hs)))
      exact ⟨ρ, hρ0, fun _ z hz => hρb (mem_ball.mp hz)⟩
    · exact ⟨1, one_pos, fun h => absurd h hs⟩
  choose ρ hρ0 hρ using hρ
  obtain ⟨R, hRdef⟩ : ∃ R : Grp N → ℂ → ℝ, R = fun g s => min (R₀ g s) (ρ g s) := ⟨_, rfl⟩
  have hRle : ∀ g s, R g s ≤ R₀ g s := fun g s => by
    rw [hRdef]
    exact min_le_left _ _
  have hRρ : ∀ g s, R g s ≤ ρ g s := fun g s => by
    rw [hRdef]
    exact min_le_right _ _
  have hR : ∀ g, ∀ s ∈ S g, 0 < R g s ∧ ball s (R g s) ⊆ oS ∧
      ∀ t ∈ S g, t ≠ s → R g s ≤ dist t s := fun g s hs => by
    obtain ⟨h1, h2, h3⟩ := hR₀ g s hs
    refine ⟨?_, (ball_subset_ball (hRle g s)).trans h2,
      fun t ht hts => (hRle g s).trans (h3 t ht hts)⟩
    rw [hRdef]
    exact lt_min h1 (hρ0 g s)
  have hmaster := T.master he hform S hS
    (fun g => by
      intro x hx
      exact (hSmem g x).mpr (Or.inl (Finset.mem_singleton.mp hx)))
    (fun g φ hφ h0 => (hSmem g φ).mpr (Or.inr ((hZ g φ).mpr ⟨hφ, h0⟩))) R hR
  -- the right-hand side vanishes
  have hrhs : ∑ g : Grp N, T.ell ((PD N).cj g) (∫ y in Ioi (0 : ℝ),
      ((starRingEnd ℂ) (chi k g) * (fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y))) • v) = 0 := by
    have h1 : ∀ g : Grp N, (∫ y in Ioi (0 : ℝ),
        ((starRingEnd ℂ) (chi k g) * (fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y))) • v)
        = ((starRingEnd ℂ) (chi k g)
          * ∫ y in Ioi (0 : ℝ), fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y)) • v := fun g => by
      rw [integral_smul_const, MeasureTheory.integral_const_mul]
    simp_rw [h1, map_smul, smul_eq_mul]
    have h2 : ∀ g : Grp N, (starRingEnd ℂ) (chi k g)
        * (∫ y in Ioi (0 : ℝ), fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y))
        * T.ell ((PD N).cj g) v
        = (∫ y in Ioi (0 : ℝ), fS k (vl (π / 2) y) * hP φ₁ (vl (π / 2) y))
          * ((starRingEnd ℂ) (chi k g) * T.ell ((PD N).cj g) v) := fun g => by ring
    simp_rw [h2]
    rw [← Finset.mul_sum, T.sum_conj_chi_ell_cj, mul_zero]
  rw [hrhs, mul_zero] at hmaster
  rw [← hmaster]
  have hnot : ∀ g, φ₁ ∉ Z g := fun g h => hne g ((hZ g φ₁).mp h).2
  have hAint : ∀ (g : Grp N) (z : ℂ), T.Aint e
      (fun g φ => ((starRingEnd ℂ) (chi k g) * (fS k φ * hP φ₁ φ)) • v) g z
      = (starRingEnd ℂ) (chi k g) * (fS k z * hP φ₁ z) * T.ld (U g z - e) v := fun g z => by
    simp only [Aint, map_smul, smul_eq_mul]
  have hsplit : ∀ g, ∑ s ∈ S g, residue (T.Aint e
      (fun g φ => ((starRingEnd ℂ) (chi k g) * (fS k φ * hP φ₁ φ)) • v) g) s (R g s)
      = (starRingEnd ℂ) (chi k g) * (fS k φ₁ / dx φ₁) * T.ld (U g φ₁ - e) v
        + ∑ s ∈ Z g, (starRingEnd ℂ) (chi k g) * (fS k s * hP φ₁ s)
          * (fderiv ℂ T.θ (U g s - e) v / deriv (T.mθ e g) s) := by
    intro g
    rw [hSdef, Finset.sum_insert (hnot g)]
    congr 1
    · -- the pole
      obtain ⟨hR0, hRb, hRd⟩ := hR g φ₁ ((hSmem g φ₁).mpr (Or.inl rfl))
      have hsph : sphere φ₁ (R g φ₁ / 2) ⊆ oS := fun z hz =>
        hRb (by rw [mem_ball, mem_sphere.mp hz]; linarith)
      have hmne : ∀ z ∈ ball φ₁ (R g φ₁), T.mθ e g z ≠ 0 := by
        intro z hz h0
        have hzS : z ∈ S g := (hSmem g z).mpr (Or.inr ((hZ g z).mpr ⟨hRb hz, h0⟩))
        have hzne : z ≠ φ₁ := by
          rintro rfl
          exact hne g h0
        exact absurd (mem_ball.mp hz) (not_lt.mpr (hRd z hzS hzne))
      rw [residue_congr hR0.le (f' := fun z =>
        ((starRingEnd ℂ) (chi k g) * fS k z * T.ld (U g z - e) v / dx z)
          * (deriv (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) z
            / (Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2))) fun z hz => by
          have hzo := hsph hz
          have hdx := dx_ne_zero hzo
          simp only []
          rw [hAint, ((hasDerivAt_sin_sq z).sub_const _).deriv, hP]
          field_simp]
      have hfd : Differentiable ℂ fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2 :=
        fun z => ((hasDerivAt_sin_sq z).sub_const _).differentiableAt
      have hgan : AnalyticAt ℂ (dslope (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) φ₁)
          φ₁ :=
        ((differentiableOn_dslope (s := univ) univ_mem).mpr hfd.differentiableOn).analyticAt
          univ_mem
      have h := residue_mul_logDeriv_of_differentiableOn (n := 1) hR0
        (f := fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2)
        (φ := fun z => (starRingEnd ℂ) (chi k g) * fS k z * T.ld (U g z - e) v / dx z)
        hfd.differentiableOn
        (fun z hz => sin_sq_sub_ne_zero
          (oS_subset_cS (hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2))) hφ₁ (by
            rintro rfl
            have := hz.1
            simp at this))
        (fun z hz => by
          have hzo := hRb hz
          have hd1 : DifferentiableAt ℂ (fun z => T.ld (U g z - e) v) z :=
            (T.hasDerivAt_ld_comp ((hasDerivAt_U g (mem_Sdom_of_mem_oS hzo)).sub_const e)
              (hmne z hz) v).differentiableAt
          have hd2 : DifferentiableAt ℂ (fS k) z :=
            differentiableAt_fS k (mem_Sdom_of_mem_oS hzo)
          have hd3 : DifferentiableAt ℂ dx z := by
            unfold dx
            fun_prop
          exact ((((differentiableAt_const _).mul hd2).mul hd1).div hd3
            (dx_ne_zero hzo)).differentiableWithinAt)
        hgan
        (by
          rw [dslope_same, ((hasDerivAt_sin_sq φ₁).sub_const _).deriv]
          exact dx_ne_zero hφ₁)
        (Eventually.of_forall fun z => by
          have := sub_smul_dslope (fun z => Complex.sin z ^ 2 - Complex.sin φ₁ ^ 2) φ₁ z
          simp only [smul_eq_mul, sub_self, sub_zero] at this
          rw [zpow_one, this])
      rw [h]
      simp only [Int.cast_one, one_mul]
      ring
    · -- the zeros
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsS : s ∈ S g := (hSmem g s).mpr (Or.inr hs)
      obtain ⟨hR0, hRb, hRd⟩ := hR g s hsS
      have hso := hS g s hsS
      have hsne : s ≠ φ₁ := by
        rintro rfl
        exact hnot g hs
      have hder : ∀ z ∈ ball s (R g s), deriv (T.mθ e g) z ≠ 0 := fun z hz =>
        hρ g s hs z (ball_subset_ball (hRρ g s) hz)
      have hsph : sphere s (R g s / 2) ⊆ ball s (R g s) := fun z hz => by
        rw [mem_ball, mem_sphere.mp hz]
        linarith
      rw [residue_congr hR0.le (f' := fun z =>
        ((starRingEnd ℂ) (chi k g) * (fS k z * hP φ₁ z) * fderiv ℂ T.θ (U g z - e) v
            / deriv (T.mθ e g) z) * (deriv (T.mθ e g) z / T.mθ e g z)) fun z hz => by
          have hd := hder z (hsph hz)
          simp only []
          rw [hAint, ld, mθ]
          simp only [smul_apply, smul_eq_mul]
          field_simp]
      have han : AnalyticAt ℂ (T.mθ e g) s :=
        (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS s hso
      obtain ⟨h, hh, hh0, hfac⟩ := exists_factor_of_analyticOrderAt han
        ((he.finite_zeros g).2 s hso)
      have hann : annulus s 0 (R g s) ⊆ oS := fun z hz =>
        hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2)
      have := residue_mul_logDeriv_of_differentiableOn hR0
        ((T.differentiableOn_mθ e g).mono hann)
        (fun z hz h0 => by
          have hzS : z ∈ S g := (hSmem g z).mpr (Or.inr ((hZ g z).mpr ⟨hann hz, h0⟩))
          have hne' : z ≠ s := by
            rintro rfl
            have := hz.1
            simp at this
          have := hRd z hzS hne'
          rw [dist_eq_norm] at this
          linarith [hz.2])
        (φ := fun z => (starRingEnd ℂ) (chi k g) * (fS k z * hP φ₁ z)
          * fderiv ℂ T.θ (U g z - e) v / deriv (T.mθ e g) z)
        (fun z hz => by
          have hzo := hRb hz
          have hzne : z ≠ φ₁ := by
            intro hzφ
            rw [hzφ] at hz
            exact absurd (mem_ball.mp hz) (not_lt.mpr
              (hRd φ₁ ((hSmem g φ₁).mpr (Or.inl rfl)) (Ne.symm hsne)))
          have hd1 : DifferentiableAt ℂ (fun z => fS k z * hP φ₁ z) z :=
            (differentiableAt_fS k (mem_Sdom_of_mem_oS hzo)).mul
              (differentiableAt_hP hφ₁ (oS_subset_cS hzo) hzne)
          have hd2 := differentiableAt_fderiv_comp (T := T) e v g hzo
          have hd3 : DifferentiableAt ℂ (deriv (T.mθ e g)) z :=
            ((T.differentiableOn_mθ e g).deriv isOpen_oS).differentiableAt
              (isOpen_oS.mem_nhds hzo)
          exact ((((differentiableAt_const _).mul hd1).mul hd2).div hd3
            (hder z hz)).differentiableWithinAt)
        hh hh0 hfac
      rw [this, hsimple g s hs]
      simp only [Nat.cast_one, Int.cast_one, one_mul]
      ring
  simp only [hsplit, Finset.sum_add_distrib]
  ring

end FermatTheta

end Azurite.Fermat
