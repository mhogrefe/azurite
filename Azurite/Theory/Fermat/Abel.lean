/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.AbelAux

@[expose] public section

/-!
# Abel's theorem for the zeros of the theta function on the Fermat curve

`docs/schneider_beta_plan.md`, plan Y′ (Y′2).  Let `W` be a set of good parameters with a common
margin (`Margin T W ε₀ Y₀ c`, e.g. the ball of `Good.exists_ball`), and `Q` the rectangle with
corners `pQ = ε₀ − iY₀`, `qQ = π/2 − ε₀ + iY₀`: for `e ∈ W` all zeros of `θ(U g φ − e)` lie in
its interior.

* `rect_wsum_eq`: `Σ_g ∮_{∂Q} U_j·ld(U − e)(dU) = 2πi·Σ_g Σ_zeros n·U g z j`.
* **`hasDerivAt_wsum`**: along `e + t•v` the left side has derivative `2πi·v_j`
  (differentiate under the integral, symmetry of the second logarithmic derivative, integration
  by parts on the closed contour, the residue theorem, and the master formula for the form
  `(dU)_j • v`).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- The lower left corner of the rectangle containing the zeros. -/
noncomputable def pQ (ε₀ Y₀ : ℝ) : ℂ := vl ε₀ (-Y₀)

/-- The upper right corner of the rectangle containing the zeros. -/
noncomputable def qQ (ε₀ Y₀ : ℝ) : ℂ := vl (π / 2 - ε₀) Y₀

namespace FermatTheta

/-- A set of good parameters with a common margin. -/
structure Margin (T : FermatTheta N) (W : Set (Idx N → ℂ)) (ε₀ Y₀ c : ℝ) : Prop where
  hε : 0 < ε₀
  hε' : ε₀ < π / 4
  hY : 1 ≤ Y₀
  hc : 0 < c
  good : ∀ e ∈ W, T.Good e
  marg : ∀ e ∈ W, ∀ g : Grp N, ∀ φ ∈ cS,
    (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → c ≤ ‖T.θ (U g φ - e)‖

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

namespace Margin

variable (M : Margin T W ε₀ Y₀ c)

include M

theorem re_lt : (pQ ε₀ Y₀).re < (qQ ε₀ Y₀).re := by
  simp only [pQ, qQ, vl_re]
  linarith [M.hε']

theorem im_lt : (pQ ε₀ Y₀).im < (qQ ε₀ Y₀).im := by
  simp only [pQ, qQ, vl_im]
  linarith [M.hY]

theorem cRect_subset_oS : cRect (pQ ε₀ Y₀) (qQ ε₀ Y₀) ⊆ oS := by
  rintro z ⟨h1, -⟩
  simp only [pQ, qQ, vl_re] at h1
  exact ⟨by linarith [h1.1, M.hε], by linarith [h1.2, M.hε]⟩

theorem zone_of_bRect {z : ℂ} (hz : z ∈ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :
    z ∈ cS ∧ (z.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ z.re ∨ Y₀ ≤ |z.im|) := by
  refine ⟨oS_subset_cS (M.cRect_subset_oS hz.1), ?_⟩
  by_contra h
  push Not at h
  apply hz.2
  have h3 := abs_lt.mp h.2.2
  simp only [oRect, pQ, qQ, vl_re, vl_im]
  exact ⟨h.1, h.2.1, h3.1, h3.2⟩

theorem ne_bRect {e : Idx N → ℂ} (he : e ∈ W) (g : Grp N) {z : ℂ}
    (hz : z ∈ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) : T.θ (U g z - e) ≠ 0 := by
  intro h0
  have := M.marg e he g z (M.zone_of_bRect hz).1 (M.zone_of_bRect hz).2
  rw [h0, norm_zero] at this
  linarith [M.hc]

theorem zero_mem_oRect {e : Idx N → ℂ} (he : e ∈ W) (g : Grp N) {z : ℂ} (hz : z ∈ cS)
    (h0 : T.mθ e g z = 0) : z ∈ oRect (pQ ε₀ Y₀) (qQ ε₀ Y₀) := by
  have h1 : ¬(z.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ z.re ∨ Y₀ ≤ |z.im|) := fun hzone => by
    have := M.marg e he g z hz hzone
    rw [show T.θ (U g z - e) = T.mθ e g z from rfl, h0, norm_zero] at this
    linarith [M.hc]
  push Not at h1
  have h3 := abs_lt.mp h1.2.2
  simp only [oRect, pQ, qQ, vl_re, vl_im]
  exact ⟨h1.1, h1.2.1, h3.1, h3.2⟩

theorem bRect_subset_oS : bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀) ⊆ oS :=
  fun _ hz => M.cRect_subset_oS hz.1

/-- The weighted rectangle integrals count the zeros with the weights `U_j`. -/
theorem rect_wsum_eq {e : Idx N → ℂ} (he : e ∈ W) (j : Idx N) (Z : Grp N → Finset ℂ)
    (hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0) :
    ∑ g : Grp N, rectBoundary (fun z => U g z j * T.ld (U g z - e) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀)
      = 2 * π * I * ∑ g : Grp N, ∑ s ∈ Z g,
          ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * U g s j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 : rectBoundary (fun z => U g z j * T.ld (U g z - e) (dU g z)) (pQ ε₀ Y₀) (qQ ε₀ Y₀)
      = rectBoundary (fun z => U g z j * (deriv (T.mθ e g) z / T.mθ e g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀) := by
    refine rectBoundary_congr M.re_lt.le M.im_lt.le fun z hz => ?_
    have := T.Aint_dU e g (mem_Sdom_of_mem_oS (M.bRect_subset_oS hz))
    simp only [Aint, one_mul] at this
    simp only [this]
  rw [h1]
  have hw : DifferentiableOn ℂ (fun z => U g z j) oS := fun z hz =>
    ((hasDerivAt_pi.mp (hasDerivAt_U g (mem_Sdom_of_mem_oS hz))) j).differentiableAt
      |>.differentiableWithinAt
  have key := rectBoundary_mul_logDeriv M.re_lt M.im_lt isOpen_oS M.cRect_subset_oS
    (T.differentiableOn_mθ e g) hw (Z := Z g)
    (fun z => by
      rw [hZ g z]
      exact ⟨fun h => ⟨M.zero_mem_oRect he g (oS_subset_cS h.1) h.2, h.2⟩,
        fun h => ⟨M.cRect_subset_oS (oRect_subset_cRect _ _ h.1), h.2⟩⟩)
    (fun z hz h0 => M.zero_mem_oRect he g (oS_subset_cS (M.cRect_subset_oS hz)) h0)
    (fun z hz => ((M.good e he).finite_zeros g).2 z ((hZ g z).mp hz).1)
  rw [key]

end Margin

end FermatTheta

theorem differentiableOn_dU (g : Grp N) : DifferentiableOn ℂ (dU g) oS := by
  have := (isForm_dU (N := N)).diff g
  simpa using this

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

namespace Margin

variable (M : Margin T W ε₀ Y₀ c)

include M

theorem continuousOn_U_bRect (g : Grp N) :
    ContinuousOn (U g) (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
  (continuousOn_U g).mono fun _ hz => oS_subset_cS (M.bRect_subset_oS hz)

theorem continuousOn_dU_bRect (g : Grp N) :
    ContinuousOn (dU g) (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
  (differentiableOn_dU g).continuousOn.mono M.bRect_subset_oS

/-- **The derivative of the weighted sums along a line of parameters.** -/
theorem hasDerivAt_wsum (hW : IsOpen W) (j : Idx N) (e v : Idx N → ℂ) {t₀ : ℝ}
    (ht₀ : e + t₀ • v ∈ W) :
    HasDerivAt (fun t : ℝ => ∑ g : Grp N,
      rectBoundary (fun z => U g z j * T.ld (U g z - (e + t • v)) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀)) (2 * π * I * v j) t₀ := by
  have hcontW : Continuous fun t : ℝ => e + t • v := by fun_prop
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hcontW) t₀ ht₀
  have hIcc : ∀ t ∈ Icc (t₀ - ρ / 2) (t₀ + ρ / 2), e + t • v ∈ W := fun t ht =>
    hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  have hτ : 0 < ρ / 2 := half_pos hρ
  -- differentiation under the integral, sheet by sheet
  have hg : ∀ g : Grp N, HasDerivAt (fun t : ℝ =>
      rectBoundary (fun z => U g z j * T.ld (U g z - (e + t • v)) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀))
      (rectBoundary (fun z => U g z j * T.ldD (U g z - (e + t₀ • v)) (-v) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀)) t₀ := by
    intro g
    have hUj : ContinuousOn (fun z => U g z j) (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
      (continuous_apply j).comp_continuousOn (M.continuousOn_U_bRect g)
    refine hasDerivAt_rectBoundary
      (F := fun t z => U g z j * T.ld (U g z - (e + t • v)) (dU g z))
      (F' := fun t z => U g z j * T.ldD (U g z - (e + t • v)) (-v) (dU g z))
      M.re_lt.le M.im_lt.le hτ (fun t ht => ?_) ?_ (fun t ht z hz => ?_)
    · exact hUj.mul (T.continuousOn_ld ((M.continuousOn_U_bRect g).sub continuousOn_const)
        (M.continuousOn_dU_bRect g)
        fun z hz => M.ne_bRect (hIcc t ⟨ht.1.le, ht.2.le⟩) g hz)
    · have hsnd : ContinuousOn (fun x : ℝ × ℂ => x.2)
          (Icc (t₀ - ρ / 2) (t₀ + ρ / 2) ×ˢ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
        continuous_snd.continuousOn
      have hU2 : ContinuousOn (fun x : ℝ × ℂ => U g x.2)
          (Icc (t₀ - ρ / 2) (t₀ + ρ / 2) ×ˢ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
        (M.continuousOn_U_bRect g).comp hsnd fun x hx => hx.2
      have hdU2 : ContinuousOn (fun x : ℝ × ℂ => dU g x.2)
          (Icc (t₀ - ρ / 2) (t₀ + ρ / 2) ×ˢ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
        (M.continuousOn_dU_bRect g).comp hsnd fun x hx => hx.2
      have hZ2 : ContinuousOn (fun x : ℝ × ℂ => U g x.2 - (e + x.1 • v))
          (Icc (t₀ - ρ / 2) (t₀ + ρ / 2) ×ˢ bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
        hU2.sub (continuous_const.add (continuous_fst.smul continuous_const)).continuousOn
      exact ((continuous_apply j).comp_continuousOn hU2).mul
        (T.continuousOn_ldD hZ2 continuousOn_const hdU2
          fun x hx => M.ne_bRect (hIcc x.1 hx.1) g hx.2)
    · have hc : HasDerivAt (fun t : ℝ => U g z - (e + t • v)) (-v) t := by
        have := (((hasDerivAt_id t).smul_const v).const_add e).const_sub (U g z)
        simpa using this
      exact (T.hasDerivAt_ld_comp_real hc
        (M.ne_bRect (hIcc t ⟨ht.1.le, ht.2.le⟩) g hz) (dU g z)).const_mul (U g z j)
  -- the value of the derivative
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : Idx N → ℂ, e₀ = e + t₀ • v := ⟨_, rfl⟩
  have he₀ : e₀ ∈ W := he₀def ▸ ht₀
  have hgood := M.good e₀ he₀
  obtain ⟨Z, hZdef⟩ : ∃ Z : Grp N → Finset ℂ,
      Z = fun g => (hgood.finite_zeros g).1.toFinset := ⟨_, rfl⟩
  have hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e₀ g z = 0 := fun g z => by
    rw [hZdef]
    exact Set.Finite.mem_toFinset _
  have hSo : ∀ g, ∀ s ∈ Z g, s ∈ oS := fun g s hs => ((hZ g s).mp hs).1
  have hrad : ∀ g, ∃ R : ℂ → ℝ, ∀ s ∈ Z g, 0 < R s ∧ ball s (R s) ⊆ oS ∧
      ∀ t ∈ Z g, t ≠ s → R s ≤ dist t s := fun g => exists_radii (Z g) (hSo g)
  choose R hR using hrad
  have hval : ∀ g : Grp N,
      rectBoundary (fun z => U g z j * T.ldD (U g z - e₀) (-v) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀)
      = 2 * π * I * ∑ s ∈ Z g,
          residue (T.Aint e₀ (fun g φ => dU g φ j • v) g) s (R g s) := by
    intro g
    have hVo : IsOpen (oS \ (↑(Z g) : Set ℂ)) := isOpen_oS.sdiff (Z g).finite_toSet.isClosed
    have hne : ∀ z ∈ oS \ (↑(Z g) : Set ℂ), T.θ (U g z - e₀) ≠ 0 := fun z hz h0 =>
      hz.2 ((hZ g z).mpr ⟨hz.1, h0⟩)
    have hbV : bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀) ⊆ oS \ (↑(Z g) : Set ℂ) := fun z hz =>
      ⟨M.bRect_subset_oS hz, fun hzZ => M.ne_bRect he₀ g hz ((hZ g z).mp hzZ).2⟩
    have hUd : ∀ z ∈ oS, HasDerivAt (fun z => U g z j) (dU g z j) z := fun z hz =>
      (hasDerivAt_pi.mp (hasDerivAt_U g (mem_Sdom_of_mem_oS hz))) j
    have hld : ∀ z ∈ oS \ (↑(Z g) : Set ℂ), HasDerivAt (fun z => T.ld (U g z - e₀) v)
        (T.ldD (U g z - e₀) (dU g z) v) z := fun z hz =>
      T.hasDerivAt_ld_comp ((hasDerivAt_U g (mem_Sdom_of_mem_oS hz.1)).sub_const e₀)
        (hne z hz) v
    have hHd : ∀ z ∈ oS \ (↑(Z g) : Set ℂ),
        HasDerivAt (fun z => U g z j * T.ld (U g z - e₀) v)
          (dU g z j * T.ld (U g z - e₀) v + U g z j * T.ldD (U g z - e₀) (dU g z) v) z :=
      fun z hz => (hUd z hz.1).mul (hld z hz)
    have hHdiff : DifferentiableOn ℂ (fun z => U g z j * T.ld (U g z - e₀) v)
        (oS \ (↑(Z g) : Set ℂ)) := fun z hz =>
      (hHd z hz).differentiableAt.differentiableWithinAt
    have hzero := rectBoundary_deriv_eq_zero M.re_lt.le M.im_lt.le hVo hbV hHdiff
    have hf1 : ContinuousOn (fun z => dU g z j * T.ld (U g z - e₀) v)
        (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) :=
      ((continuous_apply j).comp_continuousOn (M.continuousOn_dU_bRect g)).mul
        (T.continuousOn_ld ((M.continuousOn_U_bRect g).sub continuousOn_const)
          continuousOn_const fun z hz => M.ne_bRect he₀ g hz)
    have hf2 : ContinuousOn (deriv fun z => U g z j * T.ld (U g z - e₀) v)
        (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) := ((hHdiff.deriv hVo).continuousOn).mono hbV
    have hpt : EqOn (fun z => U g z j * T.ldD (U g z - e₀) (-v) (dU g z))
        (fun z => dU g z j * T.ld (U g z - e₀) v
          - deriv (fun z => U g z j * T.ld (U g z - e₀) v) z)
        (bRect (pQ ε₀ Y₀) (qQ ε₀ Y₀)) := by
      intro z hz
      show U g z j * T.ldD (U g z - e₀) (-v) (dU g z)
        = dU g z j * T.ld (U g z - e₀) v - deriv (fun z => U g z j * T.ld (U g z - e₀) v) z
      rw [(hHd z (hbV hz)).deriv, T.ldD_neg_left, T.ldD_symm]
      ring
    rw [rectBoundary_congr M.re_lt.le M.im_lt.le hpt,
      rectBoundary_sub M.re_lt.le M.im_lt.le hf1 hf2, hzero, sub_zero]
    have hfun : (fun z => dU g z j * T.ld (U g z - e₀) v)
        = T.Aint e₀ (fun g φ => dU g φ j • v) g := by
      funext z
      simp [Aint]
    rw [hfun]
    refine rectBoundary_eq_sum_residues M.re_lt M.im_lt isOpen_oS M.cRect_subset_oS
      (fun s hs => M.zero_mem_oRect he₀ g (oS_subset_cS (hSo g s hs)) ((hZ g s).mp hs).2)
      ?_ (R g) (hR g)
    rw [← hfun]
    intro z hz
    exact (((differentiableOn_pi.mp (differentiableOn_dU g) j).differentiableAt
      (isOpen_oS.mem_nhds hz.1)).mul (hld z hz).differentiableAt).differentiableWithinAt
  have hmaster := T.master hgood (isForm_dU_smul j v) Z hSo (fun g => Finset.empty_subset _)
    (fun g φ hφ h0 => (hZ g φ).mpr ⟨hφ, h0⟩) R hR
  have hk := congrFun (T.hkey v) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
  have hsum : ∑ g : Grp N,
      rectBoundary (fun z => U g z j * T.ldD (U g z - e₀) (-v) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀) = 2 * π * I * v j := by
    simp only [hval]
    rw [← Finset.mul_sum, hmaster]
    simp only [integral_dU_smul, map_smul, smul_eq_mul]
    have h3 : ∀ g : Grp N, -I * (PD N).Dv g j * T.ell ((PD N).cj g) v
        = -I * (T.ell ((PD N).cj g) v * (PD N).Dv g j) := fun g => by ring
    simp only [h3, ← Finset.mul_sum, hk]
    linear_combination (-(2 * π * I * v j)) * I_sq
  have hall := HasDerivAt.sum (u := Finset.univ) fun g _ => hg g
  rw [← he₀def] at hall
  simp only [hsum] at hall
  convert hall using 1
  funext t
  simp

/-- **Abel's theorem**: on a convex open set of good parameters with a common margin, the sum of
the integrals of the first kind over the zeros, minus the parameter, is constant. -/
theorem abel (hW : IsOpen W) (hWc : Convex ℝ W) {e e' : Idx N → ℂ} (he : e ∈ W) (he' : e' ∈ W)
    (Z Z' : Grp N → Finset ℂ) (hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0)
    (hZ' : ∀ g z, z ∈ Z' g ↔ z ∈ oS ∧ T.mθ e' g z = 0) (j : Idx N) :
    (∑ g : Grp N, ∑ s ∈ Z' g, ((analyticOrderAt (T.mθ e' g) s).toNat : ℂ) * U g s j)
      - ∑ g : Grp N, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * U g s j
      = e' j - e j := by
  obtain ⟨v, hv⟩ : ∃ v : Idx N → ℂ, v = e' - e := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℂ, Φ = fun t : ℝ => ∑ g : Grp N,
      rectBoundary (fun z => U g z j * T.ld (U g z - (e + t • v)) (dU g z))
        (pQ ε₀ Y₀) (qQ ε₀ Y₀) := ⟨_, rfl⟩
  have hcontW : Continuous fun t : ℝ => e + t • v := by fun_prop
  have hso : IsOpen {t : ℝ | e + t • v ∈ W} := hW.preimage hcontW
  have hsc : Convex ℝ {t : ℝ | e + t • v ∈ W} := by
    intro t₁ h₁ t₂ h₂ a b ha hb hab
    have := hWc h₁ h₂ ha hb hab
    have e1 : a • (e + t₁ • v) + b • (e + t₂ • v)
        = (a + b) • e + (a • t₁ + b • t₂) • v := by
      simp only [smul_add, add_smul, smul_smul, smul_eq_mul]
      abel
    rw [hab, one_smul] at e1
    rwa [e1] at this
  have hd : ∀ t ∈ {t : ℝ | e + t • v ∈ W},
      HasDerivAt (fun t : ℝ => Φ t - t * (2 * π * I * v j)) 0 t := by
    intro t ht
    have h1 := M.hasDerivAt_wsum hW j e v ht
    rw [← hΦ] at h1
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * (2 * π * I * v j)) (2 * π * I * v j) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (2 * π * I * v j)
    have h3 : HasDerivAt (fun t : ℝ => Φ t - (t : ℂ) * (2 * π * I * v j))
        (2 * π * I * v j - 2 * π * I * v j) t := h1.sub h2
    rwa [sub_self] at h3
  have h0 : (0 : ℝ) ∈ {t : ℝ | e + t • v ∈ W} := by simpa using he
  have h1 : (1 : ℝ) ∈ {t : ℝ | e + t • v ∈ W} := by
    show e + (1 : ℝ) • v ∈ W
    rw [one_smul, hv]
    simpa using he'
  have hconst := hso.is_const_of_deriv_eq_zero hsc.isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) h1 h0
  have hΦ1 : Φ 1 = 2 * π * I * ∑ g : Grp N, ∑ s ∈ Z' g,
      ((analyticOrderAt (T.mθ e' g) s).toNat : ℂ) * U g s j := by
    rw [hΦ, ← M.rect_wsum_eq he' j Z' hZ']
    simp [hv]
  have hΦ0 : Φ 0 = 2 * π * I * ∑ g : Grp N, ∑ s ∈ Z g,
      ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * U g s j := by
    rw [hΦ, ← M.rect_wsum_eq he j Z hZ]
    simp
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero] at hconst
  rw [hΦ1, hΦ0, hv] at hconst
  have h2π : (2 * π * I : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this, I_ne_zero]
  apply mul_left_cancel₀ h2π
  simp only [Pi.sub_apply] at hconst
  linear_combination hconst

end Margin

end FermatTheta

end Azurite.Fermat
