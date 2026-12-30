/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxBessel

@[expose] public section

/-!
# The error `E = Ŷ/Λ − W_n` and its differential equation

With `c = ν^{2/3}` (`c³ = ν²`), the truncated expansion
`W_n = Ai(cζ)∑_{s<n}A_s/ν^{2s} + Ai′(cζ)∑_{s<n−1}B_s/ν^{2s+4/3}` (`apprW`) and its `ζ`-derivative
`apprW1` satisfy 2.8.15's residual identity (`CaseIIDataC.formal`), so for any constant `Λ ≠ 0`
the error `E = Ŷ/Λ − W_n` (`errE`, `errE1 = DE`) satisfies
`E′ = (DE)ζ′`, `(DE)′ = ((ν²ζ + ψ)E − R_nAi(cζ))ζ′` (`hasDerivAt_errE`, `hasDerivAt_errE1`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `c = ν^{2/3}`. -/
noncomputable def cN (ν : ℝ) : ℂ := ((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ)

theorem cN_ne_zero {ν : ℝ} (hν : 0 < ν) : cN ν ≠ 0 :=
  ofReal_ne_zero.2 (Real.rpow_pos_of_pos hν _).ne'

theorem cN_cube {ν : ℝ} (hν : 0 < ν) : cN ν ^ 3 = (ν : ℂ) ^ 2 := by
  have : (ν ^ (2 / 3 : ℝ)) ^ 3 = ν ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  rw [cN, ← ofReal_pow, this]; push_cast; rfl

/-- `W_n`. -/
noncomputable def apprW (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  airyAi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
    airyAiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z

/-- `dW_n/dζ`. -/
noncomputable def apprW1 (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  airyAi (cN ν * zetaCut z) * (sumAc (fun s => dOp (ucAh s)) (cN ν) n z +
      cN ν ^ 2 * zetaCut z * sumBc ucBh (cN ν) n z) +
    airyAiD (cN ν * zetaCut z) * (cN ν * sumAc ucAh (cN ν) n z +
      sumBc (fun s => dOp (ucBh s)) (cN ν) n z)

/-- The residual coefficient `R_n = ν^{−2(n−1)}(A″_{n−1} − ψA_{n−1})`. -/
noncomputable def remR (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (dOp (dOp (ucAh (n - 1))) z - psiC z * ucAh (n - 1) z) / (cN ν ^ 3) ^ (n - 1)

theorem hasDerivAt_apprW {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (apprW ν n) (apprW1 ν n z * deriv zetaCut z) z ∧
      HasDerivAt (apprW1 ν n) (((cN ν ^ 3 * zetaCut z + psiC z) * apprW ν n z +
        remR ν n z * airyAi (cN ν * zetaCut z)) * deriv zetaCut z) z :=
  (caseIIDataC_bessel n).formal hn hasDerivAt_airyAi hasDerivAt_airyAiD (cN_ne_zero hν) hz

/-- `E = Ŷ/Λ − W_n`. -/
noncomputable def errE (ν : ℝ) (n : ℕ) (Λ : ℂ) (z : ℂ) : ℂ := besselYc ν z / Λ - apprW ν n z

/-- `DE`. -/
noncomputable def errE1 (ν : ℝ) (n : ℕ) (Λ : ℂ) (z : ℂ) : ℂ :=
  dOp (besselYc ν) z / Λ - apprW1 ν n z

theorem hasDerivAt_errE {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) : HasDerivAt (errE ν n Λ) (errE1 ν n Λ z * deriv zetaCut z) z := by
  have h1 := (hasDerivAt_of_dOp (differentiableOn_besselYc hν) hz).div_const Λ
  have h2 := (hasDerivAt_apprW hν hn hz).1
  exact (h1.sub h2).congr_deriv (by simp only [errE1]; ring)

theorem hasDerivAt_errE1 {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (errE1 ν n Λ) ((((ν : ℂ) ^ 2 * zetaCut z + psiC z) * errE ν n Λ z -
      remR ν n z * airyAi (cN ν * zetaCut z)) * deriv zetaCut z) z := by
  have h1 := (hasDerivAt_of_dOp (differentiableOn_dOp (differentiableOn_besselYc hν)) hz).div_const Λ
  have h2 := (hasDerivAt_apprW hν hn hz).2
  refine (h1.sub h2).congr_deriv ?_
  rw [besselYc_liouville hν hz, cN_cube hν]
  simp only [errE]
  ring

/-! ### Paths that are constant after `T` -/

theorem deriv_zero_of_const {z : ℝ → ℂ} {z' : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (z' t) t) {T : ℝ}
    (hend : ∀ t, T ≤ t → z t = z T) {t : ℝ} (ht : T < t) : z' t = 0 := by
  have hev : z =ᶠ[𝓝 t] fun _ => z T := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using hend x hx.le
  exact (hz t).unique ((hasDerivAt_const t (z T)).congr_of_eventuallyEq hev)

/-- A continuous function vanishing after `T` is integrable on `(s, ∞)`. -/
theorem integrableOn_Ioi_of_zero_after {f : ℝ → ℂ} (hf : Continuous f) {T : ℝ}
    (h0 : ∀ t, T < t → f t = 0) (s : ℝ) : IntegrableOn f (Ioi s) := by
  have hsub : Ioi s ⊆ Icc s T ∪ Ioi T := by
    intro t ht; by_cases h : t ≤ T
    · exact Or.inl ⟨le_of_lt ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  refine IntegrableOn.mono_set ?_ hsub
  refine (hf.continuousOn.integrableOn_Icc).union ?_
  exact (integrableOn_zero).congr_fun (fun t ht => (h0 t ht).symm) measurableSet_Ioi

theorem integrableOn_Ioi_of_zero_after' {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {T : ℝ}
    (h0 : ∀ t, T < t → f t = 0) : IntegrableOn f (Ioi 0) := by
  have hsub : Ioi (0 : ℝ) ⊆ Icc 0 (max T 0) ∪ Ioi (max T 0) := by
    intro t ht; by_cases h : t ≤ max T 0
    · exact Or.inl ⟨le_of_lt ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  refine IntegrableOn.mono_set ?_ hsub
  refine ((hf.mono Icc_subset_Ici_self).integrableOn_Icc).union ?_
  exact (integrableOn_zero).congr_fun (fun t ht => (h0 t (lt_of_le_of_lt (le_max_left _ _)
    ht)).symm) measurableSet_Ioi

/-- A function continuous on `[0, ∞)` and constant after `T ≥ 0` is bounded there. -/
theorem bdd_of_const_after {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ t, T ≤ t → f t = f T) : ∃ B, ∀ t, 0 ≤ t → f t ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hf.mono Icc_subset_Ici_self)
  refine ⟨B, fun t ht => ?_⟩
  rcases le_or_gt t T with h | h
  · exact (le_abs_self _).trans (hB t ⟨ht, h⟩)
  · rw [hc t h.le]; exact (le_abs_self _).trans (hB T ⟨hT, le_rfl⟩)

/-! ### Variation of parameters along a path in the `z`-plane -/

section PathRep

variable (ν : ℝ) (n : ℕ) (Λ : ℂ) (z z' : ℝ → ℂ)

/-- `γ′ = ζ′(z(t))z′(t)`. -/
noncomputable def cxγ' (t : ℝ) : ℂ := deriv zetaCut (z t) * z' t
noncomputable def cxY₁ (t : ℝ) : ℂ := airyAi (cN ν * zetaCut (z t))
noncomputable def cxY₁d (t : ℝ) : ℂ := cN ν * airyAiD (cN ν * zetaCut (z t))
noncomputable def cxY₂ (t : ℝ) : ℂ := airyAi (cN ν * zetaCut (z t) * omegaA)
noncomputable def cxY₂d (t : ℝ) : ℂ := cN ν * omegaA * airyAiD (cN ν * zetaCut (z t) * omegaA)
/-- The Wronskian `c e^{−πi/6}/(2π)`. -/
noncomputable def cxW : ℂ := cN ν * cexp (-(π * I / 6)) / (2 * π)
noncomputable def cxE (t : ℝ) : ℂ := errE ν n Λ (z t)
noncomputable def cxE₁ (t : ℝ) : ℂ := errE1 ν n Λ (z t)
noncomputable def cxG (t : ℝ) : ℂ := psiC (z t) * cxE ν n Λ z t - remR ν n (z t) * cxY₁ ν z t

end PathRep

theorem omegaA_cube : omegaA ^ 3 = 1 := by
  rw [omegaA, ← Complex.exp_natCast_mul]; push_cast
  rw [show (3 : ℂ) * (2 * π * I / 3) = 2 * π * I by ring, Complex.exp_two_pi_mul_I]

theorem pW_ne_zero {ν : ℝ} (hν : 0 < ν) : cxW ν ≠ 0 := by
  unfold cxW
  have := cN_ne_zero hν
  have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  exact div_ne_zero (mul_ne_zero (cN_ne_zero hν) (Complex.exp_ne_zero _)) this

theorem pW_wronskian (ν : ℝ) (z : ℝ → ℂ) (t : ℝ) :
    cxY₁ ν z t * cxY₂d ν z t - cxY₁d ν z t * cxY₂ ν z t = cxW ν := by
  have h := dlmf_9_2_8_lower (cN ν * zetaCut (z t))
  simp only [cxY₁, cxY₂d, cxY₁d, cxY₂, cxW, omegaA] at h ⊢
  linear_combination cN ν * h

theorem continuousOn_dOp2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) :
    ContinuousOn (dOp (dOp f)) slitPlane :=
  (differentiableOn_dOp (differentiableOn_dOp hf)).continuousOn

theorem differentiableOn_errE {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) :
    DifferentiableOn ℂ (errE ν n Λ) slitPlane :=
  fun _ hz => (hasDerivAt_errE hν hn Λ hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_errE1 {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) :
    DifferentiableOn ℂ (errE1 ν n Λ) slitPlane :=
  fun _ hz => (hasDerivAt_errE1 hν hn Λ hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_remR (ν : ℝ) (n : ℕ) : DifferentiableOn ℂ (remR ν n) slitPlane := by
  unfold remR
  exact ((differentiableOn_dOp (differentiableOn_dOp (differentiableOn_ucAh _))).sub
    (differentiableOn_psiC.mul (differentiableOn_ucAh _))).div_const _

/-- **Variation of parameters for `E` along a path constant after `T`.** -/
theorem errE_path_rep {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z z' : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (z' t) t) (hz'c : Continuous z') (hs : ∀ t, z t ∈ slitPlane)
    {T : ℝ} (hend : ∀ t, T ≤ t → z t = z T) (s : ℝ) :
    cxE ν n Λ z s = vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) T * cxY₁ ν z s +
      vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) T * cxY₂ ν z s +
      ∫ σ in Ioi s, vopK (cxY₁ ν z) (cxY₂ ν z) (cxW ν) s σ * (cxG ν n Λ z σ * cxγ' z z' σ) := by
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have cO : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f slitPlane → Continuous fun t => f (z t) :=
    fun hf => hf.continuousOn.comp_continuous hzc hs
  have hζ : ∀ t, HasDerivAt zetaCut (deriv zetaCut (z t)) (z t) := fun t => hasDerivAt_zetaCut (hs t)
  have hu : ∀ t, HasDerivAt (fun t => cN ν * zetaCut (z t)) (cN ν * cxγ' z z' t) t := fun t => by
    have := ((hζ t).comp t (hz t)).const_mul (cN ν)
    simpa [cxγ', mul_assoc] using this
  have huω : ∀ t, HasDerivAt (fun t => cN ν * zetaCut (z t) * omegaA)
      (cN ν * omegaA * cxγ' z z' t) t := fun t => by
    have := (hu t).mul_const omegaA
    convert this using 1; ring
  have hγ'c : Continuous (cxγ' z z') :=
    (((differentiableOn_zetaCut.deriv isOpen_slitPlane).continuousOn.comp_continuous hzc hs)).mul
      hz'c
  have hg : Continuous (cxG ν n Λ z) := by
    unfold cxG cxE cxY₁
    exact ((cO differentiableOn_psiC).mul (cO (differentiableOn_errE hν hn Λ))).sub
      ((cO (differentiableOn_remR ν n)).mul
        (differentiable_airyAi.continuous.comp (continuous_const.mul (cO differentiableOn_zetaCut))))
  have hγ0 : ∀ t, T < t → cxγ' z z' t = 0 := fun t ht => by
    simp [cxγ', deriv_zero_of_const hz hend ht]
  have hconst : ∀ {F : ℝ → ℂ}, (∀ t, T ≤ t → F t = F T) → Tendsto F atTop (𝓝 (F T)) :=
    fun hF => tendsto_const_nhds.congr' (eventually_atTop.2 ⟨T, fun t ht => (hF t ht).symm⟩)
  refine path_vop_lim (pW_ne_zero hν) (pW_wronskian ν z)
    (c := fun t => (ν : ℂ) ^ 2 * zetaCut (z t)) (γ' := cxγ' z z') (e₁ := cxE₁ ν n Λ z) ?_ ?_ ?_ ?_ ?_ ?_ hg hγ'c ?_ ?_
    ?_ ?_
  · intro t
    exact ((hasDerivAt_errE hν hn Λ (hs t)).comp t (hz t)).congr_deriv
      (by simp only [cxE₁, cxγ']; ring)
  · intro t
    have := (hasDerivAt_errE1 hν hn Λ (hs t)).comp t (hz t)
    refine this.congr_deriv ?_
    simp only [cxE, cxG, cxγ', cxY₁]; ring
  · intro t
    exact ((hasDerivAt_airyAi _).comp t (hu t)).congr_deriv (by simp only [cxY₁d]; ring)
  · intro t
    have := ((hasDerivAt_airyAiD _).comp t (hu t)).const_mul (cN ν)
    refine this.congr_deriv ?_
    simp only [cxY₁]
    rw [show cN ν * (cN ν * zetaCut (z t) * airyAi (cN ν * zetaCut (z t)) * (cN ν * cxγ' z z' t)) =
      cN ν ^ 3 * zetaCut (z t) * airyAi (cN ν * zetaCut (z t)) * cxγ' z z' t by ring, cN_cube hν]
  · intro t
    exact ((hasDerivAt_airyAi _).comp t (huω t)).congr_deriv (by simp only [cxY₂d]; ring)
  · intro t
    have := ((hasDerivAt_airyAiD _).comp t (huω t)).const_mul (cN ν * omegaA)
    refine this.congr_deriv ?_
    simp only [cxY₂]
    have h3 := omegaA_cube
    rw [show cN ν * omegaA * (cN ν * zetaCut (z t) * omegaA *
        airyAi (cN ν * zetaCut (z t) * omegaA) * (cN ν * omegaA * cxγ' z z' t)) =
      cN ν ^ 3 * omegaA ^ 3 * zetaCut (z t) * airyAi (cN ν * zetaCut (z t) * omegaA) * cxγ' z z' t
      by ring, cN_cube hν, h3, mul_one]
  · exact hconst fun t ht => by simp only [vopA, cxE, cxE₁, cxY₂, cxY₂d, hend t ht]
  · exact hconst fun t ht => by simp only [vopB, cxE, cxE₁, cxY₁, cxY₁d, hend t ht]
  · refine integrableOn_Ioi_of_zero_after ((hg.mul ?_).mul hγ'c) (T := T) (fun t ht => by simp [hγ0 t ht]) s
    exact differentiable_airyAi.continuous.comp (continuous_const.mul (cO differentiableOn_zetaCut))
  · refine integrableOn_Ioi_of_zero_after ((hg.mul ?_).mul hγ'c) (T := T) (fun t ht => by simp [hγ0 t ht]) s
    exact differentiable_airyAi.continuous.comp
      ((continuous_const.mul (cO differentiableOn_zetaCut)).mul continuous_const)

/-! ### The error bound along a path -/

theorem UpPt.one_sub_sq_mem {z : ℂ} (h : UpPt z) : 1 - z ^ 2 ∈ slitPlane := by
  rcases h with h | ⟨h0, h1, h2⟩
  · exact (mem_om0_of_im_ne_zero h.ne').2
  · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hz]; left; simp [sq]; nlinarith

theorem continuous_kapF_path {z : ℝ → ℂ} (hzc : Continuous z) (hup : ∀ t, UpPt (z t)) :
    Continuous fun t => kapF (z t) :=
  continuous_iff_continuousAt.2 fun t =>
    (continuousAt_kapF (hup t).one_sub_sq_mem).comp hzc.continuousAt

section PathBound

variable (ν : ℝ) (z : ℝ → ℂ)

/-- `P = (1 + |u|)^{−1/4}F^ν`. -/
noncomputable def pathP (t : ℝ) : ℝ :=
  (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) * kapF (z t) ^ ν
/-- `Q = (1 + |u|)^{−1/4}F^{−ν}`. -/
noncomputable def pathQ (t : ℝ) : ℝ :=
  (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) * (kapF (z t) ^ ν)⁻¹

end PathBound

/-- **The error bound for `E` along a path** constant after `T`, with `F` quasi-monotone. -/
theorem errE_path_bound : ∃ K₀ C₁ C₂ : ℝ, 0 < K₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {ν : ℝ} (_ : 0 < ν) {n : ℕ} (_ : 1 ≤ n) (Λ : ℂ) {z z' : ℝ → ℂ}
    (_ : ∀ t, HasDerivAt z (z' t) t) (_ : Continuous z') (_ : ∀ t, UpPt (z t))
    {T : ℝ} (_ : 0 ≤ T) (_ : ∀ t, T ≤ t → z t = z T) {M : ℝ} (_ : 1 ≤ M)
    (_ : ∀ s σ, 0 ≤ s → s ≤ σ → kapF (z σ) ^ ν ≤ M * kapF (z s) ^ ν),
      ‖cxE ν n Λ z 0‖ ≤ pathP ν z 0 *
        ((C₁ * ‖vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) T‖ +
          C₂ * M ^ 2 * ‖vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) T‖ *
            ((kapF (z T) ^ ν)⁻¹) ^ 2) +
          K₀ * (1 + M ^ 2) / ‖cxW ν‖ * ∫ σ in Ioi 0, pathQ ν z σ *
            (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) * ‖cxγ' z z' σ‖) *
        Real.exp (K₀ * (1 + M ^ 2) / ‖cxW ν‖ * ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ *
          ‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) := by
  obtain ⟨K₀, hK₀, hker⟩ := airy_kernel_bound
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  obtain ⟨C₂, hC₂, h₂⟩ := airy_partner_weighted
  refine ⟨K₀, C₁, C₂, hK₀, hC₁, hC₂, fun {ν} hν {n} hn Λ {z z'} hz hz'c hup {T} hT hend {M} hM hmon
    => ?_⟩
  have hs : ∀ t, z t ∈ slitPlane := fun t => (hup t).mem_slitPlane
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have cO : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f slitPlane → Continuous fun t => f (z t) :=
    fun hf => hf.continuousOn.comp_continuous hzc hs
  set u : ℝ → ℂ := fun t => cN ν * zetaCut (z t)
  have cu : Continuous u := continuous_const.mul (cO differentiableOn_zetaCut)
  have hf : ∀ t, Real.exp (-(airyZeta (u t)).re) = kapF (z t) ^ ν := fun t =>
    exp_neg_re_airyZeta_scaled hν (hup t)
  have hfi : ∀ t, Real.exp (airyZeta (u t)).re = (kapF (z t) ^ ν)⁻¹ := fun t => by
    rw [← hf t, ← Real.exp_neg, neg_neg]
  have harg : ∀ t, arg (u t) ≤ 0 := fun t => arg_scaled_zeta_nonpos hν (hup t)
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t =>
    Real.rpow_pos_of_pos (kapF_pos (hup t).ne_zero) _
  have hcF : Continuous fun t => kapF (z t) ^ ν :=
    (continuous_kapF_path hzc hup).rpow_const fun t => Or.inl (kapF_pos (hup t).ne_zero).ne'
  have hc4 : Continuous fun t => (1 + ‖u t‖) ^ (-(1 / 4 : ℝ)) :=
    (continuous_const.add cu.norm).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  have cP : Continuous (pathP ν z) := hc4.mul hcF
  have cQ : Continuous (pathQ ν z) := hc4.mul (hcF.inv₀ fun t => (hF0 t).ne')
  have hP0 : ∀ t, 0 < pathP ν z t := fun t => mul_pos (by positivity) (hF0 t)
  have hQ0 : ∀ t, 0 ≤ pathQ ν z t := fun t => mul_nonneg (by positivity) (inv_nonneg.2 (hF0 t).le)
  have cY₁ : Continuous (cxY₁ ν z) := differentiable_airyAi.continuous.comp cu
  have cγ' : Continuous (cxγ' z z') :=
    (((differentiableOn_zetaCut.deriv isOpen_slitPlane).continuousOn.comp_continuous hzc hs)).mul
      hz'c
  have cψ : Continuous fun t => ‖psiC (z t)‖ := (cO differentiableOn_psiC).norm
  have cR : Continuous fun t => ‖remR ν n (z t)‖ := (cO (differentiableOn_remR ν n)).norm
  have cpe : Continuous (cxE ν n Λ z) := cO (differentiableOn_errE hν hn Λ)
  have hγ0 : ∀ t, T < t → cxγ' z z' t = 0 := fun t ht => by
    simp [cxγ', deriv_zero_of_const hz hend ht]
  set κ := K₀ * (1 + M ^ 2) / ‖cxW ν‖
  have hW0 : 0 < ‖cxW ν‖ := norm_pos_iff.2 (pW_ne_zero hν)
  have hκ : 0 ≤ κ := by positivity
  set A := vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) T
  set B := vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) T
  have hrep0 := fun s => errE_path_rep hν hn Λ hz hz'c hs hend s
  have hmc : ContinuousOn (fun s => ‖cxE ν n Λ z s‖ / pathP ν z s) (Ici 0) :=
    (cpe.norm.div cP fun t => (hP0 t).ne').continuousOn
  obtain ⟨Bm, hBm⟩ := bdd_of_const_after hmc hT (fun t ht => by simp only [cxE, pathP, hend t ht])
  have hFT : ∀ s, 0 ≤ s → kapF (z T) ^ ν ≤ M * kapF (z s) ^ ν := fun s hs0 => by
    rcases le_total s T with h | h
    · exact hmon s T hs0 h
    · rw [hend s h]; nlinarith [hF0 T]
  refine path_vop_bound (K := vopK (cxY₁ ν z) (cxY₂ ν z) (cxW ν)) (g := cxG ν n Λ z)
    (P := pathP ν z) (Q := pathQ ν z) (ψ := fun t => ‖psiC (z t)‖)
    (F := fun t => ‖remR ν n (z t)‖ * ‖cxY₁ ν z t‖) (B := Bm) hκ (fun s _ => hP0 s) (fun s _ => hQ0 s)
    (fun s _ => norm_nonneg _) (fun s _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ?_ ?_ ?_ hmc hBm ?_ ?_ ?_
  · -- the boundary terms
    intro s hs0
    rw [hrep0 s, add_sub_cancel_right]
    set fs := kapF (z s) ^ ν
    set fT := kapF (z T) ^ ν
    have hfs := hF0 s
    have hfT := hF0 T
    set p4 := (1 + ‖u s‖) ^ (-(1 / 4 : ℝ))
    have hp4 : 0 ≤ p4 := by positivity
    have hPs : pathP ν z s = p4 * fs := rfl
    have hY₁ : ‖cxY₁ ν z s‖ ≤ C₁ * pathP ν z s := by
      have := h₁ (u s); rw [hf s] at this
      rw [hPs]; calc ‖cxY₁ ν z s‖ ≤ C₁ * p4 * fs := this
        _ = C₁ * (p4 * fs) := by ring
    have hinv : fs⁻¹ ≤ M * fT⁻¹ := by
      have h1 : fT / fs ≤ M := by rw [div_le_iff₀ hfs]; exact hFT s hs0
      calc fs⁻¹ = fT / fs * fT⁻¹ := by
            rw [div_mul_eq_mul_div, mul_inv_cancel₀ hfT.ne', one_div]
        _ ≤ M * fT⁻¹ := by gcongr
    have hY₂ : ‖cxY₂ ν z s‖ ≤ C₂ * M ^ 2 * (fT⁻¹) ^ 2 * pathP ν z s := by
      have := ((h₂ (u s)).1 (harg s)).1; rw [hfi s] at this
      have hsq : (fs⁻¹) ^ 2 ≤ (M * fT⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      calc ‖cxY₂ ν z s‖ ≤ C₂ * p4 * fs⁻¹ := this
        _ = C₂ * p4 * fs * (fs⁻¹) ^ 2 := by field_simp
        _ ≤ C₂ * p4 * fs * (M * fT⁻¹) ^ 2 := by gcongr
        _ = C₂ * M ^ 2 * (fT⁻¹) ^ 2 * pathP ν z s := by rw [hPs]; ring
    calc ‖A * cxY₁ ν z s + B * cxY₂ ν z s‖ ≤ ‖A‖ * ‖cxY₁ ν z s‖ + ‖B‖ * ‖cxY₂ ν z s‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ‖A‖ * (C₁ * pathP ν z s) + ‖B‖ * (C₂ * M ^ 2 * (fT⁻¹) ^ 2 * pathP ν z s) := by gcongr
      _ = _ := by ring
  · -- the kernel
    intro s hs0 σ hsσ
    have hk := hker (u := u s) (v := u σ) (harg s) (harg σ) hM
      (by rw [hf, hf]; exact hmon s σ hs0 hsσ)
    rw [hf s, hfi σ] at hk
    simp only [vopK, norm_div]
    rw [div_le_iff₀ hW0]
    calc ‖cxY₁ ν z s * cxY₂ ν z σ - cxY₂ ν z s * cxY₁ ν z σ‖ ≤
        K₀ * (1 + M ^ 2) * pathP ν z s * pathQ ν z σ := by
          refine hk.trans_eq ?_; simp only [pathP, pathQ]; ring
      _ = κ * pathP ν z s * pathQ ν z σ * ‖cxW ν‖ := by simp only [κ]; field_simp
  · -- the forcing
    intro σ _
    simp only [cxG]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  · exact (continuous_const.mul (((cP.mul cQ).mul cψ).mul cγ'.norm)).continuousOn
  · exact integrableOn_Ioi_of_zero_after' (((cQ.mul (cR.mul cY₁.norm)).mul cγ'.norm).continuousOn)
      (T := T) (fun t ht => by simp [hγ0 t ht])
  · exact integrableOn_Ioi_of_zero_after' ((((cP.mul cQ).mul cψ).mul cγ'.norm).continuousOn)
      (T := T) (fun t ht => by simp [hγ0 t ht])

end Azurite.DLMF
