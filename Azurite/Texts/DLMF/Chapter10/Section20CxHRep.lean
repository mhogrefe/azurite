/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHVar

@[expose] public section

/-!
# Variation of parameters for `E_H` along `arcUp`

Along a path, `e = E_H(z)` and `e₁ = DE_H(z)` satisfy `e′ = e₁γ′`,
`e₁′ = (ν²ζ e + g)γ′` with `g = ψE_H − R_n Ai(uω)` (`cxGH`), the same Airy basis
`Y₁ = Ai(u)`, `Y₂ = Ai(uω)` as for `J`. Along `arcUp` (fixed `ν`): `|E_H| ≤ B envPH`
(compactness + `errEH_far`, `cxEH_bdd`), the boundary Wronskian with the recessive `Y₂` tends to
`0` (`vopA_cxEH_tendsto`), and the one with the dominant `Y₁` has a limit (`vopB_cxEH_tendsto`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

section PathRepH

variable (ν : ℝ) (n : ℕ) (Λ : ℂ) (z : ℝ → ℂ)

noncomputable def cxEH (t : ℝ) : ℂ := errEH ν n Λ (z t)
noncomputable def cxEH₁ (t : ℝ) : ℂ := errE1H ν n Λ (z t)
noncomputable def cxGH (t : ℝ) : ℂ := psiC (z t) * cxEH ν n Λ z t - remR ν n (z t) * cxY₂ ν z t

end PathRepH

/-- The boundary Wronskian with `Ai(u)` as a function of the point. -/
noncomputable def vopBH (ν : ℝ) (n : ℕ) (Λ : ℂ) (w : ℂ) : ℂ :=
  (errE1H ν n Λ w * airyAi (cN ν * zetaCut w) -
    errEH ν n Λ w * (cN ν * airyAiD (cN ν * zetaCut w))) / cxW ν

/-- Its limit along `i∞`. -/
noncomputable def bH (ν : ℝ) (n : ℕ) (Λ : ℂ) : ℂ :=
  limUnder atTop fun y : ℝ => vopBH ν n Λ ((y : ℂ) * I)

theorem cxY₂_eq_aiW (ν : ℝ) (z : ℝ → ℂ) (t : ℝ) : cxY₂ ν z t = aiW (cN ν * zetaCut (z t)) := rfl

/-- The derivative identities along any `C¹` path in the cut plane. -/
theorem cxEH_derivs {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) (Λ : ℂ) {z z' : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (z' t) t) (hs : ∀ t, z t ∈ slitPlane) (t : ℝ) :
    HasDerivAt (cxEH ν n Λ z) (cxEH₁ ν n Λ z t * cxγ' z z' t) t ∧
    HasDerivAt (cxEH₁ ν n Λ z)
      (((ν : ℂ) ^ 2 * zetaCut (z t) * cxEH ν n Λ z t + cxGH ν n Λ z t) * cxγ' z z' t) t := by
  constructor
  · exact ((hasDerivAt_errEH hν hn Λ (hs t)).comp t (hz t)).congr_deriv
      (by simp only [cxEH₁, cxγ']; ring)
  · have := (hasDerivAt_errE1H hν hn Λ (hs t)).comp t (hz t)
    refine this.congr_deriv ?_
    simp only [cxEH, cxGH, cxγ', cxY₂_eq_aiW]; ring

/-- The Airy basis derivatives along a path. -/
theorem cxY_derivs {ν : ℝ} (hν : 0 < ν) {z z' : ℝ → ℂ}
    (hz : ∀ t, HasDerivAt z (z' t) t) (hs : ∀ t, z t ∈ slitPlane) (t : ℝ) :
    HasDerivAt (cxY₁ ν z) (cxY₁d ν z t * cxγ' z z' t) t ∧
    HasDerivAt (cxY₁d ν z) ((ν : ℂ) ^ 2 * zetaCut (z t) * cxY₁ ν z t * cxγ' z z' t) t ∧
    HasDerivAt (cxY₂ ν z) (cxY₂d ν z t * cxγ' z z' t) t ∧
    HasDerivAt (cxY₂d ν z) ((ν : ℂ) ^ 2 * zetaCut (z t) * cxY₂ ν z t * cxγ' z z' t) t := by
  have hζ : HasDerivAt zetaCut (deriv zetaCut (z t)) (z t) := hasDerivAt_zetaCut (hs t)
  have hu : HasDerivAt (fun t => cN ν * zetaCut (z t)) (cN ν * cxγ' z z' t) t := by
    have := (hζ.comp t (hz t)).const_mul (cN ν)
    simpa [cxγ', mul_assoc] using this
  have huω : HasDerivAt (fun t => cN ν * zetaCut (z t) * omegaA)
      (cN ν * omegaA * cxγ' z z' t) t := by
    have := hu.mul_const omegaA
    convert this using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_airyAi _).comp t hu).congr_deriv (by simp only [cxY₁d]; ring)
  · have := ((hasDerivAt_airyAiD _).comp t hu).const_mul (cN ν)
    refine this.congr_deriv ?_
    simp only [cxY₁]
    rw [show cN ν * (cN ν * zetaCut (z t) * airyAi (cN ν * zetaCut (z t)) * (cN ν * cxγ' z z' t)) =
      cN ν ^ 3 * zetaCut (z t) * airyAi (cN ν * zetaCut (z t)) * cxγ' z z' t by ring, cN_cube hν]
  · exact ((hasDerivAt_airyAi _).comp t huω).congr_deriv (by simp only [cxY₂d]; ring)
  · have := ((hasDerivAt_airyAiD _).comp t huω).const_mul (cN ν * omegaA)
    refine this.congr_deriv ?_
    simp only [cxY₂]
    have h3 := omegaA_cube
    rw [show cN ν * omegaA * (cN ν * zetaCut (z t) * omegaA *
        airyAi (cN ν * zetaCut (z t) * omegaA) * (cN ν * omegaA * cxγ' z z' t)) =
      cN ν ^ 3 * omegaA ^ 3 * zetaCut (z t) * airyAi (cN ν * zetaCut (z t) * omegaA) * cxγ' z z' t
      by ring, cN_cube hν, h3, mul_one]

/-! ### Along `arcUp` -/

section ArcUp

variable {r₀ θ₀ : ℝ}

theorem arcUp_upPt (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) : UpPt (arcUp r₀ θ₀ t) :=
  Or.inl (arcUp_im_pos hr h0 hπ t)

theorem continuous_arcUp (r₀ θ₀ : ℝ) : Continuous (arcUp r₀ θ₀) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_arcUp r₀ θ₀ t).continuousAt

theorem continuous_deriv_arcUp (r₀ θ₀ : ℝ) : Continuous (deriv (arcUp r₀ θ₀)) := by
  rw [show deriv (arcUp r₀ θ₀) = fun t => ((upRhoD r₀ t : ℂ) + (upRho r₀ t : ℂ) *
      (upThetaD θ₀ t * I)) * cexp (upTheta θ₀ t * I) from
    funext fun t => (hasDerivAt_arcUp r₀ θ₀ t).deriv]
  exact continuous_arcUpD r₀ θ₀

/-- On the final leg the path is the imaginary axis. -/
theorem arcUp_ray {t : ℝ} (ht : 2 ≤ t) : arcUp r₀ θ₀ t = ((r₀ * t : ℝ) : ℂ) * I :=
  arcUp_of_two_le ht

/-- **A-priori bound**: `|E_H| ≤ B envPH` along `arcUp` (fixed `ν`). -/
theorem cxEH_bdd {ν : ℝ} (hν : 1 ≤ ν) {n : ℕ} (hn : 1 ≤ n) {Λ : ℂ} (hΛ : Λ ≠ 0)
    (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖cxEH ν n Λ (arcUp r₀ θ₀) t‖ ≤ B * pathQ ν (arcUp r₀ θ₀) t := by
  have hνp : 0 < ν := by linarith
  obtain ⟨C, Y, hC, hY, hfar⟩ := errEH_far hν hn hΛ
  set z := arcUp r₀ θ₀
  have hup := arcUp_upPt hr h0 hπ
  have hzc := continuous_arcUp r₀ θ₀
  have hs : ∀ t, z t ∈ slitPlane := fun t => (hup t).mem_slitPlane
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t => Real.rpow_pos_of_pos (kapF_pos (hup t).ne_zero) _
  have hcF : Continuous fun t => kapF (z t) ^ ν :=
    (continuous_kapF.comp hzc).rpow_const fun t => Or.inl (kapF_pos (hup t).ne_zero).ne'
  have hc4 : Continuous fun t => (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) :=
    (continuous_const.add ((continuous_const.mul
      (differentiableOn_zetaCut.continuousOn.comp_continuous hzc hs)).norm)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  have cQ : Continuous (pathQ ν z) := hc4.mul (hcF.inv₀ fun t => (hF0 t).ne')
  have hQ0 : ∀ t, 0 < pathQ ν z t := fun t => mul_pos (by positivity) (inv_pos.2 (hF0 t))
  have cE : Continuous (cxEH ν n Λ z) :=
    (differentiableOn_errEH hνp hn Λ).continuousOn.comp_continuous hzc hs
  set T := max 2 (Y / r₀)
  have hmc : ContinuousOn (fun s => ‖cxEH ν n Λ z s‖ / pathQ ν z s) (Icc 0 T) :=
    (cE.norm.div cQ fun t => (hQ0 t).ne').continuousOn
  obtain ⟨Bm, hBm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hmc
  refine ⟨max |Bm| C, by positivity, fun t => ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · -- before the start the path is the arc at `θ₀`
    have hz0 : z t = z 0 := by
      simp [z, arcUp, upRho, upTheta, Real.smoothTransition.zero_of_nonpos ht0,
        Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
        Real.smoothTransition.zero]
    have h := hBm 0 ⟨le_rfl, by positivity⟩
    rw [Real.norm_of_nonneg (by have := hQ0 0; positivity), div_le_iff₀ (hQ0 0)] at h
    simp only [cxEH, pathQ] at h ⊢
    rw [hz0]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _))
      (hQ0 0).le)
  rcases le_or_gt t T with htT | htT
  · have h := hBm t ⟨ht0.le, htT⟩
    rw [Real.norm_of_nonneg (by have := hQ0 t; positivity), div_le_iff₀ (hQ0 t)] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _))
      (hQ0 t).le)
  · have ht2 : 2 ≤ t := (le_max_left _ _).trans htT.le
    have hyt : Y ≤ r₀ * t := by
      have := (le_max_right _ _).trans htT.le
      rw [div_le_iff₀ hr] at this; linarith
    have hzt : z t = ((r₀ * t : ℝ) : ℂ) * I := arcUp_ray ht2
    have := (hfar (r₀ * t) hyt).1
    simp only [cxEH, pathQ]
    rw [hzt]
    exact this.trans (by
      have := envPH_nonneg ν (((r₀ * t : ℝ) : ℂ) * I)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) this)

theorem arg_arcUp (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) :
    arg (arcUp r₀ θ₀ t) = upTheta θ₀ t := by
  obtain ⟨a, b⟩ := upTheta_pos h0 hπ t
  rw [arcUp, Complex.arg_ofReal_mul (upRho_pos hr t) _, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩]

theorem arg_arcUp_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) (hr : 0 < r₀) (h0 : 0 < θ₀) (hθδ : θ₀ ≤ π - δ)
    (t : ℝ) : arg (arcUp r₀ θ₀ t) ≤ π - δ := by
  rw [arg_arcUp hr h0 (by linarith) t]
  obtain ⟨s, hs0, hs1, e⟩ := upTheta_mem (θ₀ := θ₀) t
  rw [e]; nlinarith

theorem majF_norm_deriv_arcUp_le (hr : 0 < r₀) (t : ℝ) :
    majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖ ≤
      majF (upRho r₀ t) * upRhoD r₀ t + |upThetaD θ₀ t| := by
  have hρ := upRho_pos hr t
  have hm := majF_pos hρ
  have hmr : majF (upRho r₀ t) * upRho r₀ t ≤ 1 := by
    unfold majF; rw [div_mul_cancel₀ _ hρ.ne']
    have := abs_nonneg (Real.log (upRho r₀ t))
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  calc majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖
      ≤ majF (upRho r₀ t) * (upRhoD r₀ t + upRho r₀ t * |upThetaD θ₀ t|) :=
        mul_le_mul_of_nonneg_left (norm_deriv_arcUp_le hr t) hm.le
    _ = majF (upRho r₀ t) * upRhoD r₀ t + (majF (upRho r₀ t) * upRho r₀ t) * |upThetaD θ₀ t| := by
        ring
    _ ≤ majF (upRho r₀ t) * upRhoD r₀ t + 1 * |upThetaD θ₀ t| := by gcongr
    _ = _ := by ring

/-- **The Wronskian with the recessive `Y₂` vanishes at `i∞`.** -/
theorem vopA_cxEH_tendsto {ν : ℝ} (hν : 1 ≤ ν) {n : ℕ} (hn : 1 ≤ n) {Λ : ℂ} (hΛ : Λ ≠ 0)
    (hr : 0 < r₀) :
    Tendsto (vopA (cxEH ν n Λ (arcUp r₀ θ₀)) (cxEH₁ ν n Λ (arcUp r₀ θ₀)) (cxY₂ ν (arcUp r₀ θ₀))
      (cxY₂d ν (arcUp r₀ θ₀)) (cxW ν)) atTop (𝓝 0) := by
  have hνp : 0 < ν := by linarith
  obtain ⟨C, Y, hC, hY, hfar⟩ := errEH_far hν hn hΛ
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  have hW0 : 0 < ‖cxW ν‖ := norm_pos_iff.2 (pW_ne_zero hνp)
  set K' := C * (c₀ * C₂ * Real.sqrt c₀ + C₁) / ‖cxW ν‖
  have hK' : 0 ≤ K' := by positivity
  -- the bound on the final leg
  have hbd : ∀ t, max 2 (Y / r₀) ≤ t →
      ‖vopA (cxEH ν n Λ (arcUp r₀ θ₀)) (cxEH₁ ν n Λ (arcUp r₀ θ₀)) (cxY₂ ν (arcUp r₀ θ₀))
        (cxY₂d ν (arcUp r₀ θ₀)) (cxW ν) t‖ ≤ 2 * K' * 4 * Real.exp (-(2 * (r₀ * t))) := by
    intro t ht
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    have hyt : Y ≤ r₀ * t := by
      have := (le_max_right _ _).trans ht; rw [div_le_iff₀ hr] at this; linarith
    set y := r₀ * t
    set w : ℂ := (y : ℂ) * I
    have hzt : arcUp r₀ θ₀ t = w := arcUp_ray ht2
    have hwim : w.im = y := by simp [w]
    have hwre : w.re = 0 := by simp [w]
    have hup : UpPt w := Or.inl (by rw [hwim]; linarith)
    obtain ⟨hE, hE₁⟩ := hfar y hyt
    obtain ⟨hY₂, hY₂d⟩ := hA ν hν w hup
    set s := ‖zetaCut w‖
    set P := envPH ν w
    have hP0 : 0 ≤ P := envPH_nonneg ν w
    have hcn : ‖cN ν‖ = c₀ := by rw [cN, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    -- `P²(1 + √s) ≤ 2F^{−2ν}`
    have hk0 : 0 < kapF w := kapF_pos hup.ne_zero
    set f := (kapF w ^ ν)⁻¹
    have hf0 : 0 < f := inv_pos.2 (Real.rpow_pos_of_pos hk0 _)
    set a := 1 + ‖cN ν * zetaCut w‖
    have ha1 : 1 ≤ a := by simp only [a]; linarith [norm_nonneg (cN ν * zetaCut w)]
    have haeq : a = 1 + c₀ * s := by simp only [a, norm_mul, hcn, s]
    have hPa : P = a ^ (-(1 / 4 : ℝ)) * f := rfl
    have hP2 : P * P * Real.sqrt a = f * f := by
      rw [hPa]
      have : a ^ (-(1 / 4 : ℝ)) * a ^ (-(1 / 4 : ℝ)) * Real.sqrt a = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        norm_num
      calc a ^ (-(1 / 4 : ℝ)) * f * (a ^ (-(1 / 4 : ℝ)) * f) * Real.sqrt a
          = (a ^ (-(1 / 4 : ℝ)) * a ^ (-(1 / 4 : ℝ)) * Real.sqrt a) * (f * f) := by ring
        _ = f * f := by rw [this, one_mul]
    have hsa : 1 + Real.sqrt s ≤ 2 * Real.sqrt a := by
      have h1 : Real.sqrt s ≤ Real.sqrt a :=
        Real.sqrt_le_sqrt (by rw [haeq]; nlinarith [norm_nonneg (zetaCut w)])
      have h2 : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
      linarith
    -- `F ≥ e^y/2`
    have hF := (kapF_strip (w := w) (by rw [hwre]; simp) (by rw [hwim]; linarith)).1
    rw [hwim] at hF
    have hF1 : 1 ≤ kapF w := le_trans (by
      have := Real.add_one_le_exp y; linarith) hF
    have hfF : f ≤ 2 * Real.exp (-y) := by
      have hν' : kapF w ≤ kapF w ^ ν := by
        conv_lhs => rw [← Real.rpow_one (kapF w)]
        exact Real.rpow_le_rpow_of_exponent_le hF1 hν
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos hk0 _) (by positivity), Real.exp_neg, mul_inv,
        inv_inv]
      linarith
    have hff : f * f ≤ 4 * Real.exp (-(2 * y)) := by
      have : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; nlinarith
    simp only [vopA, cxEH, cxEH₁, cxY₂, cxY₂d]
    rw [hzt, norm_div]
    rw [div_le_iff₀ hW0]
    have hY₂' : ‖airyAi (cN ν * zetaCut w * omegaA)‖ ≤ C₁ * P := hY₂
    have hY₂d' : ‖cN ν * omegaA * airyAiD (cN ν * zetaCut w * omegaA)‖ ≤
        c₀ * (C₂ * P * (Real.sqrt c₀ * (1 + Real.sqrt s))) := by
      rw [show cN ν * omegaA * airyAiD (cN ν * zetaCut w * omegaA) =
        cN ν * aiWD (cN ν * zetaCut w) by simp only [aiWD]; ring, norm_mul, hcn]
      gcongr
    calc ‖errEH ν n Λ w * (cN ν * omegaA * airyAiD (cN ν * zetaCut w * omegaA)) -
          errE1H ν n Λ w * airyAi (cN ν * zetaCut w * omegaA)‖
        ≤ ‖errEH ν n Λ w‖ * ‖cN ν * omegaA * airyAiD (cN ν * zetaCut w * omegaA)‖ +
          ‖errE1H ν n Λ w‖ * ‖airyAi (cN ν * zetaCut w * omegaA)‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul (errE1H ν n Λ w)]
      _ ≤ C * P * (c₀ * (C₂ * P * (Real.sqrt c₀ * (1 + Real.sqrt s)))) +
          C * Real.sqrt s * P * (C₁ * P) := by gcongr
      _ ≤ C * (c₀ * C₂ * Real.sqrt c₀ + C₁) * (P * P * (1 + Real.sqrt s)) := by
          have : 0 ≤ C * C₁ * P * P := by positivity
          nlinarith [Real.sqrt_nonneg s]
      _ ≤ C * (c₀ * C₂ * Real.sqrt c₀ + C₁) * (P * P * (2 * Real.sqrt a)) := by gcongr
      _ = C * (c₀ * C₂ * Real.sqrt c₀ + C₁) * (2 * (f * f)) := by rw [← hP2]; ring
      _ ≤ C * (c₀ * C₂ * Real.sqrt c₀ + C₁) * (2 * (4 * Real.exp (-(2 * y)))) := by gcongr
      _ = 2 * K' * 4 * Real.exp (-(2 * (r₀ * t))) * ‖cxW ν‖ := by
          simp only [K', y]; field_simp
  refine squeeze_zero_norm' (eventually_atTop.2 ⟨_, hbd⟩) ?_
  have : Tendsto (fun t : ℝ => Real.exp (-(2 * (r₀ * t)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop hr).const_mul_atTop (by norm_num))
  simpa using this.const_mul (2 * K' * 4)

end ArcUp

end Azurite.DLMF
