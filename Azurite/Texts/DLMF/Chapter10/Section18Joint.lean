/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Phi
public import Azurite.Texts.DLMF.Chapter10.Section9Schlafli

@[expose] public section

/-!
# DLMF §10.18(i): `θ_ν(x)`, `φ_ν(x)` are continuous in `(ν, x)`

Schläfli's integrals 10.9.6–10.9.7 make `J_ν(z)`, `Y_ν(z)` jointly continuous in `(ν, z)` on
`ℜz > 0` (dominated convergence for `∫₀^∞ e^{−z sinh t − μt} dt`). Hence `H⁽¹⁾_ν(x)` and
`H⁽¹⁾_ν′(x) = (ν/x)H⁽¹⁾_ν(x) − H⁽¹⁾_{ν+1}(x)` are jointly continuous for real `ν` and `x > 0`.
Then:
* `θ_ν(x) = θ_ν(1) + ∫₁ˣ 2/(πtM_ν(t)²) dt` is a parametric primitive of a continuous integrand,
  and `θ_ν(1)` is continuous in `ν ≥ 0` (`continuousOn_besselTheta_one`);
* `φ_ν(x) = θ_ν(x) + arg(H′/H)`, because `0 < φ − θ < π` and `e^{i(φ−θ)} = (H′/H)/|H′/H|`, and
  `H′/H` lies in the upper half-plane where `arg` is continuous.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Joint continuity of `J`, `Y`, `H⁽¹⁾` -/

/-- `(z, μ) ↦ ∫₀^∞ e^{−z sinh t − μt} dt` is continuous on `ℜz > 0`. -/
theorem continuousOn_schlafliT₂ :
    ContinuousOn (fun p : ℂ × ℂ => schlafliT p.1 p.2) {p | 0 < p.1.re} := by
  intro p₀ hp₀
  have hp₀' : 0 < p₀.1.re := hp₀
  have hε : 0 < p₀.1.re / 2 := by positivity
  refine (continuousAt_of_dominated (μ := volume.restrict (Ioi 0))
    (F := fun (p : ℂ × ℂ) (t : ℝ) => cexp (-(p.1 * Real.sinh t) - p.2 * t))
    (bound := fun t => Real.exp ((|p₀.2.re| + 1) * t - p₀.1.re / 2 * Real.sinh t))
    (Eventually.of_forall fun p => (by fun_prop : Continuous fun t : ℝ =>
      cexp (-(p.1 * Real.sinh t) - p.2 * t)).aestronglyMeasurable) ?_
    (integrableOn_exp_mul_sub_sinh _ hε)
    (Eventually.of_forall fun t => (by fun_prop : Continuous fun p : ℂ × ℂ =>
      cexp (-(p.1 * Real.sinh t) - p.2 * t)).continuousAt)).continuousWithinAt
  filter_upwards [Metric.ball_mem_nhds p₀ (lt_min one_pos hε)] with p hp
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_cexp_sinh]
  apply Real.exp_le_exp.2
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have h1 : |p.2.re - p₀.2.re| < 1 := by
    have := (Complex.abs_re_le_norm (p.2 - p₀.2)).trans_lt
      (by rw [← dist_eq_norm]; exact hp.2.trans_le (min_le_left _ _))
    rwa [sub_re] at this
  have h2 : |p.1.re - p₀.1.re| < p₀.1.re / 2 := by
    have := (Complex.abs_re_le_norm (p.1 - p₀.1)).trans_lt
      (by rw [← dist_eq_norm]; exact hp.1.trans_le (min_le_right _ _))
    rwa [sub_re] at this
  rw [abs_lt] at h1 h2
  have h3 := neg_abs_le p₀.2.re
  have ht0 : 0 < t := ht
  have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 ht0.le
  nlinarith

theorem continuous_schlafliCos₂ :
    Continuous fun p : ℂ × ℂ => ∫ θ in (0 : ℝ)..π, cos (p.2 * Real.sin θ - p.1 * θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℂ × ℂ) θ => cos (p.2 * Real.sin θ - p.1 * θ)) (by fun_prop) 0 π

theorem continuous_schlafliSin₂ :
    Continuous fun p : ℂ × ℂ => ∫ θ in (0 : ℝ)..π, sin (p.2 * Real.sin θ - p.1 * θ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℂ × ℂ) θ => sin (p.2 * Real.sin θ - p.1 * θ)) (by fun_prop) 0 π

/-- `(ν, z) ↦ T(z, g(ν))` on `ℜz > 0`, for continuous `g`. -/
theorem continuousOn_schlafliT_comp {g : ℂ → ℂ} (hg : Continuous g) :
    ContinuousOn (fun p : ℂ × ℂ => schlafliT p.2 (g p.1)) {p | 0 < p.2.re} :=
  continuousOn_schlafliT₂.comp (continuous_snd.prodMk (hg.comp continuous_fst)).continuousOn
    fun _ hp => hp

/-- `(ν, z) ↦ J_ν(z)` is continuous on `ℜz > 0`. -/
theorem continuousOn_besselJ₂ : ContinuousOn (fun p : ℂ × ℂ => besselJ p.1 p.2) {p | 0 < p.2.re} := by
  have hc : Continuous fun p : ℂ × ℂ => sin (p.1 * π) / π := by fun_prop
  have h : ContinuousOn (fun p : ℂ × ℂ => 1 / π * (∫ θ in (0 : ℝ)..π,
      cos (p.2 * Real.sin θ - p.1 * θ)) - sin (p.1 * π) / π * schlafliT p.2 (id p.1))
      {p | 0 < p.2.re} :=
    ((continuous_const.mul continuous_schlafliCos₂).continuousOn).sub
      (hc.continuousOn.mul (continuousOn_schlafliT_comp continuous_id))
  refine h.congr fun p hp => ?_
  exact dlmf_10_9_6 p.1 hp

/-- `(ν, z) ↦ Y_ν(z)` is continuous on `ℜz > 0`. -/
theorem continuousOn_besselY₂ : ContinuousOn (fun p : ℂ × ℂ => besselY p.1 p.2) {p | 0 < p.2.re} := by
  have hc : Continuous fun p : ℂ × ℂ => cos (p.1 * π) := by fun_prop
  have h : ContinuousOn (fun p : ℂ × ℂ => 1 / π * (∫ θ in (0 : ℝ)..π,
      sin (p.2 * Real.sin θ - p.1 * θ)) - 1 / π * (schlafliT p.2 (-p.1) +
        cos (p.1 * π) * schlafliT p.2 (id p.1))) {p | 0 < p.2.re} :=
    ((continuous_const.mul continuous_schlafliSin₂).continuousOn).sub
      (continuousOn_const.mul ((continuousOn_schlafliT_comp continuous_neg).add
        (hc.continuousOn.mul (continuousOn_schlafliT_comp continuous_id))))
  refine h.congr fun p hp => ?_
  rw [dlmf_10_9_7 p.1 hp, integral_schlafliY_eq hp]
  rfl

theorem continuousOn_hankelH1₂ :
    ContinuousOn (fun p : ℂ × ℂ => hankelH1 p.1 p.2) {p | 0 < p.2.re} :=
  continuousOn_besselJ₂.add (continuousOn_const.mul continuousOn_besselY₂)

/-- `(ν, x) ↦ H⁽¹⁾_{ν+c}(x)` on `ℝ × (0, ∞)`. -/
theorem continuousOn_hankelH1_real (c : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => hankelH1 ((p.1 : ℂ) + c) (p.2 : ℂ)) (univ ×ˢ Ioi 0) :=
  continuousOn_hankelH1₂.comp
    (((continuous_ofReal.comp continuous_fst).add continuous_const).prodMk
      (continuous_ofReal.comp continuous_snd)).continuousOn
    fun p hp => show (0 : ℝ) < ((p.2 : ℂ)).re by simpa using hp.2

/-- `(ν, x) ↦ H⁽¹⁾_ν′(x)` on `ℝ × (0, ∞)`. -/
theorem continuousOn_deriv_hankelH1_real :
    ContinuousOn (fun p : ℝ × ℝ => deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ)) (univ ×ˢ Ioi 0) := by
  have h0 : ContinuousOn (fun p : ℝ × ℝ => hankelH1 (p.1 : ℂ) (p.2 : ℂ)) (univ ×ˢ Ioi 0) := by
    simpa using continuousOn_hankelH1_real 0
  have h := (((continuous_ofReal.comp continuous_fst).continuousOn.div
    (continuous_ofReal.comp continuous_snd).continuousOn fun p hp => by
      simpa using (ne_of_gt (show (0 : ℝ) < p.2 from hp.2))).mul h0).sub
    (continuousOn_hankelH1_real 1)
  refine h.congr fun p hp => ?_
  exact deriv_hankelH1_rec (p.1 : ℂ) (ofReal_mem_slitPlane_pos hp.2)

/-! ### `θ_ν(x)` -/

/-- `θ_ν′` with `t` clamped below at `δ`: continuous on all of `ℝ²`. -/
noncomputable def besselThetaDδ (δ ν t : ℝ) : ℝ :=
  2 / (π * max t δ * ‖hankelH1 (ν : ℂ) (max t δ : ℝ)‖ ^ 2)

theorem continuous_besselThetaDδ {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => besselThetaDδ δ p.1 p.2 := by
  have hm : Continuous fun p : ℝ × ℝ => max p.2 δ := continuous_snd.max continuous_const
  have hH : Continuous fun p : ℝ × ℝ => hankelH1 (p.1 : ℂ) ((max p.2 δ : ℝ) : ℂ) := by
    have := (continuousOn_hankelH1_real 0).comp_continuous (continuous_fst.prodMk hm)
      fun p => ⟨mem_univ _, lt_of_lt_of_le hδ (le_max_right _ _)⟩
    exact this.congr fun p => by simp
  refine continuous_const.div ((continuous_const.mul hm).mul (hH.norm.pow 2)) fun p => ?_
  have hp : 0 < max p.2 δ := lt_of_lt_of_le hδ (le_max_right _ _)
  have := norm_pos_iff.mpr (hankelH1_ofReal_ne_zero p.1 hp)
  have := Real.pi_pos
  positivity

theorem besselTheta_eq_primitive {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ν : ℝ} (hν : 0 ≤ ν)
    {x : ℝ} (hx : δ ≤ x) :
    besselTheta ν x = besselTheta ν 1 + ∫ t in (1 : ℝ)..x, besselThetaDδ δ ν t := by
  have hsub : ∀ t ∈ uIcc 1 x, δ ≤ t := fun t ht => by
    rcases le_total 1 x with h | h
    · rw [uIcc_of_le h] at ht; linarith [ht.1]
    · rw [uIcc_of_ge h] at ht; linarith [ht.1]
  have hd : ∀ t ∈ uIcc 1 x, HasDerivAt (besselTheta ν) (besselThetaDδ δ ν t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ (hsub t ht)
    have h := hasDerivAt_besselTheta hν ht0
    rw [besselM_eq_norm ν ht0, show besselThetaDδ δ ν t =
      2 / (π * t * ‖hankelH1 (ν : ℂ) (t : ℂ)‖ ^ 2) by
        rw [besselThetaDδ, max_eq_left (hsub t ht)]] at *; assumption
  have hi : IntervalIntegrable (besselThetaDδ δ ν) volume 1 x :=
    ((continuous_besselThetaDδ hδ).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- **DLMF §10.18(i)**: `(ν, x) ↦ θ_ν(x)` is continuous on `[0, ∞) × (0, ∞)`. -/
theorem continuousOn_besselTheta₂ :
    ContinuousOn (fun p : ℝ × ℝ => besselTheta p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  have hp2' : (0 : ℝ) < p.2 := hp2
  set δ := min 1 p.2 / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by have := min_le_left 1 p.2; simp only [δ]; linarith
  have hδp : δ < p.2 := by have := min_le_right 1 p.2; simp only [δ]; linarith
  have hF : ContinuousOn (fun q : ℝ × ℝ => besselTheta q.1 1 + ∫ t in (1 : ℝ)..q.2,
      besselThetaDδ δ q.1 t) (Ici 0 ×ˢ Ioi 0) :=
    (continuousOn_besselTheta_one.comp (continuous_fst.continuousOn
      (s := Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ))) fun q (hq : q ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hq.1).add
      (intervalIntegral.continuous_parametric_primitive_of_continuous
        (f := fun ν t => besselThetaDδ δ ν t) (a₀ := 1)
        (continuous_besselThetaDδ hδ)).continuousOn
  refine (hF p ⟨hp1, hp2⟩).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds (show p.2 ∈ Ioi δ from hδp))]
      with q hq hqδ
    exact besselTheta_eq_primitive hδ hδ1 hq.1 (le_of_lt hqδ)
  · exact besselTheta_eq_primitive hδ hδ1 hp1 hδp.le

/-! ### `φ_ν(x)` -/

/-- `φ_ν(x) − θ_ν(x) = arg(H⁽¹⁾_ν′(x)/H⁽¹⁾_ν(x))` for `ν ≥ 0`, `x > 0`. -/
theorem besselPhiD_sub_eq_arg {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    besselPhiD ν x - besselTheta ν x = arg (deriv (hankelH1 ν) x / hankelH1 ν x) := by
  set w := deriv (hankelH1 ν) x / hankelH1 ν x
  have hw : w ≠ 0 := div_ne_zero (deriv_hankelH1_ofReal_ne_zero ν hx) (hankelH1_ofReal_ne_zero ν hx)
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  have he := cexp_phi_sub_theta hν hx
  have hrep : w = (‖w‖ : ℂ) * cexp (((besselPhiD ν x - besselTheta ν x : ℝ) : ℂ) * I) := by
    have hn' : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [he]
    change w = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ))
    field_simp
  have hmem := besselPhiD_sub_mem hν hx
  rw [hrep, arg_ofReal_mul hn _, Complex.exp_mul_I,
    arg_cos_add_sin_mul_I ⟨by linarith [hmem.1, Real.pi_pos], hmem.2.le⟩]

/-- **DLMF §10.18(i)**: `(ν, x) ↦ φ_ν(x)` is continuous on `[0, ∞) × (0, ∞)`. -/
theorem continuousOn_besselPhiD₂ :
    ContinuousOn (fun p : ℝ × ℝ => besselPhiD p.1 p.2) (Ici 0 ×ˢ Ioi 0) := by
  have hS : Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ univ ×ˢ Ioi (0 : ℝ) := prod_mono (subset_univ _) subset_rfl
  have hw : ContinuousOn (fun p : ℝ × ℝ => deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ) /
      hankelH1 (p.1 : ℂ) (p.2 : ℂ)) (Ici 0 ×ˢ Ioi 0) := by
    have h0 : ContinuousOn (fun p : ℝ × ℝ => hankelH1 (p.1 : ℂ) (p.2 : ℂ)) (univ ×ˢ Ioi 0) := by
      simpa using continuousOn_hankelH1_real 0
    exact (continuousOn_deriv_hankelH1_real.mono hS).div (h0.mono hS) fun p hp =>
      hankelH1_ofReal_ne_zero p.1 hp.2
  have harg : ContinuousOn (fun p : ℝ × ℝ => arg (deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ) /
      hankelH1 (p.1 : ℂ) (p.2 : ℂ))) (Ici 0 ×ˢ Ioi 0) := by
    intro p hp
    refine (continuousAt_arg ?_).comp_continuousWithinAt (hw p hp)
    -- `H′/H` has positive imaginary part
    have hψ := besselPhiD_sub_mem hp.1 hp.2
    have hpos : 0 < arg (deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ) / hankelH1 (p.1 : ℂ) (p.2 : ℂ)) := by
      rw [← besselPhiD_sub_eq_arg hp.1 hp.2]; exact hψ.1
    have hlt : arg (deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ) / hankelH1 (p.1 : ℂ) (p.2 : ℂ)) < π := by
      rw [← besselPhiD_sub_eq_arg hp.1 hp.2]; exact hψ.2
    exact mem_slitPlane_iff_arg.2 ⟨hlt.ne, by
      intro h; rw [h, arg_zero] at hpos; exact lt_irrefl 0 hpos⟩
  refine (continuousOn_besselTheta₂.add harg).congr fun p hp => ?_
  show besselPhiD p.1 p.2 = besselTheta p.1 p.2 +
    arg (deriv (hankelH1 (p.1 : ℂ)) (p.2 : ℂ) / hankelH1 (p.1 : ℂ) (p.2 : ℂ))
  rw [← besselPhiD_sub_eq_arg hp.1 hp.2]
  ring

/-- **DLMF §10.18(i)**: `θ_ν(x)` and `φ_ν(x)` are continuous real functions of `ν ≥ 0` and
`x > 0`. -/
theorem dlmf_10_18_continuous :
    ContinuousOn (fun p : ℝ × ℝ => besselTheta p.1 p.2) (Ici 0 ×ˢ Ioi 0) ∧
      ContinuousOn (fun p : ℝ × ℝ => besselPhiD p.1 p.2) (Ici 0 ×ˢ Ioi 0) :=
  ⟨continuousOn_besselTheta₂, continuousOn_besselPhiD₂⟩

end Azurite.DLMF
