/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18
public import Azurite.Texts.DLMF.Chapter10.Section7

@[expose] public section

/-!
# DLMF §10.18(i): directions of `H⁽¹⁾_ν` and `H⁽¹⁾_ν′` as `x → 0+`

For `ν ≥ 0`, `J_ν(x)/Y_ν(x) → 0` with `Y_ν(x) < 0` near `0`, and `J_ν′(x)/Y_ν′(x) → 0` with
`Y_ν′(x) > 0` near `0` (from §10.7 and the recurrences 10.6.2). Hence
`H⁽¹⁾_ν(x)/M_ν(x) → −i` and `H⁽¹⁾_ν′(x)/N_ν(x) → i`, which fix the branches 10.18.3.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-- If `b > 0` eventually and `a/b → 0`, then `(a + ib)/|a + ib| → i`. -/
theorem tendsto_direction_I {α : Type*} {l : Filter α} {a b : α → ℝ}
    (hb : ∀ᶠ t in l, 0 < b t) (hab : Tendsto (fun t => a t / b t) l (𝓝 0)) :
    Tendsto (fun t => ((a t : ℂ) + (b t : ℂ) * I) / (‖(a t : ℂ) + (b t : ℂ) * I‖ : ℂ)) l
      (𝓝 I) := by
  have hc : Continuous fun r : ℝ => ((r : ℂ) + I) / ((Real.sqrt (r ^ 2 + 1) : ℝ) : ℂ) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun r => ?_
    have : 0 < Real.sqrt (r ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  have h := (hc.tendsto 0).comp hab
  simp only [Function.comp_def, ofReal_zero, zero_add, zero_pow two_ne_zero, Real.sqrt_one,
    ofReal_one, div_one] at h
  refine h.congr' (hb.mono fun t ht => ?_)
  have hn : ‖(a t : ℂ) + (b t : ℂ) * I‖ = b t * Real.sqrt ((a t / b t) ^ 2 + 1) := by
    have e1 : ((a t : ℂ) + (b t : ℂ) * I).re = a t := by simp
    have e2 : ((a t : ℂ) + (b t : ℂ) * I).im = b t := by simp
    have hsq : 0 ≤ (a t / b t) ^ 2 + 1 := by positivity
    rw [Complex.norm_eq_sqrt_sq_add_sq, e1, e2,
      show a t ^ 2 + b t ^ 2 = (b t * Real.sqrt ((a t / b t) ^ 2 + 1)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hsq]; field_simp,
      Real.sqrt_sq (by positivity)]
  simp only
  rw [hn]
  have hbt : (b t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (Real.sqrt ((a t / b t) ^ 2 + 1) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt ((a t / b t) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast this.ne'
  push_cast
  field_simp

/-- If `b < 0` eventually and `a/b → 0`, then `(a + ib)/|a + ib| → −i`. -/
theorem tendsto_direction_neg_I {α : Type*} {l : Filter α} {a b : α → ℝ}
    (hb : ∀ᶠ t in l, b t < 0) (hab : Tendsto (fun t => a t / b t) l (𝓝 0)) :
    Tendsto (fun t => ((a t : ℂ) + (b t : ℂ) * I) / (‖(a t : ℂ) + (b t : ℂ) * I‖ : ℂ)) l
      (𝓝 (-I)) := by
  have h := tendsto_direction_I (a := fun t => -a t) (b := fun t => -b t)
    (hb.mono fun t ht => by linarith) (by simpa [neg_div_neg_eq] using hab)
  have := h.neg
  refine this.congr fun t => ?_
  push_cast
  rw [show -(a t : ℂ) + -(b t : ℂ) * I = -((a t : ℂ) + (b t : ℂ) * I) by ring, norm_neg]
  ring

/-! ### One-sided limits on the positive axis -/

theorem tendsto_ofReal_nhdsGT_nhdsNE :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp))
    ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).mono fun x hx => by
      simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]; exact hx.ne')

theorem half_cpow_ofReal {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    ((1 : ℂ) / 2 * x) ^ (μ : ℂ) = (((x / 2) ^ μ : ℝ) : ℂ) := by
  rw [show (1 : ℂ) / 2 * x = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity)]

theorem eventually_pos_nhdsGT : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin

/-- `J_μ(x)/(x/2)^μ → 1/Γ(μ + 1)` as `x → 0+`. -/
theorem tendsto_besselJ_re_div (μ : ℝ) :
    Tendsto (fun x : ℝ => (besselJ μ x).re / (x / 2) ^ μ) (𝓝[>] 0)
      (𝓝 (Real.Gamma (μ + 1))⁻¹) := by
  have h := (Complex.continuous_re.tendsto _).comp
    ((tendsto_besselJ_mul (μ : ℂ)).comp tendsto_ofReal_nhdsGT_nhdsNE)
  rw [show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, ← ofReal_inv,
    ofReal_re] at h
  refine h.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
  simp only [Function.comp_def]
  rw [half_cpow_ofReal hx, ← ofReal_inv, re_mul_ofReal]
  exact (div_eq_mul_inv _ _).symm

/-- `Y_μ(x)(x/2)^μ → −Γ(μ)/π` as `x → 0+` (`μ > 0`). -/
theorem tendsto_besselY_re_mul {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun x : ℝ => (besselY μ x).re * (x / 2) ^ μ) (𝓝[>] 0) (𝓝 (-Real.Gamma μ / π)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    ((tendsto_besselY_mul_of_re_pos (ν := (μ : ℂ)) (by simpa using hμ)).comp
      tendsto_ofReal_nhdsGT_nhdsNE)
  rw [Complex.Gamma_ofReal, show -((Real.Gamma μ : ℂ)) / (π : ℂ) = ((-Real.Gamma μ / π : ℝ) : ℂ)
    by push_cast; ring, ofReal_re] at h
  refine h.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
  simp only [Function.comp_def]
  rw [half_cpow_ofReal hx, re_mul_ofReal]

/-- `Y₀(x) → −∞` as `x → 0+`. -/
theorem tendsto_besselY_zero_re_atBot :
    Tendsto (fun x : ℝ => (besselY 0 x).re) (𝓝[>] 0) atBot := by
  have hπ : (0 : ℝ) < 2 / π := by positivity
  have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 2 / (π : ℂ) * log z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (tendsto_norm_nhdsNE_zero (E := ℂ)).eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with z (hz : z ≠ 0) hz1
    refine mul_ne_zero (by simp [Real.pi_ne_zero]) fun h0 => ?_
    have := congrArg Complex.re h0
    rw [log_re, zero_re] at this
    exact (Real.log_neg hz1.1 hz1.2).ne this
  have hq := ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp dlmf_10_7_1.2).comp
    tendsto_ofReal_nhdsGT_nhdsNE
  have hq' := (Complex.continuous_re.tendsto _).comp hq
  rw [one_re] at hq'
  have hlog : Tendsto (fun x : ℝ => 2 / π * Real.log x) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot hπ
  have hmul := hq'.pos_mul_atBot one_pos hlog
  refine hmul.congr' ?_
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [eventually_pos_nhdsGT, h1] with x hx hx1
  have hl : Real.log x ≠ 0 := (Real.log_neg hx hx1).ne
  simp only [Function.comp_def, Pi.div_apply]
  rw [show (2 : ℂ) / π * log (x : ℂ) = ((2 / π * Real.log x : ℝ) : ℂ) by
    rw [← ofReal_log hx.le]; push_cast; ring, div_ofReal_re]
  field_simp

theorem tendsto_half_rpow {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun x : ℝ => (x / 2) ^ μ) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ => (x / 2) ^ μ) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr hμ.le)).comp (continuousAt_id.div_const 2)
  have h0 : ((0 : ℝ) / 2) ^ μ = 0 := by rw [zero_div, Real.zero_rpow hμ.ne']
  have ht := h.tendsto
  rw [h0] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- `ν (x/2)^{2ν} → 0` for `ν ≥ 0`. -/
theorem tendsto_mul_half_rpow_sq {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ => ν * ((x / 2) ^ ν) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rcases hν.lt_or_eq with h | h
  · have := ((tendsto_half_rpow h).pow 2).const_mul ν
    simpa using this
  · subst h; simp

theorem half_rpow_pos {x : ℝ} (hx : 0 < x) (μ : ℝ) : 0 < (x / 2) ^ μ :=
  Real.rpow_pos_of_pos (by positivity) μ

/-- For `ν ≥ 0`: `J_ν(x)/Y_ν(x) → 0` and `Y_ν(x) < 0` as `x → 0+`. -/
theorem besselJY_ratio {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ => (besselJ ν x).re / (besselY ν x).re) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν (x : ℂ)).re < 0 := by
  rcases hν.lt_or_eq with hν | hν
  · have hJ := tendsto_besselJ_re_div ν
    have hY := tendsto_besselY_re_mul hν
    have hc : -Real.Gamma ν / π < 0 := by
      have := Real.Gamma_pos_of_pos hν
      have := Real.pi_pos
      rw [neg_div]; exact neg_neg_of_pos (by positivity)
    have hYneg : ∀ᶠ x : ℝ in 𝓝[>] 0, (besselY ν (x : ℂ)).re < 0 := by
      filter_upwards [hY.eventually (gt_mem_nhds hc), eventually_pos_nhdsGT] with x h1 hx
      have hp := half_rpow_pos hx ν
      by_contra h2; push Not at h2
      have := mul_nonneg h2 hp.le
      linarith
    refine ⟨?_, hYneg⟩
    have hlim := ((hJ.div hY hc.ne).mul ((tendsto_half_rpow hν).pow 2))
    rw [zero_pow two_ne_zero, mul_zero] at hlim
    refine hlim.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
    have hp := (half_rpow_pos hx ν).ne'
    simp only [Pi.div_apply]
    field_simp
  · subst hν
    have hJ := tendsto_besselJ_re_div 0
    simp only [Real.rpow_zero, div_one, zero_add, Real.Gamma_one, inv_one] at hJ
    have hY := tendsto_besselY_zero_re_atBot
    push_cast at hJ hY ⊢
    exact ⟨hJ.div_atBot hY, hY.eventually (eventually_lt_atBot 0)⟩

/-- `J_ν′(x) = (ν/x)J_ν(x) − J_{ν+1}(x)`, `Y_ν′(x) = (ν/x)Y_ν(x) − Y_{ν+1}(x)` on the reals. -/
theorem deriv_besselJ_re (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (besselJ ν) x).re = ν / x * (besselJ ν x).re - (besselJ (ν + 1 : ℝ) x).re := by
  rw [besselJ_deriv_add (ν : ℂ) (ofReal_mem_slitPlane_pos hx),
    show (ν : ℂ) / x = ((ν / x : ℝ) : ℂ) by push_cast; rfl, sub_re, re_ofReal_mul]
  push_cast; rfl

theorem deriv_besselY_re (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (deriv (besselY ν) x).re = ν / x * (besselY ν x).re - (besselY (ν + 1 : ℝ) x).re := by
  rw [besselY_deriv_rec (ν : ℂ) (ofReal_mem_slitPlane_pos hx),
    show (ν : ℂ) / x = ((ν / x : ℝ) : ℂ) by push_cast; rfl, sub_re, re_ofReal_mul]
  push_cast; rfl

/-- For `ν ≥ 0`: `J_ν′(x)/Y_ν′(x) → 0` and `Y_ν′(x) > 0` as `x → 0+`. -/
theorem besselJY_deriv_ratio {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (fun x : ℝ => (deriv (besselJ ν) x).re / (deriv (besselY ν) x).re) (𝓝[>] 0)
      (𝓝 0) ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (deriv (besselY ν) (x : ℂ)).re := by
  have hν1 : 0 < ν + 1 := by linarith
  -- `Y′(x)(x/2)^{ν+1} → L > 0`
  obtain ⟨L, hL, hYd⟩ : ∃ L : ℝ, 0 < L ∧ Tendsto (fun x : ℝ =>
      (deriv (besselY ν) x).re * (x / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 L) := by
    have hY1 := tendsto_besselY_re_mul hν1
    have hΓ := Real.Gamma_pos_of_pos hν1
    have hπ := Real.pi_pos
    rcases hν.lt_or_eq with hνp | hν0
    · have hY := tendsto_besselY_re_mul hνp
      refine ⟨Real.Gamma (ν + 1) / (2 * π), by positivity, ?_⟩
      have hlim := (hY.const_mul (ν / 2)).sub hY1
      have e : ν / 2 * (-Real.Gamma ν / π) - -Real.Gamma (ν + 1) / π =
          Real.Gamma (ν + 1) / (2 * π) := by
        rw [Real.Gamma_add_one hνp.ne']; field_simp; ring
      rw [e] at hlim
      refine hlim.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
      simp only
      rw [deriv_besselY_re ν hx, Real.rpow_add (by positivity), Real.rpow_one]
      field_simp
    · subst hν0
      refine ⟨Real.Gamma (0 + 1) / π, by positivity, ?_⟩
      have hlim := hY1.neg
      rw [neg_div, neg_neg] at hlim
      refine hlim.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
      simp only
      rw [deriv_besselY_re 0 hx, zero_div, zero_mul, zero_sub]
      push_cast
      ring
  have hYpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < (deriv (besselY ν) (x : ℂ)).re := by
    filter_upwards [hYd.eventually (lt_mem_nhds hL), eventually_pos_nhdsGT] with x h1 hx
    have hp := half_rpow_pos hx (ν + 1)
    by_contra h2; push Not at h2
    have := mul_nonpos_of_nonpos_of_nonneg h2 hp.le
    linarith
  refine ⟨?_, hYpos⟩
  -- `J′(x)(x/2)^{ν+1} → 0`
  have hJd : Tendsto (fun x : ℝ => (deriv (besselJ ν) x).re * (x / 2) ^ (ν + 1)) (𝓝[>] 0)
      (𝓝 0) := by
    have hJ := tendsto_besselJ_re_div ν
    have hJ1 := tendsto_besselJ_re_div (ν + 1)
    have h1 := (hJ.mul (tendsto_mul_half_rpow_sq hν)).div_const 2
    have h2 := hJ1.mul ((tendsto_half_rpow hν1).pow 2)
    have hlim := h1.sub h2
    rw [mul_zero, zero_div, zero_pow two_ne_zero, mul_zero, sub_zero] at hlim
    refine hlim.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
    have hp := (half_rpow_pos hx ν).ne'
    have hp1 := (half_rpow_pos hx (ν + 1)).ne'
    simp only
    rw [deriv_besselJ_re ν hx]
    rw [Real.rpow_add (by positivity), Real.rpow_one] at hp1 ⊢
    field_simp
  have hlim := hJd.div hYd hL.ne'
  rw [zero_div] at hlim
  refine hlim.congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
  have hp := (half_rpow_pos hx (ν + 1)).ne'
  simp only [Pi.div_apply]
  field_simp

/-! ### The phases `θ_ν`, `φ_ν` -/

/-- DLMF's phase `θ_ν(x)` (10.18.1, 10.18.3): `−π/2 + ∫₀ˣ 2/(πtM_ν(t)²) dt`. -/
noncomputable def besselTheta (ν x : ℝ) : ℝ :=
  -(π / 2) + ∫ t in Ioc 0 x, 2 / (π * t * besselM ν t ^ 2)

/-- DLMF's phase `φ_ν(x)` (10.18.2, 10.18.3): `π/2 + ∫₀ˣ 2(t² − ν²)/(πt³N_ν(t)²) dt`. -/
noncomputable def besselPhiD (ν x : ℝ) : ℝ :=
  π / 2 + ∫ t in Ioc 0 x, 2 * (t ^ 2 - ν ^ 2) / (π * t ^ 3 * besselN ν t ^ 2)

theorem hankelH1_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    hankelH1 ν x = ((besselJ ν x).re : ℂ) + ((besselY ν x).re : ℂ) * I := by
  apply Complex.ext <;> simp [hankelH1_ofReal_re ν hx, hankelH1_ofReal_im ν hx]

theorem deriv_hankelH1_ofReal_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1 ν) x =
      ((deriv (besselJ ν) x).re : ℂ) + ((deriv (besselY ν) x).re : ℂ) * I := by
  apply Complex.ext <;> simp [deriv_hankelH1_ofReal_re ν hx, deriv_hankelH1_ofReal_im ν hx]

theorem continuousOn_hankelH1_ofReal (ν : ℝ) :
    ContinuousOn (fun t : ℝ => hankelH1 ν t) (Ioi 0) := fun _ hx =>
  (hasDerivAt_hankelH1_ofReal ν hx).continuousAt.continuousWithinAt

theorem continuousOn_deriv_hankelH1_ofReal (ν : ℝ) :
    ContinuousOn (fun t : ℝ => deriv (hankelH1 ν) t) (Ioi 0) := fun _ hx =>
  (hasDerivAt_deriv_hankelH1_ofReal ν hx).continuousAt.continuousWithinAt

theorem continuousOn_besselM (ν : ℝ) : ContinuousOn (besselM ν) (Ioi 0) :=
  ((continuousOn_hankelH1_ofReal ν).norm).congr fun _ hx => besselM_eq_norm ν hx

theorem continuousOn_besselN (ν : ℝ) : ContinuousOn (besselN ν) (Ioi 0) :=
  ((continuousOn_deriv_hankelH1_ofReal ν).norm).congr fun _ hx => besselN_eq_norm ν hx

theorem cexp_ofReal_neg_pi_div_two_mul_I : cexp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
  rw [Complex.exp_mul_I]; push_cast
  rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

theorem cexp_ofReal_pi_div_two_mul_I : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I]; push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

/-- The polar lift of `H⁽¹⁾_ν` on `(0, ∞)`. -/
theorem besselTheta_lift {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ x, 0 < x → IntegrableOn (fun t => 2 / (π * t * besselM ν t ^ 2)) (Ioc 0 x)) ∧
      ∀ x : ℝ, 0 < x → hankelH1 ν x = (besselM ν x : ℂ) * cexp (besselTheta ν x * I) := by
  have hω : ∀ x, 0 < x → 2 / (π * x * besselM ν x ^ 2) =
      (conj (hankelH1 ν x) * deriv (hankelH1 ν) x).im / ‖hankelH1 ν x‖ ^ 2 := fun x hx => by
    rw [im_conj_hankelH1_mul_deriv ν hx, ← besselM_eq_norm ν hx]
    field_simp
  have hωc : ContinuousOn (fun t => 2 / (π * t * besselM ν t ^ 2)) (Ioi 0) := by
    refine continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_besselM ν).pow 2)) fun x hx => ?_
    have := besselM_pos ν hx
    have hx' : (0 : ℝ) < x := hx
    positivity
  have hlim : Tendsto (fun x : ℝ => hankelH1 ν x / (‖hankelH1 ν x‖ : ℂ)) (𝓝[>] 0)
      (𝓝 (cexp (((-(π / 2) : ℝ) : ℂ) * I))) := by
    rw [cexp_ofReal_neg_pi_div_two_mul_I]
    obtain ⟨hr, hneg⟩ := besselJY_ratio hν
    refine (tendsto_direction_neg_I hneg hr).congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
    dsimp only; rw [hankelH1_ofReal_eq ν hx]
  obtain ⟨hint, hrep⟩ := polar_lift (h := fun t : ℝ => hankelH1 ν t)
    (h' := fun t : ℝ => deriv (hankelH1 ν) t) (fun x hx => hasDerivAt_hankelH1_ofReal ν hx)
    (fun x hx => hankelH1_ofReal_ne_zero ν hx) hω hωc
    ⟨1, one_pos, Or.inl fun x hx => by have := hx.1; positivity⟩ hlim
  refine ⟨hint, fun x hx => ?_⟩
  rw [besselM_eq_norm ν hx, besselTheta, ofReal_add]
  exact hrep x hx

/-- The polar lift of `H⁽¹⁾_ν′` on `(0, ∞)`. -/
theorem besselPhiD_lift {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ x, 0 < x →
      IntegrableOn (fun t => 2 * (t ^ 2 - ν ^ 2) / (π * t ^ 3 * besselN ν t ^ 2)) (Ioc 0 x)) ∧
      ∀ x : ℝ, 0 < x → deriv (hankelH1 ν) x = (besselN ν x : ℂ) * cexp (besselPhiD ν x * I) := by
  have hω : ∀ x, 0 < x → 2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3 * besselN ν x ^ 2) =
      (conj (deriv (hankelH1 ν) x) * -(1 / (x : ℂ) * deriv (hankelH1 ν) x +
        (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) * hankelH1 ν x)).im / ‖deriv (hankelH1 ν) x‖ ^ 2 :=
    fun x hx => by
      rw [im_conj_deriv_mul_deriv2 ν hx, ← besselN_eq_norm ν hx]
      field_simp
  have hωc : ContinuousOn (fun t => 2 * (t ^ 2 - ν ^ 2) / (π * t ^ 3 * besselN ν t ^ 2))
      (Ioi 0) := by
    refine ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const))).div
      ((continuousOn_const.mul (continuousOn_id.pow 3)).mul ((continuousOn_besselN ν).pow 2))
      fun x hx => ?_
    have := besselN_pos ν hx
    have hx' : (0 : ℝ) < x := hx
    positivity
  have hsign : ∃ η > 0, (∀ x ∈ Ioo 0 η, 0 ≤ 2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3 * besselN ν x ^ 2)) ∨
      (∀ x ∈ Ioo 0 η, 2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3 * besselN ν x ^ 2) ≤ 0) := by
    rcases hν.lt_or_eq with hνp | hν0
    · refine ⟨ν, hνp, Or.inr fun x hx => ?_⟩
      have h1 : x ^ 2 - ν ^ 2 ≤ 0 := by nlinarith [hx.1, hx.2]
      have := hx.1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · refine ⟨1, one_pos, Or.inl fun x hx => ?_⟩
      subst hν0
      have := hx.1
      exact div_nonneg (by nlinarith) (by positivity)
  have hlim : Tendsto (fun x : ℝ => deriv (hankelH1 ν) x / (‖deriv (hankelH1 ν) x‖ : ℂ))
      (𝓝[>] 0) (𝓝 (cexp (((π / 2 : ℝ) : ℂ) * I))) := by
    rw [cexp_ofReal_pi_div_two_mul_I]
    obtain ⟨hr, hpos⟩ := besselJY_deriv_ratio hν
    refine (tendsto_direction_I hpos hr).congr' (eventually_pos_nhdsGT.mono fun x hx => ?_)
    dsimp only; rw [deriv_hankelH1_ofReal_eq ν hx]
  obtain ⟨hint, hrep⟩ := polar_lift (h := fun t : ℝ => deriv (hankelH1 ν) t)
    (h' := fun t : ℝ => -(1 / (t : ℂ) * deriv (hankelH1 ν) t +
      (1 - (ν : ℂ) ^ 2 / (t : ℂ) ^ 2) * hankelH1 ν t))
    (fun x hx => hasDerivAt_deriv_hankelH1_ofReal ν hx)
    (fun x hx => deriv_hankelH1_ofReal_ne_zero ν hx) hω hωc hsign hlim
  refine ⟨hint, fun x hx => ?_⟩
  rw [besselN_eq_norm ν hx, besselPhiD, ofReal_add]
  exact hrep x hx

/-! ### 10.18.1–10.18.8 -/

theorem tendsto_setIntegral_Ioc_zero {ω : ℝ → ℝ} (hint : IntegrableOn ω (Ioc 0 1)) :
    Tendsto (fun x => ∫ t in Ioc 0 x, ω t) (𝓝[>] 0) (𝓝 0) := by
  have hii : IntervalIntegrable ω volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint
  have hc := intervalIntegral.continuousOn_primitive_interval' hii
    (show (0 : ℝ) ∈ uIcc 0 1 from left_mem_uIcc) 0 left_mem_uIcc
  have hct := hc.tendsto
  simp only [intervalIntegral.integral_same] at hct
  have hmem : uIcc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [uIcc_of_le zero_le_one]
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, one_pos, Ioo_subset_Icc_self⟩
  exact (hct.mono_left (nhdsWithin_le_of_mem hmem)).congr'
    (eventually_pos_nhdsGT.mono fun x hx => intervalIntegral.integral_of_le hx.le)

theorem hasDerivAt_setIntegral_Ioc_zero {ω : ℝ → ℝ} (hωc : ContinuousOn ω (Ioi 0))
    (hint : ∀ x, 0 < x → IntegrableOn ω (Ioc 0 x)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in Ioc 0 y, ω t) (ω x) x := by
  have hii : IntervalIntegrable ω volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (hint x hx)
  have h := intervalIntegral.integral_hasDerivAt_right hii
    (hωc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hωc.continuousAt (isOpen_Ioi.mem_nhds hx))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)] with y (hy : 0 < y)
  exact (intervalIntegral.integral_of_le (f := ω) (μ := volume) hy.le).symm

section phase

variable {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x)
include hν hx

/-- **DLMF 10.18.1**: `M_ν(x) e^{iθ_ν(x)} = H⁽¹⁾_ν(x)` (`ν ≥ 0`, `x > 0`). -/
theorem dlmf_10_18_1 : (besselM ν x : ℂ) * cexp (besselTheta ν x * I) = hankelH1 ν x :=
  ((besselTheta_lift hν).2 x hx).symm

/-- **DLMF 10.18.2**: `N_ν(x) e^{iφ_ν(x)} = H⁽¹⁾_ν′(x)`. -/
theorem dlmf_10_18_2 : (besselN ν x : ℂ) * cexp (besselPhiD ν x * I) = deriv (hankelH1 ν) x :=
  ((besselPhiD_lift hν).2 x hx).symm

/-- **DLMF 10.18.4**: `J_ν(x) = M_ν(x) cos θ_ν(x)`, `Y_ν(x) = M_ν(x) sin θ_ν(x)`. -/
theorem dlmf_10_18_4 :
    besselJ ν x = ((besselM ν x * Real.cos (besselTheta ν x) : ℝ) : ℂ) ∧
      besselY ν x = ((besselM ν x * Real.sin (besselTheta ν x) : ℝ) : ℂ) := by
  have h := dlmf_10_18_1 hν hx
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hankelH1_ofReal_re ν hx] at hre
  rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hankelH1_ofReal_im ν hx] at him
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · rw [ofReal_re, hre]
  · rw [ofReal_im, besselJ_ofReal_im ν hx]
  · rw [ofReal_re, him]
  · rw [ofReal_im, besselY_ofReal_im ν hx]

/-- **DLMF 10.18.5**: `J_ν′(x) = N_ν(x) cos φ_ν(x)`, `Y_ν′(x) = N_ν(x) sin φ_ν(x)`. -/
theorem dlmf_10_18_5 :
    deriv (besselJ ν) x = ((besselN ν x * Real.cos (besselPhiD ν x) : ℝ) : ℂ) ∧
      deriv (besselY ν) x = ((besselN ν x * Real.sin (besselPhiD ν x) : ℝ) : ℂ) := by
  have h := dlmf_10_18_2 hν hx
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [re_ofReal_mul, Complex.exp_ofReal_mul_I_re, deriv_hankelH1_ofReal_re ν hx] at hre
  rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im, deriv_hankelH1_ofReal_im ν hx] at him
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · rw [ofReal_re, hre]
  · rw [ofReal_im, deriv_besselJ_ofReal_im ν hx]
  · rw [ofReal_re, him]
  · rw [ofReal_im, deriv_besselY_ofReal_im ν hx]

/-- **DLMF 10.18.8**, first part: `θ_ν′(x) = 2/(πxM_ν(x)²)`. -/
theorem hasDerivAt_besselTheta :
    HasDerivAt (besselTheta ν) (2 / (π * x * besselM ν x ^ 2)) x := by
  have hωc : ContinuousOn (fun t => 2 / (π * t * besselM ν t ^ 2)) (Ioi 0) := by
    refine continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_besselM ν).pow 2)) fun y hy => ?_
    have := besselM_pos ν hy
    have hy' : (0 : ℝ) < y := hy
    positivity
  exact (hasDerivAt_setIntegral_Ioc_zero hωc (besselTheta_lift hν).1 hx).const_add _

/-- **DLMF 10.18.8**, second part: `φ_ν′(x) = 2(x² − ν²)/(πx³N_ν(x)²)`. -/
theorem hasDerivAt_besselPhiD :
    HasDerivAt (besselPhiD ν) (2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3 * besselN ν x ^ 2)) x := by
  have hωc : ContinuousOn (fun t => 2 * (t ^ 2 - ν ^ 2) / (π * t ^ 3 * besselN ν t ^ 2))
      (Ioi 0) := by
    refine ((continuousOn_const.mul ((continuousOn_id.pow 2).sub continuousOn_const))).div
      ((continuousOn_const.mul (continuousOn_id.pow 3)).mul ((continuousOn_besselN ν).pow 2))
      fun y hy => ?_
    have := besselN_pos ν hy
    have hy' : (0 : ℝ) < y := hy
    positivity
  exact (hasDerivAt_setIntegral_Ioc_zero hωc (besselPhiD_lift hν).1 hx).const_add _

/-- **DLMF 10.18.8**: `M_ν² θ_ν′ = 2/(πx)`, `N_ν² φ_ν′ = 2(x² − ν²)/(πx³)`. -/
theorem dlmf_10_18_8 :
    besselM ν x ^ 2 * deriv (besselTheta ν) x = 2 / (π * x) ∧
      besselN ν x ^ 2 * deriv (besselPhiD ν) x = 2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3) := by
  have hM := (besselM_pos ν hx).ne'
  have hN := (besselN_pos ν hx).ne'
  rw [(hasDerivAt_besselTheta hν hx).deriv, (hasDerivAt_besselPhiD hν hx).deriv]
  constructor <;> field_simp

end phase

/-- **DLMF 10.18.3**: `θ_ν(x) → −π/2`, `φ_ν(x) → π/2` as `x → 0+` (`ν ≥ 0`). -/
theorem dlmf_10_18_3 {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (besselTheta ν) (𝓝[>] 0) (𝓝 (-(π / 2))) ∧
      Tendsto (besselPhiD ν) (𝓝[>] 0) (𝓝 (π / 2)) := by
  constructor
  · have h := (tendsto_setIntegral_Ioc_zero ((besselTheta_lift hν).1 1 one_pos)).const_add
      (-(π / 2))
    rw [add_zero] at h
    exact h
  · have h := (tendsto_setIntegral_Ioc_zero ((besselPhiD_lift hν).1 1 one_pos)).const_add
      (π / 2)
    rw [add_zero] at h
    exact h

/-- **DLMF 10.18.6**: `M_ν = (J_ν² + Y_ν²)^{1/2}`, `N_ν = (J_ν′² + Y_ν′²)^{1/2}`. -/
theorem dlmf_10_18_6 (ν x : ℝ) :
    besselM ν x = Real.sqrt ((besselJ ν x).re ^ 2 + (besselY ν x).re ^ 2) ∧
      besselN ν x = Real.sqrt ((deriv (besselJ ν) x).re ^ 2 + (deriv (besselY ν) x).re ^ 2) :=
  ⟨rfl, rfl⟩

/-- **DLMF 10.18.7**: `θ_ν(x) = Arctan(Y_ν(x)/J_ν(x))` (some branch) where `J_ν(x) ≠ 0`. -/
theorem dlmf_10_18_7 {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    ((besselJ ν x).re ≠ 0 → ∃ k : ℤ,
      besselTheta ν x = Real.arctan ((besselY ν x).re / (besselJ ν x).re) + k * π) ∧
    ((deriv (besselJ ν) x).re ≠ 0 → ∃ k : ℤ,
      besselPhiD ν x =
        Real.arctan ((deriv (besselY ν) x).re / (deriv (besselJ ν) x).re) + k * π) := by
  have key : ∀ {m θ a b : ℝ}, 0 < m → a = m * Real.cos θ → b = m * Real.sin θ → a ≠ 0 →
      ∃ k : ℤ, θ = Real.arctan (b / a) + k * π := by
    intro m θ a b hm ha hb ha0
    set φ := Real.arctan (b / a)
    have hc : Real.cos θ ≠ 0 := fun h => ha0 (by rw [ha, h, mul_zero])
    have ht : Real.tan φ = b / a := Real.tan_arctan _
    have hcφ : 0 < Real.cos φ := Real.cos_arctan_pos _
    have hs : Real.sin (θ - φ) = 0 := by
      rw [Real.sin_sub]
      have : Real.sin φ = b / a * Real.cos φ := by
        rw [← ht, Real.tan_eq_sin_div_cos]; field_simp
      rw [this, ha, hb]
      field_simp
      ring
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    exact ⟨k, by linarith⟩
  have h4 := dlmf_10_18_4 hν hx
  have h5 := dlmf_10_18_5 hν hx
  refine ⟨fun hJ => key (besselM_pos ν hx) ?_ ?_ hJ, fun hJ => key (besselN_pos ν hx) ?_ ?_ hJ⟩
  · rw [h4.1, ofReal_re]
  · rw [h4.2, ofReal_re]
  · rw [h5.1, ofReal_re]
  · rw [h5.2, ofReal_re]

end Azurite.DLMF
