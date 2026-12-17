/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Plemelj

@[expose] public section

/-!
# DLMF §9.10(vii): the principal-value representation of `Bi` (9.10.19)

By 9.2.10 and `Ai(z̄) = conj Ai(z)`, `Bi(x) = 2ℜ(e^{πi/6} Ai(x e^{2πi/3}))`. For `π/3 < θ < 2π/3`,
9.10.18 at `z = x e^{iθ}` reads `Ai(z) = c(θ) ∫₀^∞ f(t)/(D(t) + η(θ)) dt` with
`f(t) = t^{−3/4} e^{−(2/3)t^{3/2}} Ai(t)`, `D(t) = t^{3/2} − x^{3/2}`, `η(θ) = x^{3/2}(1 + e^{3iθ/2})`.
As `θ → 2π/3⁻`, `η(θ) → 0` inside the cone `|ℜη| ≤ ℑη`, and the Sokhotski–Plemelj limit
(`plemelj_tendsto`) gives `⨍ f/D − kπi`; `e^{πi/6} c(2π/3) = −3x^{5/4}e^{ξ}/(4π)` is real, so the
imaginary part drops out of `2ℜ(·)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `f(t) = t^{−3/4} e^{−(2/3)t^{3/2}} Ai(t)`. -/
noncomputable def airyStf (t : ℝ) : ℝ :=
  t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) * Airy.Ai t

/-- `D(t) = t^{3/2} − x^{3/2}`. -/
noncomputable def airyStD (x t : ℝ) : ℝ := t ^ (3 / 2 : ℝ) - x ^ (3 / 2 : ℝ)

/-- `D′(t) = (3/2) t^{1/2}`. -/
noncomputable def airyStD' (t : ℝ) : ℝ := 3 / 2 * t ^ (1 / 2 : ℝ)

theorem continuousOn_airyStf : ContinuousOn airyStf (Ioi 0) := by
  intro t ht
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
  refine ContinuousAt.continuousWithinAt ?_
  unfold airyStf
  have h1 : ContinuousAt (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) t := Real.continuousAt_rpow_const _ _ (Or.inl ht0)
  have h2 : ContinuousAt (fun t : ℝ => t ^ (3 / 2 : ℝ)) t := Real.continuousAt_rpow_const _ _ (Or.inl ht0)
  have h3 : ContinuousAt Airy.Ai t := (Airy.hasDerivAt_Ai t).continuousAt
  exact (h1.mul (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h2).neg)).mul h3

theorem integrableOn_airyStf : IntegrableOn airyStf (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(3 / 4)) (p := 3 / 2) (b := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)).const_mul Airy.c₁
  refine hi.mono' (continuousOn_airyStf.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  have hA := airyAi_le_c₁ ht.le
  have hA0 := airyAi_nonneg' ht.le
  have hr := Real.rpow_nonneg ht.le (-(3 / 4) : ℝ)
  rw [Real.norm_eq_abs, airyStf, abs_mul, abs_mul, abs_of_nonneg hr,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hA0]
  have : Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) = Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) := by ring_nf
  rw [this]
  calc t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Airy.Ai t
      ≤ t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3) * t ^ (3 / 2 : ℝ)) * Airy.c₁ := by gcongr
    _ = _ := by ring

theorem contDiff_airyAi_real : ContDiff ℝ 1 Airy.Ai := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (Airy.hasDerivAt_Ai t).differentiableAt, ?_⟩
  rw [show deriv Airy.Ai = Airy.AiD from funext fun t => (Airy.hasDerivAt_Ai t).deriv]
  exact continuous_airyAiD_real

theorem contDiffAt_airyStf {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 airyStf x := by
  unfold airyStf
  have h1 : ContDiffAt ℝ 1 (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  have h2 : ContDiffAt ℝ 1 (fun t : ℝ => t ^ (3 / 2 : ℝ)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  have h3 : ContDiffAt ℝ 1 (fun t : ℝ => Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ)))) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul h2).neg
  exact (h1.mul h3).mul contDiff_airyAi_real.contDiffAt

theorem contDiffAt_airyStD' {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 airyStD' x := by
  unfold airyStD'
  exact contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')

theorem hasDerivAt_airyStD (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (airyStD x) (airyStD' t) t := by
  have := (Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl ht.ne')).sub_const (x ^ (3 / 2 : ℝ))
  refine this.congr_deriv ?_
  rw [airyStD']; norm_num

theorem strictMonoOn_airyStD (x : ℝ) : StrictMonoOn (airyStD x) (Ioi 0) := fun s hs t _ hst => by
  unfold airyStD
  have := Real.rpow_lt_rpow (le_of_lt hs) hst (by norm_num : (0 : ℝ) < 3 / 2)
  linarith

theorem continuousOn_airyStD (x : ℝ) : ContinuousOn (airyStD x) (Ioi 0) := fun _ ht =>
  (hasDerivAt_airyStD x ht).continuousAt.continuousWithinAt

theorem airyStD'_pos {t : ℝ} (ht : 0 < t) : 0 < airyStD' t := by
  unfold airyStD'; have := Real.rpow_pos_of_pos ht (1 / 2 : ℝ); positivity

/-- The local data for the Plemelj lemma at `x`. -/
theorem airyStf_plemelj_data {x : ℝ} (hx : 0 < x) : ∃ a L m : ℝ, 0 < a ∧ a < x ∧ 0 < m ∧
    (∀ t ∈ Icc (x - a) (x + a), m * |t - x| ≤ |airyStD x t|) ∧
    (∀ t ∈ Icc (x - a) (x + a),
      |airyStf t - airyStf x / airyStD' x * airyStD' t| ≤ L * |t - x|) := by
  set k := airyStf x / airyStD' x
  have hg : ContDiffAt ℝ 1 (fun t => airyStf t - k * airyStD' t) x :=
    (contDiffAt_airyStf hx).sub (contDiffAt_const.mul (contDiffAt_airyStD' hx))
  obtain ⟨K, U, hU, hlip⟩ := hg.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  set a := min (r / 2) (x / 2)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hax : a ≤ x / 2 := min_le_right _ _
  have har : a < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hwin : ∀ t ∈ Icc (x - a) (x + a), t ∈ U := fun t ht => by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  set m := 3 / 2 * (x / 2) ^ (1 / 2 : ℝ) with hmdef
  have hm : 0 < m := by have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x / 2) (1 / 2 : ℝ); positivity
  refine ⟨a, K, m, ha, by linarith, hm, fun t ht => ?_, fun t ht => ?_⟩
  · -- `D − m·id` is monotone on the window
    have hpos : ∀ s ∈ Icc (x - a) (x + a), 0 < s := fun s hs => by linarith [hs.1]
    have hD'ge : ∀ s ∈ Icc (x - a) (x + a), m ≤ airyStD' s := fun s hs => by
      unfold airyStD'
      have : (x / 2) ^ (1 / 2 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith [hs.1]) (by norm_num)
      rw [hmdef]; linarith
    have hmono : MonotoneOn (fun s => airyStD x s - m * s) (Icc (x - a) (x + a)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => airyStD' s - m) (convex_Icc _ _)
        (fun s hs => ((hasDerivAt_airyStD x (hpos s hs)).sub
          ((hasDerivAt_id s).const_mul m)).continuousAt.continuousWithinAt)
        (fun s hs => ?_) (fun s hs => ?_)
      · rw [interior_Icc] at hs
        have h' : HasDerivAt (fun s => airyStD x s - m * s) (airyStD' s - m * 1) s :=
          (hasDerivAt_airyStD x (hpos s (Ioo_subset_Icc_self hs))).sub ((hasDerivAt_id s).const_mul m)
        rw [mul_one] at h'
        exact h'.hasDerivWithinAt
      · rw [interior_Icc] at hs; have := hD'ge s (Ioo_subset_Icc_self hs); linarith
    have hxw : x ∈ Icc (x - a) (x + a) := ⟨by linarith, by linarith⟩
    have hDx : airyStD x x = 0 := by simp [airyStD]
    rcases le_total x t with h | h
    · have := hmono hxw ht h
      simp only [hDx] at this
      have := mul_nonneg hm.le (sub_nonneg.2 h)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have := hmono ht hxw h
      simp only [hDx] at this
      have := mul_nonneg hm.le (sub_nonneg.2 h)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have hxw : x ∈ Icc (x - a) (x + a) := ⟨by linarith, by linarith⟩
    have h := hlip.dist_le_mul t (hwin t ht) x (hwin x hxw)
    have hgx : airyStf x - k * airyStD' x = 0 := by
      simp only [k]; field_simp [(airyStD'_pos hx).ne']; ring
    rw [Real.dist_eq, Real.dist_eq, hgx, sub_zero] at h
    exact h

/-! ### The rotated points `x e^{iθ}` -/

theorem log_ofReal_mul_cexp {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-π) π) :
    log ((x : ℂ) * cexp (θ * I)) = (Real.log x : ℂ) + θ * I := by
  rw [log_ofReal_mul hx (Complex.exp_ne_zero _), Complex.log_exp]
  · simp; linarith [hθ.1]
  · simp; linarith [hθ.2]

theorem cpow_ofReal_mul_cexp {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-π) π) (r : ℝ) :
    ((x : ℂ) * cexp (θ * I)) ^ (r : ℂ) = ((x ^ r : ℝ) : ℂ) * cexp ((r * θ : ℝ) * I) := by
  have h0 : (x : ℂ) * cexp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
  rw [cpow_def_of_ne_zero h0, log_ofReal_mul_cexp hx hθ, Real.rpow_def_of_pos hx, ofReal_exp,
    ← Complex.exp_add]
  congr 1; push_cast; ring

theorem arg_ofReal_mul_cexp {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-π) π) :
    arg ((x : ℂ) * cexp (θ * I)) = θ := by
  rw [← log_im, log_ofReal_mul_cexp hx hθ]; simp

theorem one_add_cos_le_sin {φ : ℝ} (h1 : π / 2 ≤ φ) (h2 : φ ≤ π) : 1 + Real.cos φ ≤ Real.sin φ := by
  have hc : Real.cos φ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  have hc1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h2
  have hsq := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_nonneg (Real.sin φ - (1 + Real.cos φ))]

/-- `η(θ) = x^{3/2}(1 + e^{3iθ/2})`. -/
noncomputable def airyStEta (x θ : ℝ) : ℂ := ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * (1 + cexp ((3 / 2 * θ : ℝ) * I))

theorem tendsto_airyStEta {x : ℝ} (hx : 0 < x) :
    Tendsto (airyStEta x) (𝓝[<] (2 * π / 3)) (𝓝[plemeljCone] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous (airyStEta x) := by unfold airyStEta; fun_prop
    have := (hc.tendsto (2 * π / 3)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π / 3)))
    convert this using 2
    rw [airyStEta, show (3 / 2 * (2 * π / 3) : ℝ) = π by ring, Complex.exp_pi_mul_I]; ring
  · filter_upwards [Ioo_mem_nhdsLT (show π / 3 < 2 * π / 3 by linarith [Real.pi_pos])] with θ hθ
    have hX : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    have h1 : π / 2 < 3 / 2 * θ := by linarith [hθ.1]
    have h2 : 3 / 2 * θ < π := by linarith [hθ.2]
    have hs : 0 < Real.sin (3 / 2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h2
    have hcs := one_add_cos_le_sin h1.le h2.le
    have hc1 : 0 ≤ 1 + Real.cos (3 / 2 * θ) := by linarith [Real.neg_one_le_cos (3 / 2 * θ)]
    refine ⟨?_, ?_⟩
    · simp only [airyStEta, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, one_im,
        Complex.exp_ofReal_mul_I_im, zero_add]
      positivity
    · simp only [airyStEta, mul_im, mul_re, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, one_im,
        add_re, one_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_add, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hcs hX.le

/-- The denominator of 9.10.18 at `x e^{iθ}` is `D(t) + η(θ)`. -/
theorem airySt_denom {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo (-π) π) (t : ℝ) :
    ((x : ℂ) * cexp (θ * I)) ^ (3 / 2 : ℂ) + ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      (airyStD x t : ℂ) + airyStEta x θ := by
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, cpow_ofReal_mul_cexp hx hθ, airyStD,
    airyStEta]
  push_cast; ring

/-- `Bi(x) = 2ℜ(e^{πi/6} Ai(x e^{2πi/3}))` for real `x` (9.2.10). -/
theorem airyBi_eq_two_re (x : ℝ) :
    Airy.Bi x = 2 * (cexp (π * I / 6) * airyAi ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I))).re := by
  have h := dlmf_9_2_10 (x : ℂ)
  have e1 : (((2 * π / 3 : ℝ) : ℂ) * I) = 2 * π * I / 3 := by push_cast; ring
  have hc1 : conj (cexp (π * I / 6)) = cexp (-(π * I / 6)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_div₀, map_ofNat]; ring
  have hc2 : conj ((x : ℂ) * cexp (2 * π * I / 3)) = (x : ℂ) * cexp (-(2 * π * I / 3)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [map_div₀, map_ofNat]; ring
  rw [e1]
  have hw : airyBi (x : ℂ) = conj (cexp (π * I / 6) * airyAi ((x : ℂ) * cexp (2 * π * I / 3))) +
      cexp (π * I / 6) * airyAi ((x : ℂ) * cexp (2 * π * I / 3)) := by
    rw [h, map_mul, hc1, ← airyAi_conj, hc2]
  rw [add_comm, Complex.add_conj, airyBi_ofReal] at hw
  exact_mod_cast hw

/-- **DLMF 9.10.19**: for `x > 0`, the principal value
`⨍₀^∞ t^{−3/4} e^{−(2/3)t^{3/2}} Ai(t)/(x^{3/2} − t^{3/2}) dt` exists and
`Bi(x) = (3x^{5/4} e^{(2/3)x^{3/2}}/(2π)) ⨍₀^∞ t^{−3/4} e^{−(2/3)t^{3/2}} Ai(t)/(x^{3/2} − t^{3/2}) dt`. -/
theorem dlmf_9_10_19 {x : ℝ} (hx : 0 < x) : ∃ P : ℝ,
    Tendsto (fun ε => (∫ t in (0 : ℝ)..(x - ε), t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) *
        Airy.Ai t / (x ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ))) +
      ∫ t in Ioi (x + ε), t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) *
        Airy.Ai t / (x ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ))) (𝓝[>] 0) (𝓝 P) ∧
    Airy.Bi x = 3 * x ^ (5 / 4 : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) / (2 * π) * P := by
  obtain ⟨a, L, m, ha, hax, hm, hDm, hg⟩ := airyStf_plemelj_data hx
  set k := airyStf x / airyStD' x with hk
  have hfi := integrableOn_airyStf
  have hfc := continuousOn_airyStf
  have hDc := continuousOn_airyStD x
  have hDmono := strictMonoOn_airyStD x
  have hDx : airyStD x x = 0 := by simp [airyStD]
  have hDd : ∀ t ∈ Icc (x - a) (x + a), HasDerivAt (airyStD x) (airyStD' t) t := fun t ht =>
    hasDerivAt_airyStD x (by linarith [ht.1])
  have hD'c : ContinuousOn airyStD' (Icc (x - a) (x + a)) := fun t ht => by
    unfold airyStD'
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
      (Or.inl (by linarith [ht.1] : t ≠ 0)))).continuousWithinAt
  have hD'x := airyStD'_pos hx
  have hPV := plemelj_pv hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg hD'x
  have hPl := plemelj_tendsto hx ha hax hfi hfc hDc hDmono hDx hDd hD'c hm hDm hg
  set P := plemeljP airyStf (airyStD x) airyStD' x a k with hP
  refine ⟨-P, ?_, ?_⟩
  · refine hPV.neg.congr fun ε => ?_
    have e : ∀ t : ℝ, t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) * Airy.Ai t /
        (x ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ)) = -(airyStf t / airyStD x t) := fun t => by
      have : x ^ (3 / 2 : ℝ) - t ^ (3 / 2 : ℝ) = -(t ^ (3 / 2 : ℝ) - x ^ (3 / 2 : ℝ)) := by ring
      rw [airyStf, airyStD, this, div_neg]
    simp only [e, intervalIntegral.integral_neg, integral_neg, neg_add]
  · -- the limit `θ → 2π/3⁻`
    set g : ℝ → ℂ := fun θ => cexp (π * I / 6) * airyAi ((x : ℂ) * cexp ((θ : ℂ) * I)) with hgdef
    set C : ℝ → ℂ := fun θ => cexp (π * I / 6) * (3 * ((x ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
      cexp (((5 / 4 * θ : ℝ) : ℂ) * I) *
        cexp (-(2 / 3 * (((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * cexp (((3 / 2 * θ : ℝ) : ℂ) * I)))) /
          (4 * π)) with hCdef
    set J : ℂ → ℂ := fun η => ∫ t in Ioi (0 : ℝ), (airyStf t : ℂ) / ((airyStD x t : ℂ) + η) with hJdef
    have hg : Tendsto g (𝓝[<] (2 * π / 3)) (𝓝 (g (2 * π / 3))) := by
      have : Continuous g := by
        simp only [hgdef]
        exact continuous_const.mul (differentiable_airyAi.continuous.comp (by fun_prop))
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    have hC : Tendsto C (𝓝[<] (2 * π / 3)) (𝓝 (C (2 * π / 3))) := by
      have : Continuous C := by simp only [hCdef]; fun_prop
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    have hJ : Tendsto (fun θ => J (airyStEta x θ)) (𝓝[<] (2 * π / 3))
        (𝓝 ((P : ℂ) - k * π * I)) := hPl.comp (tendsto_airyStEta hx)
    have heq : ∀ θ ∈ Ioo (π / 3) (2 * π / 3), g θ = C θ * J (airyStEta x θ) := fun θ hθ => by
      have hθ' : θ ∈ Ioo (-π) π := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hz0 : (x : ℂ) * cexp (θ * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)
      have harg : |arg ((x : ℂ) * cexp (θ * I))| < 2 * π / 3 := by
        rw [arg_ofReal_mul_cexp hx hθ', abs_of_pos (by linarith [hθ.1, Real.pi_pos])]; exact hθ.2
      have h18 := dlmf_9_10_18 hz0 harg
      have hint : ∫ t in Ioi (0 : ℝ), ((t ^ (-(3 / 4) : ℝ) * Real.exp (-(2 / 3 * t ^ (3 / 2 : ℝ))) *
          Airy.Ai t : ℝ) : ℂ) / (((x : ℂ) * cexp (θ * I)) ^ (3 / 2 : ℂ) + ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
          J (airyStEta x θ) := by
        simp only [hJdef]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [airySt_denom hx hθ' t]; rfl
      rw [hint, show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
        show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
        cpow_ofReal_mul_cexp hx hθ', cpow_ofReal_mul_cexp hx hθ'] at h18
      simp only [hgdef, hCdef]
      rw [h18]; ring
    have hlim : g (2 * π / 3) = C (2 * π / 3) * ((P : ℂ) - k * π * I) := by
      refine tendsto_nhds_unique hg ((hC.mul hJ).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT (show π / 3 < 2 * π / 3 by linarith [Real.pi_pos])] with θ hθ
      exact (heq θ hθ).symm
    have hC0 : C (2 * π / 3) = -(((3 * x ^ (5 / 4 : ℝ) * Real.exp (2 / 3 * x ^ (3 / 2 : ℝ)) /
        (4 * π)) : ℝ) : ℂ) := by
      simp only [hCdef]
      rw [show ((3 / 2 * (2 * π / 3) : ℝ) : ℂ) * I = π * I by push_cast; ring, Complex.exp_pi_mul_I,
        show cexp (π * I / 6) * (3 * ((x ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
          cexp (((5 / 4 * (2 * π / 3) : ℝ) : ℂ) * I) *
            cexp (-(2 / 3 * (((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * -1))) / (4 * π)) =
          cexp (π * I / 6 + ((5 / 4 * (2 * π / 3) : ℝ) : ℂ) * I) * (3 * ((x ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
            cexp (2 / 3 * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) / (4 * π)) by
          rw [Complex.exp_add]; ring_nf,
        show π * I / 6 + ((5 / 4 * (2 * π / 3) : ℝ) : ℂ) * I = π * I by push_cast; ring,
        Complex.exp_pi_mul_I, show (2 / 3 * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) =
          ((2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp]
      push_cast; ring
    have hBi := airyBi_eq_two_re x
    have hg23 : g (2 * π / 3) = cexp (π * I / 6) *
        airyAi ((x : ℂ) * cexp (((2 * π / 3 : ℝ) : ℂ) * I)) := rfl
    rw [← hg23, hlim, hC0] at hBi
    rw [hBi]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, sub_re, mul_im, I_re, I_im,
      zero_mul, sub_zero, mul_zero, zero_sub, mul_one]
    have hπ := Real.pi_pos
    field_simp
    ring

end Azurite.DLMF
