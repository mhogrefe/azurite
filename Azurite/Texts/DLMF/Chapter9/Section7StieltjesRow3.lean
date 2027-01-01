/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesChiD
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesNegD
public import Azurite.Texts.DLMF.Chapter9.Section2Connection
public import Azurite.Texts.DLMF.Chapter9.Section3
public import Azurite.Texts.DLMF.Chapter7.Section7Analytic
public import Azurite.Texts.DLMF.Chapter5.Section6

@[expose] public section

/-!
# Row 3 of 9.7.17: `2π/3 ≤ |ph z| < π`

For `2π/3 ≤ ph z < π` put `z₁ = z e^{−2πi/3}` (`0 ≤ ph z₁ < π/3`) and `z₂ = z e^{−4πi/3}`
(`|ph z₂| ≤ 2π/3`). By the connection formula 9.2.12,

  `R_n(z) = R_n(z₂) − 2√π e^{−2πi/3} z^{1/4} e^{ζ} Ai(z₁)`,  `ζ(z₁) = −ζ`,

and similarly for `S_n`. The first term is bounded by the `χ(n + σ) + 1` estimate of
`Section7StieltjesChi(D)`. For the Stokes term the Laplace forms of `Ai` and `Ai′` are continued
to `ℜξ > 0` (`airyAi_zOf`, `airyAiD_zOf`) and compared Gaussian by Gaussian with the mixture forms
of `u_n` and `|v_n|`, using `π t^p e^{−t} ≤ √(2πp) Γ(p)/2` (5.6.1). This gives the bound
`√(2π(n + σ))/|cos ph ζ|^{n+σ}` times the first neglected term (Nemes 2017b, Prop. B.4).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Laplace mixtures are holomorphic -/

theorem mul_exp_neg_le_half {δ r : ℝ} (hδ : 0 < δ) :
    r * Real.exp (-(δ * r)) ≤ 2 / δ * Real.exp (-(δ / 2 * r)) := by
  have h := Real.add_one_le_exp (δ / 2 * r)
  have hE := Real.exp_pos (-(δ / 2 * r))
  have hEE : Real.exp (δ / 2 * r) * Real.exp (-(δ / 2 * r)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsplit : Real.exp (-(δ * r)) = Real.exp (-(δ / 2 * r)) * Real.exp (-(δ / 2 * r)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : r * Real.exp (-(δ / 2 * r)) ≤ 2 / δ := by
    have h2 : δ / 2 * r * Real.exp (-(δ / 2 * r)) ≤ 1 := by
      calc δ / 2 * r * Real.exp (-(δ / 2 * r)) ≤ Real.exp (δ / 2 * r) * Real.exp (-(δ / 2 * r)) := by
            gcongr; linarith
        _ = 1 := hEE
    rw [le_div_iff₀ hδ]; nlinarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 hE.le

/-- `s ↦ ∫ w(x) e^{−s r(x)} dμ` is holomorphic on `ℜs > 0` for `w, r ≥ 0` with
`∫ w e^{−εr} < ∞` for every `ε > 0`. -/
theorem differentiableOn_laplaceMix {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w r : X → ℝ} (hw : Measurable w) (hr : Measurable r) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hr0 : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hint : ∀ ε : ℝ, 0 < ε → Integrable (fun x => w x * Real.exp (-(ε * r x))) μ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ x, (w x : ℂ) * cexp (-(s * r x)) ∂μ) {s | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hre : ∀ s ∈ Metric.ball s₀ δ, δ < s.re := fun s hs => by
    have := (Complex.abs_re_le_norm (s - s₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_re, abs_lt] at this
    linarith [this.1]
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (fun x => (w x : ℂ) * cexp (-(s * r x))) μ :=
    fun s => ((Complex.measurable_ofReal.comp hw).mul (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hr)).neg)).aestronglyMeasurable
  have hnorm : ∀ (s : ℂ) (x : X), 0 ≤ w x →
      ‖(w x : ℂ) * cexp (-(s * r x))‖ = w x * Real.exp (-(s.re * r x)) := fun s x hx => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
    simp
  set F' : ℂ → X → ℂ := fun s x => (w x : ℂ) * (cexp (-(s * r x)) * -(1 * (r x : ℂ))) with hF'
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (s : ℂ) (x : X) => (w x : ℂ) * cexp (-(s * r x))) (F' := F')
    (bound := fun x => 2 / δ * (w x * Real.exp (-(δ / 2 * r x)))) (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ hδ) (Eventually.of_forall hmeas)
    ((hint s₀.re hs₀').mono' (hmeas s₀) (by
      filter_upwards [hw0] with x hx
      exact le_of_eq (hnorm s₀ x hx)))
    (((Complex.measurable_ofReal.comp hw).mul ((Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hr)).neg).mul
        (measurable_const.mul (Complex.measurable_ofReal.comp hr)).neg)).aestronglyMeasurable)
    (by
      filter_upwards [hw0, hr0] with x hx hrx s hs
      have hsr := hre s hs
      simp only [hF']
      rw [norm_mul, norm_mul, norm_neg, one_mul, norm_real, norm_real, Real.norm_of_nonneg hx,
        Real.norm_of_nonneg hrx, Complex.norm_exp]
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : Real.exp (-(s.re * r x)) ≤ Real.exp (-(δ * r x)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 := mul_exp_neg_le_half (r := r x) hδ
      calc w x * (Real.exp (-(s.re * r x)) * r x) ≤ w x * (r x * Real.exp (-(δ * r x))) := by
            rw [mul_comm (Real.exp _)]; gcongr
        _ ≤ w x * (2 / δ * Real.exp (-(δ / 2 * r x))) := by gcongr
        _ = _ := by ring)
    ((hint (δ / 2) (by linarith)).const_mul (2 / δ))
    (Eventually.of_forall fun x s _ =>
      (((hasDerivAt_id s).mul_const (r x : ℂ)).neg.cexp.const_mul (w x : ℂ)))
  exact key.2.differentiableAt.differentiableWithinAt

theorem isOpen_rhp : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re

theorem isPreconnected_rhp : IsPreconnected {s : ℂ | 0 < s.re} :=
  (convex_halfSpace_re_gt 0).isPreconnected

/-! ### `π t^p e^{−t} ≤ √(2πp) Γ(p)/2` -/

theorem rpow_mul_exp_neg_le {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    t ^ p * Real.exp (-t) ≤ p ^ p * Real.exp (-p) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne', zero_mul]; positivity
  rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl := Real.log_le_sub_one_of_pos (div_pos h hp)
  rw [Real.log_div h.ne' hp.ne'] at hl
  have := mul_le_mul_of_nonneg_left hl hp.le
  have e : p * (t / p - 1) = t - p := by field_simp
  rw [e] at this
  nlinarith

/-- `π t^p e^{−t} ≤ √(2πp) Γ(p)/2` for `t ≥ 0`, `p > 0` (from 5.6.1). -/
theorem pi_mul_rpow_exp_le {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    π * (t ^ p * Real.exp (-t)) ≤ Real.sqrt (2 * π * p) * Real.Gamma p / 2 := by
  have h1 := rpow_mul_exp_neg_le hp ht
  have hS := (dlmf_5_6_1 hp).1
  have hpi := Real.pi_pos
  set a := Real.sqrt (2 * π) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a * a = 2 * π := Real.mul_self_sqrt (by positivity)
  have hsp := Real.sqrt_pos.2 hp
  have hpp := Real.rpow_pos_of_pos hp p
  have hG := Real.Gamma_pos_of_pos hp
  have hE := Real.exp_pos p
  have e1 : (2 * π) ^ (-(1 / 2) : ℝ) = a⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have e2 : p ^ (1 / 2 - p) = Real.sqrt p / p ^ p := by
    rw [Real.rpow_sub hp, Real.sqrt_eq_rpow]
  rw [e1, e2] at hS
  have hS' : a * p ^ p < Real.sqrt p * Real.exp p * Real.Gamma p := by
    have := hS
    rw [show a⁻¹ * (Real.sqrt p / p ^ p) * Real.exp p * Real.Gamma p =
      (Real.sqrt p * Real.exp p * Real.Gamma p) / (a * p ^ p) by field_simp] at this
    rwa [one_lt_div (by positivity)] at this
  have hsq : Real.sqrt (2 * π * p) = a * Real.sqrt p := by
    rw [ha, Real.sqrt_mul (by positivity)]
  rw [hsq]
  have hEm : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
  have h2 : π * (p ^ p * Real.exp (-p)) ≤ a * Real.sqrt p * Real.Gamma p / 2 := by
    have h3 : 2 * π * p ^ p ≤ a * (Real.sqrt p * Real.exp p * Real.Gamma p) := by
      rw [← ha2, mul_assoc]; exact mul_le_mul_of_nonneg_left hS'.le ha0.le
    have h4 : π * (p ^ p * Real.exp (-p)) * 2 * Real.exp p = 2 * π * p ^ p := by
      linear_combination (2 * π * p ^ p) * hEm
    have h5 : 0 < 2 * Real.exp p := by positivity
    have : π * (p ^ p * Real.exp (-p)) * (2 * Real.exp p) ≤
        a * Real.sqrt p * Real.Gamma p / 2 * (2 * Real.exp p) := by
      nlinarith
    exact le_of_mul_le_mul_right this h5
  calc π * (t ^ p * Real.exp (-t)) ≤ π * (p ^ p * Real.exp (-p)) := by gcongr
    _ ≤ _ := h2

/-! ### Complex Laplace forms of `Ai`, `Ai′` -/

/-- `M_k(ξ) = ∫₀^∞ (1 + v)^k W(v) e^{−ξ(1+v)} dv` for complex `ξ`, `ℜξ > 0`. -/
noncomputable def cLapM (k : ℕ) (ξ : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (((1 + v) ^ k * lapW v : ℝ) : ℂ) * cexp (-(ξ * ((1 + v : ℝ) : ℂ)))

theorem measurable_lapW : Measurable lapW := by unfold lapW; fun_prop

theorem differentiableOn_cLapM (k : ℕ) : DifferentiableOn ℂ (cLapM k) {s | 0 < s.re} := by
  have h := differentiableOn_laplaceMix (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun v => (1 + v) ^ k * lapW v) (r := fun v => 1 + v) ((by fun_prop : Measurable fun v : ℝ => (1 + v) ^ k).mul measurable_lapW)
    (by fun_prop)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv =>
      mul_nonneg (pow_nonneg (by have : (0 : ℝ) < v := hv; linarith) _) (lapW_pos hv).le))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => by
      have : (0 : ℝ) < v := hv; linarith))
    (fun ε hε => (integrableOn_lapF k hε).integrable.congr (Eventually.of_forall fun v => by
      simp only [airyLapF]; ring))
  exact h

theorem cLapM_ofReal (k : ℕ) (x : ℝ) : cLapM k x = (lapM k x : ℂ) := by
  rw [cLapM, lapM, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [airyLapF]
  push_cast
  ring

theorem norm_cLapM_le (k : ℕ) {ξ : ℂ} (hξ : 0 < ξ.re) : ‖cLapM k ξ‖ ≤ lapM k ξ.re := by
  rw [cLapM, lapM]
  refine norm_integral_le_of_norm_le (integrableOn_lapF k hξ)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => le_of_eq ?_))
  have hv0 : (0 : ℝ) < v := hv
  rw [norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
    (lapW_pos hv0).le), Complex.norm_exp]
  simp only [airyLapF, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

/-- `z(ξ) = (3ξ/2)^{2/3}`, the inverse of `ζ = (2/3) z^{3/2}`. -/
noncomputable def zOf (ξ : ℂ) : ℂ := ((3 / 2 : ℂ) * ξ) ^ (2 / 3 : ℂ)

theorem differentiableOn_zOf : DifferentiableOn ℂ zOf {s | 0 < s.re} := fun ξ hξ => by
  have hξ' : 0 < ξ.re := hξ
  exact ((differentiableAt_const _).mul differentiableAt_id |>.cpow (differentiableAt_const _)
    (mem_slitPlane_of_re_pos (by simp; linarith))).differentiableWithinAt

theorem zOf_ofReal {x : ℝ} (hx : 0 < x) : zOf x = (((3 / 2 * x) ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [zOf, show (3 / 2 : ℂ) * x = ((3 / 2 * x : ℝ) : ℂ) by push_cast; ring,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity)]

theorem bessZeta_zOf {x : ℝ} (hx : 0 < x) : bessZeta ((3 / 2 * x) ^ (2 / 3 : ℝ)) = x := by
  rw [bessZeta_eq (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num
  ring

theorem zOf_re_pos {ξ : ℂ} (hξ : 0 < ξ.re) : 0 < (zOf ξ).re := by
  have hw : 0 < ((3 / 2 : ℂ) * ξ).re := by simp; linarith
  have hw0 : (3 / 2 : ℂ) * ξ ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have harg : |arg ((3 / 2 : ℂ) * ξ)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  rw [zOf, cpow_def_of_ne_zero hw0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have : (log ((3 / 2 : ℂ) * ξ) * (2 / 3 : ℂ)).im = arg ((3 / 2 : ℂ) * ξ) * (2 / 3) := by
      simp [log_im]
    rw [this]; have := (abs_lt.1 harg).1; linarith [Real.pi_pos]
  · have : (log ((3 / 2 : ℂ) * ξ) * (2 / 3 : ℂ)).im = arg ((3 / 2 : ℂ) * ξ) * (2 / 3) := by
      simp [log_im]
    rw [this]; have := (abs_lt.1 harg).2; linarith [Real.pi_pos]

/-- **Laplace form of `Ai` on `ℜξ > 0`**: `Ai((3ξ/2)^{2/3}) = (Ai(0)/L) M₀(ξ)`. -/
theorem airyAi_zOf {ξ : ℂ} (hξ : 0 < ξ.re) :
    airyAi (zOf ξ) = ((Airy.c₁ / lapL : ℝ) : ℂ) * cLapM 0 ξ := by
  refine eqOn_of_seq (f := fun ξ => airyAi (zOf ξ))
    (g := fun ξ => ((Airy.c₁ / lapL : ℝ) : ℂ) * cLapM 0 ξ) isOpen_rhp isPreconnected_rhp
    (differentiable_airyAi.comp_differentiableOn differentiableOn_zOf)
    ((differentiableOn_cLapM 0).const_mul _) (z₀ := 1) (by simp) tendsto_one_add_inv_succ
    one_add_inv_succ_ne_one (fun n => ?_) hξ
  have hx := one_add_inv_succ_pos n
  rw [zOf_ofReal hx, airyAi_ofReal, cLapM_ofReal, airyAi_eq_lapM (by positivity), bessZeta_zOf hx]
  push_cast; ring

/-- **Laplace form of `Ai′` on `ℜξ > 0`**: `Ai′(z) = −(Ai(0)/L) z^{1/2} M₁(ξ)`, `z = (3ξ/2)^{2/3}`. -/
theorem airyAiD_zOf {ξ : ℂ} (hξ : 0 < ξ.re) :
    airyAiD (zOf ξ) = -(((Airy.c₁ / lapL : ℝ) : ℂ) * (zOf ξ ^ (1 / 2 : ℂ) * cLapM 1 ξ)) := by
  refine eqOn_of_seq (f := fun ξ => airyAiD (zOf ξ))
    (g := fun ξ => -(((Airy.c₁ / lapL : ℝ) : ℂ) * (zOf ξ ^ (1 / 2 : ℂ) * cLapM 1 ξ)))
    isOpen_rhp isPreconnected_rhp
    (differentiable_airyAiD.comp_differentiableOn differentiableOn_zOf)
    (fun ξ hξ => by
      have hξ' : 0 < ξ.re := hξ
      exact (((differentiableOn_zOf ξ hξ).differentiableAt (isOpen_rhp.mem_nhds hξ)).cpow
        (differentiableAt_const _) (mem_slitPlane_of_re_pos (zOf_re_pos hξ'))
        |>.mul ((differentiableOn_cLapM 1 ξ hξ).differentiableAt (isOpen_rhp.mem_nhds hξ))
        |>.const_mul _ |>.neg).differentiableWithinAt)
    (z₀ := 1) (by simp) tendsto_one_add_inv_succ one_add_inv_succ_ne_one (fun n => ?_) hξ
  have hx := one_add_inv_succ_pos n
  set y := (3 / 2 * (1 + 1 / ((n : ℝ) + 1))) ^ (2 / 3 : ℝ) with hy
  have hy0 : 0 < y := by positivity
  rw [zOf_ofReal hx, ← hy, airyAiD_ofReal, cLapM_ofReal, airyAiD_eq_lapM hy0, hy, bessZeta_zOf hx,
    ← hy, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy0.le,
    ← Real.sqrt_eq_rpow]
  push_cast; ring

/-- `z(ζ(w)) = w` for `|ph w| < 2π/3`. -/
theorem zOf_airyZeta {w : ℂ} (h : |arg w| < 2 * π / 3) : zOf (airyZeta w) = w := by
  have him : (log w * (3 / 2 : ℂ)).im = arg w * (3 / 2) := by simp [log_im]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [zOf, airyZeta, show (3 / 2 : ℂ) * (2 / 3 * w ^ (3 / 2 : ℂ)) = w ^ (3 / 2 : ℂ) by ring,
    ← cpow_mul _ (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
  norm_num

/-! ### The complex mixture identity for `Ai′` -/

/-- `F(ξ) = ∫₀^∞ v^{−5/6} φ(v) e^{−ξv} dv`. -/
noncomputable def cLapF (ξ : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), ((v ^ (-(5 / 6 : ℝ)) * lapPhi v : ℝ) : ℂ) * cexp (-(ξ * (v : ℂ)))

/-- `∫∫ φ′(t) w^{−1/6}/(1 + w) e^{−ξ t(1+w)}`. -/
noncomputable def cMix (ξ : ℂ) : ℂ := ∫ q, (mixK q : ℂ) * cexp (-(ξ * (mixC q : ℂ))) ∂mixNu

theorem measurable_lapPhi : Measurable lapPhi := by unfold lapPhi; fun_prop

theorem differentiableOn_cLapF : DifferentiableOn ℂ cLapF {s | 0 < s.re} := by
  have h := differentiableOn_laplaceMix (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun v => v ^ (-(5 / 6 : ℝ)) * lapPhi v) (r := fun v => v)
    ((by fun_prop : Measurable fun v : ℝ => v ^ (-(5 / 6 : ℝ))).mul measurable_lapPhi)
    measurable_id
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => by
      have hv0 : (0 : ℝ) < v := hv
      exact mul_nonneg (Real.rpow_nonneg hv0.le _) (lapPhi_nonneg hv0.le)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => le_of_lt hv))
    (fun ε hε => (integrableOn_rpow_lapPhi_exp hε).integrable)
  exact h

theorem differentiableOn_cMix : DifferentiableOn ℂ cMix {s | 0 < s.re} := by
  have h := differentiableOn_laplaceMix (μ := mixNu) (w := mixK) (r := mixC)
    measurable_mixK measurable_mixC
    (by filter_upwards [ae_mixNu_pos] with q hq using mixK_nonneg hq.1.le hq.2.le)
    (by filter_upwards [ae_mixNu_pos] with q hq using mixC_nonneg hq.1.le hq.2.le)
    (fun ε hε => integrable_mixK_exp hε)
  exact h

theorem cLapF_ofReal (x : ℝ) : cLapF x =
    ((∫ t in Ioi (0 : ℝ), t ^ (-(5 / 6 : ℝ)) * lapPhi t * Real.exp (-(x * t)) : ℝ) : ℂ) := by
  rw [cLapF, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  push_cast; ring

theorem cMix_ofReal (x : ℝ) : cMix x = ((∫ q, mixK q * Real.exp (-(x * mixC q)) ∂mixNu : ℝ) : ℂ) := by
  rw [cMix, ← integral_complex_ofReal]
  congr 1; ext q
  push_cast; ring

/-- **The mixture identity on `ℜξ > 0`**:
`ξ^{1/6} F(ξ) = Γ(1/6) φ(0) + (1/Γ(5/6)) ∫∫ φ′(t) w^{−1/6}/(1+w) e^{−ξt(1+w)}`. -/
theorem cpow_mul_cLapF {ξ : ℂ} (hξ : 0 < ξ.re) :
    ξ ^ (1 / 6 : ℂ) * cLapF ξ =
      ((Real.Gamma (1 / 6) * lapPhi 0 : ℝ) : ℂ) + ((1 / Real.Gamma (5 / 6) : ℝ) : ℂ) * cMix ξ := by
  refine eqOn_of_seq (f := fun ξ => ξ ^ (1 / 6 : ℂ) * cLapF ξ)
    (g := fun ξ => ((Real.Gamma (1 / 6) * lapPhi 0 : ℝ) : ℂ) +
      ((1 / Real.Gamma (5 / 6) : ℝ) : ℂ) * cMix ξ) isOpen_rhp isPreconnected_rhp
    (fun ξ hξ => ((differentiableAt_id.cpow (differentiableAt_const _)
      (mem_slitPlane_of_re_pos hξ)).mul
      ((differentiableOn_cLapF ξ hξ).differentiableAt (isOpen_rhp.mem_nhds hξ))).differentiableWithinAt)
    (differentiableOn_const _ |>.add (differentiableOn_cMix.const_mul _))
    (z₀ := 1) (by simp) tendsto_one_add_inv_succ one_add_inv_succ_ne_one (fun n => ?_) hξ
  have hx := one_add_inv_succ_pos n
  have h := rpow_mul_integral_lapPhi_mix hx
  rw [cLapF_ofReal, cMix_ofReal, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hx.le, ← ofReal_mul, h]
  push_cast; ring

theorem norm_cMix_le {ξ : ℂ} (hξ : 0 < ξ.re) :
    ‖cMix ξ‖ ≤ ∫ q, mixK q * Real.exp (-(ξ.re * mixC q)) ∂mixNu := by
  refine norm_integral_le_of_norm_le (integrable_mixK_exp hξ) ?_
  filter_upwards [ae_mixNu_pos] with q hq
  rw [norm_mul, norm_real, Real.norm_of_nonneg (mixK_nonneg hq.1.le hq.2.le), Complex.norm_exp]
  simp

theorem cLapM_one_eq {ξ : ℂ} : cLapM 1 ξ = cexp (-ξ) * cLapF ξ := by
  rw [cLapM, cLapF, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  have hW := one_add_mul_lapW (show (0 : ℝ) < v from hv)
  rw [pow_one, hW, show -(ξ * ((1 + v : ℝ) : ℂ)) = -ξ + -(ξ * (v : ℂ)) by push_cast; ring, Complex.exp_add]
  ring

/-! ### The Stokes terms, Gaussian by Gaussian -/

/-- One Gaussian of rate `a`: `π (ρ co a)^p e^{−aρ co} ≤ √(2πp) Γ(p)/2`. -/
theorem stokes_scalar {p ρ co a : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hco : 0 < co) (ha : 0 < a) :
    π * (ρ ^ p * co ^ p * a ^ p) * Real.exp (-(a * (ρ * co))) ≤
      Real.sqrt (2 * π * p) * Real.Gamma p / 2 := by
  have h := pi_mul_rpow_exp_le hp (by positivity : (0 : ℝ) ≤ a * (ρ * co))
  rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hρ.le hco.le] at h
  calc π * (ρ ^ p * co ^ p * a ^ p) * Real.exp (-(a * (ρ * co)))
      = π * (a ^ p * (ρ ^ p * co ^ p) * Real.exp (-(a * (ρ * co)))) := by ring
    _ ≤ _ := h

theorem rpow_nat_add_sixth {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ρ ^ ((n : ℝ) + 1 / 6) = ρ ^ n * ρ ^ (1 / 6 : ℝ) := by
  rw [Real.rpow_add hρ, Real.rpow_natCast]

/-- The Ai Stokes term: `2√π (3/2)^{1/6} ρ^{1/6} (Ai(0)/L) e^{−X} M₀(X) ≤
√(2πp)/co^p · u_n/ρⁿ`, `X = ρ co`, `p = n + 1/6`. -/
theorem stokes_Ai_le {ρ co : ℝ} (hρ : 0 < ρ) (hco : 0 < co) (n : ℕ) :
    2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) * Real.exp (-(ρ * co)) *
        (Airy.c₁ / lapL * lapM 0 (ρ * co)) ≤
      Real.sqrt (2 * π * ((n : ℝ) + 1 / 6)) / co ^ ((n : ℝ) + 1 / 6) * (airyU n / ρ ^ n) := by
  set p : ℝ := (n : ℝ) + 1 / 6 with hpdef
  have hp : 0 < p := by positivity
  set X := ρ * co with hX
  have hX0 : 0 < X := by positivity
  set K0 := airySA * (Airy.c₁ / lapL) with hK0
  have hK0p : 0 < K0 := by have := airySA_pos; have := lapL_pos; have := Airy.c₁_pos; positivity
  have hsπ := Real.sqrt_pos.2 Real.pi_pos
  have hss : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  -- pointwise
  have hpt : ∀ v : ℝ, 0 < v → 2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) * (Airy.c₁ / lapL) *
      Real.exp (-((2 + v) * X)) ≤ Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix *
        (Real.Gamma p / (2 * (2 + v) ^ p)) := fun v hv => by
    have ha : 0 < 2 + v := by linarith
    have hst := stokes_scalar hp hρ hco ha
    have hD : 0 < Real.sqrt π * co ^ p * ρ ^ n * (2 + v) ^ p := by positivity
    have hR : Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix * (Real.Gamma p / (2 * (2 + v) ^ p)) =
        K0 * (Real.sqrt (2 * π * p) * Real.Gamma p) / (Real.sqrt π * co ^ p * ρ ^ n * (2 + v) ^ p) := by
      rw [airyKmix, hK0]
      have := airySA_pos; have := lapL_pos; have := Real.rpow_pos_of_pos hco p
      have := Real.rpow_pos_of_pos ha p; have := pow_pos hρ n
      field_simp
    rw [hR, le_div_iff₀ hD, hX]
    have hρp : ρ ^ p = ρ ^ n * ρ ^ (1 / 6 : ℝ) := rpow_nat_add_sixth hρ n
    calc 2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) * (Airy.c₁ / lapL) *
          Real.exp (-((2 + v) * (ρ * co))) * (Real.sqrt π * co ^ p * ρ ^ n * (2 + v) ^ p)
        = 2 * K0 * (Real.sqrt π * Real.sqrt π * (ρ ^ p * co ^ p * (2 + v) ^ p) *
            Real.exp (-((2 + v) * (ρ * co)))) := by rw [hρp, hK0]; ring
      _ = 2 * K0 * (π * (ρ ^ p * co ^ p * (2 + v) ^ p) * Real.exp (-((2 + v) * (ρ * co)))) := by
          rw [hss]
      _ ≤ 2 * K0 * (Real.sqrt (2 * π * p) * Real.Gamma p / 2) := by gcongr
      _ = _ := by ring
  -- integrate
  have hL : 2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) * Real.exp (-X) *
      (Airy.c₁ / lapL * lapM 0 X) = ∫ v in Ioi (0 : ℝ), lapW v *
        (2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) * (Airy.c₁ / lapL) *
          Real.exp (-((2 + v) * X))) := by
    rw [lapM, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [airyLapF, pow_zero, one_mul]
    have : Real.exp (-X) * Real.exp (-(X * (1 + v))) = Real.exp (-((2 + v) * X)) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]; ring
  have hR : Real.sqrt (2 * π * p) / co ^ p * (airyU n / ρ ^ n) = ∫ v in Ioi (0 : ℝ), lapW v *
      (Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix * (Real.Gamma p / (2 * (2 + v) ^ p))) := by
    rw [airyU_eq_mix n, ← hpdef]
    have e : ∫ v in Ioi (0 : ℝ), lapW v * (Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix *
        (Real.Gamma p / (2 * (2 + v) ^ p))) = Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix *
        ∫ v in Ioi (0 : ℝ), lapW v * (Real.Gamma p / (2 * (2 + v) ^ p)) := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
    rw [e]; ring
  rw [hL, hR]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun v hv => ?_
  · have : IntegrableOn (fun v => (2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) *
        (Airy.c₁ / lapL) * Real.exp (-X)) * airyLapF 0 X v) (Ioi 0) :=
      (integrableOn_lapF 0 hX0).const_mul _
    refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [airyLapF, pow_zero, one_mul]
    have : Real.exp (-X) * Real.exp (-(X * (1 + v))) = Real.exp (-((2 + v) * X)) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]; ring
  · have : IntegrableOn (fun v => (Real.sqrt (2 * π * p) / co ^ p / ρ ^ n * airyKmix) *
        (lapW v * (Real.Gamma p / (2 * (2 + v) ^ p)))) (Ioi 0) :=
      (integrableOn_lapW_mul_gamma hp).const_mul _
    refine this.congr_fun (fun v _ => by ring) measurableSet_Ioi
  · exact mul_le_mul_of_nonneg_left (hpt v hv) (lapW_pos hv).le

/-- `|v_{N+1}|` as the mixture of Gaussian moments `Γ(p)/(2a^p)`, `p = N + 1`. -/
theorem neg_airyV_mix (N : ℕ) :
    -airyV (N + 1) = airyKD * Real.Gamma (1 / 6) * lapPhi 0 *
        (Real.Gamma ((N : ℝ) + 1) / (2 * 2 ^ ((N : ℝ) + 1))) +
      ∫ q, airyKD / Real.Gamma (5 / 6) * mixK q *
        (Real.Gamma ((N : ℝ) + 1) / (2 * (2 + mixC q) ^ ((N : ℝ) + 1))) ∂mixNu ∧
    Integrable (fun q => airyKD / Real.Gamma (5 / 6) * mixK q *
        (Real.Gamma ((N : ℝ) + 1) / (2 * (2 + mixC q) ^ ((N : ℝ) + 1)))) mixNu := by
  set p : ℝ := (N : ℝ) + 1 with hpdef
  have hp : 0 < p := by positivity
  set A : ℝ := airyKD * Real.Gamma (1 / 6) * lapPhi 0 with hAdef
  set f : (ℝ × ℝ) × ℝ → ℝ := fun q => (airyKD / Real.Gamma (5 / 6) * mixK q.1) *
    (q.2 ^ (2 * p - 1) * Real.exp (-(2 + mixC q.1) * q.2 ^ 2)) with hfdef
  have hint : Integrable f (mixNu.prod (volume.restrict (Ioi 0))) := integrable_airySWD_mix N
  have hsec : ∀ᵐ q ∂mixNu, ∫ y in Ioi (0 : ℝ), f (q, y) = airyKD / Real.Gamma (5 / 6) * mixK q *
      (Real.Gamma p / (2 * (2 + mixC q) ^ p)) := by
    filter_upwards [ae_mixNu_pos] with q hq
    have hc : 0 < 2 + mixC q := by have := mixC_nonneg hq.1.le hq.2.le; linarith
    simp only [hfdef]
    rw [MeasureTheory.integral_const_mul, integral_term_gauss hp hc]
  have h1 : -airyV (N + 1) = ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * (airySWD y / y) := by
    rw [← airySMomD_eq, airySMomD]
    exact (setIntegral_congr_fun measurableSet_Ioi fun y hy => rpow_two_mul_add_one_div hy _ _).symm
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (2 * p - 1) * (airySWD y / y) =
      ∫ y in Ioi (0 : ℝ), (A * (y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2)) +
        ∫ q, f (q, y) ∂mixNu) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [airySWD_div_eq hy, mul_add, hfdef, ← MeasureTheory.integral_const_mul, hAdef]
    congr 1
    · ring
    · congr 1; ext q; ring
  have hg : Integrable (fun y => A * (y ^ (2 * p - 1) * Real.exp (-2 * y ^ 2)))
      (volume.restrict (Ioi 0)) := (integrableOn_term_gauss hp two_pos).integrable.const_mul A
  have hF : Integrable (fun y => ∫ q, f (q, y) ∂mixNu) (volume.restrict (Ioi 0)) :=
    hint.integral_prod_right
  rw [h1, h2, integral_add hg hF, MeasureTheory.integral_const_mul, integral_term_gauss hp two_pos]
  have hswap := integral_integral_swap (f := fun q y => f (q, y)) hint
  refine ⟨?_, ?_⟩
  · rw [← hswap, integral_congr_ae hsec]
  · exact hint.integral_prod_left.congr hsec

theorem airySA_mul_self : airySA * airySA = Real.sqrt airySB := by
  rw [airySA, airySB, ← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The Ai′ Stokes term: `2√π (3/2)^{1/6} (Ai(0)/L) e^{−2X}(Γ(1/6)φ(0) + (1/Γ(5/6))∫∫ φ′ … e^{−Xt(1+w)})
≤ √(2πp)/co^p · |v_p|/ρ^p`, `X = ρ co`, `p = N + 1`. -/
theorem stokes_AiD_le {ρ co : ℝ} (hρ : 0 < ρ) (hco : 0 < co) (N : ℕ) :
    2 * Real.sqrt π * airySA * (Airy.c₁ / lapL) * Real.exp (-(2 * (ρ * co))) *
        (Real.Gamma (1 / 6) * lapPhi 0 + 1 / Real.Gamma (5 / 6) *
          ∫ q, mixK q * Real.exp (-((ρ * co) * mixC q)) ∂mixNu) ≤
      Real.sqrt (2 * π * ((N : ℝ) + 1)) / co ^ ((N : ℝ) + 1) * (-airyV (N + 1) / ρ ^ (N + 1)) := by
  set p : ℝ := (N : ℝ) + 1 with hpdef
  have hp : 0 < p := by positivity
  set X := ρ * co with hX
  have hX0 : 0 < X := by positivity
  obtain ⟨hv, hvint⟩ := neg_airyV_mix N
  rw [← hpdef] at hv hvint
  set C := 2 * Real.sqrt π * airySA * (Airy.c₁ / lapL) with hC
  set D := Real.sqrt (2 * π * p) / co ^ p / ρ ^ (N + 1) with hD
  have hsπ := Real.sqrt_pos.2 Real.pi_pos
  have hss : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hG' := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
  have hρp : (ρ : ℝ) ^ (N + 1) = ρ ^ p := by rw [hpdef, ← Real.rpow_natCast]; push_cast; ring_nf
  have hpt : ∀ a : ℝ, 0 < a → C * Real.exp (-(a * X)) ≤ D * airyKD * (Real.Gamma p / (2 * a ^ p)) :=
    fun a ha => by
      have hst := stokes_scalar hp hρ hco ha
      have hSA := airySA_pos
      have hB := Real.sqrt_pos.2 airySB_pos
      have hL := lapL_pos; have hc1 := Airy.c₁_pos
      have hDn : 0 < Real.sqrt π * airySA * co ^ p * ρ ^ p * a ^ p := by positivity
      have hR : D * airyKD * (Real.Gamma p / (2 * a ^ p)) = (Airy.c₁ / lapL) * Real.sqrt airySB *
          (Real.sqrt (2 * π * p) * Real.Gamma p) / (Real.sqrt π * airySA * co ^ p * ρ ^ p * a ^ p) := by
        rw [hD, airyKD, hρp]
        have := Real.rpow_pos_of_pos hco p; have := Real.rpow_pos_of_pos ha p
        have := Real.rpow_pos_of_pos hρ p
        field_simp
      rw [hR, le_div_iff₀ hDn, hC, hX]
      calc 2 * Real.sqrt π * airySA * (Airy.c₁ / lapL) * Real.exp (-(a * (ρ * co))) *
            (Real.sqrt π * airySA * co ^ p * ρ ^ p * a ^ p)
          = 2 * ((Airy.c₁ / lapL) * (airySA * airySA)) * (Real.sqrt π * Real.sqrt π *
              (ρ ^ p * co ^ p * a ^ p) * Real.exp (-(a * (ρ * co)))) := by ring
        _ = 2 * ((Airy.c₁ / lapL) * Real.sqrt airySB) * (π *
              (ρ ^ p * co ^ p * a ^ p) * Real.exp (-(a * (ρ * co)))) := by rw [hss, airySA_mul_self]
        _ ≤ 2 * ((Airy.c₁ / lapL) * Real.sqrt airySB) * (Real.sqrt (2 * π * p) * Real.Gamma p / 2) := by
            gcongr
        _ = _ := by ring
  have hφ0 := lapPhi_nonneg (le_refl (0 : ℝ))
  have hΓ6 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
  have hLHS : C * Real.exp (-(2 * X)) * (Real.Gamma (1 / 6) * lapPhi 0 + 1 / Real.Gamma (5 / 6) *
      ∫ q, mixK q * Real.exp (-(X * mixC q)) ∂mixNu) =
      Real.Gamma (1 / 6) * lapPhi 0 * (C * Real.exp (-(2 * X))) +
        ∫ q, mixK q / Real.Gamma (5 / 6) * (C * Real.exp (-((2 + mixC q) * X))) ∂mixNu := by
    rw [mul_add, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1
    · ring
    · congr 1; ext q
      rw [show -((2 + mixC q) * X) = -(2 * X) + -(X * mixC q) by ring, Real.exp_add]
      field_simp
  have hRHS : D * (airyKD * Real.Gamma (1 / 6) * lapPhi 0 * (Real.Gamma p / (2 * 2 ^ p)) +
      ∫ q, airyKD / Real.Gamma (5 / 6) * mixK q * (Real.Gamma p / (2 * (2 + mixC q) ^ p)) ∂mixNu) =
      Real.Gamma (1 / 6) * lapPhi 0 * (D * airyKD * (Real.Gamma p / (2 * 2 ^ p))) +
        ∫ q, mixK q / Real.Gamma (5 / 6) * (D * airyKD * (Real.Gamma p / (2 * (2 + mixC q) ^ p)))
          ∂mixNu := by
    rw [mul_add, ← MeasureTheory.integral_const_mul]
    congr 1
    · ring
    · congr 1; ext q; field_simp
  have hgoal : Real.sqrt (2 * π * p) / co ^ p * (-airyV (N + 1) / ρ ^ (N + 1)) =
      D * (-airyV (N + 1)) := by rw [hD]; ring
  rw [hgoal, hv, hRHS, hLHS]
  refine add_le_add (mul_le_mul_of_nonneg_left (hpt 2 two_pos) (by positivity)) ?_
  refine integral_mono_ae ?_ ?_ ?_
  · have := (integrable_mixK_exp hX0).const_mul (C * Real.exp (-(2 * X)) / Real.Gamma (5 / 6))
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only
    rw [show -((2 + mixC q) * X) = -(2 * X) + -(X * mixC q) by ring, Real.exp_add]
    field_simp
  · refine (hvint.const_mul D).congr (Eventually.of_forall fun q => ?_)
    simp only; field_simp
  · filter_upwards [ae_mixNu_pos] with q hq
    have hc : 0 < 2 + mixC q := by have := mixC_nonneg hq.1.le hq.2.le; linarith
    exact mul_le_mul_of_nonneg_left (hpt _ hc) (div_nonneg (mixK_nonneg hq.1.le hq.2.le) hG'.le)

/-! ### The rotated points `z₁ = z e^{−2πi/3}`, `z₂ = z e^{−4πi/3}` -/

/-- `z₁ = z e^{−2πi/3}`. -/
noncomputable def airyRot1 (z : ℂ) : ℂ := z * cexp (((-(2 * π / 3)) : ℝ) * I)

/-- `z₂ = z e^{−4πi/3}` (`= z e^{2πi/3}`). -/
noncomputable def airyRot2 (z : ℂ) : ℂ := z * cexp (((-(4 * π / 3)) : ℝ) * I)

theorem cexp_two_pi_third_eq : cexp (2 * π * I / 3) = cexp (((-(4 * π / 3)) : ℝ) * I) := by
  rw [show 2 * (π : ℂ) * I / 3 = ((-(4 * π / 3)) : ℝ) * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem airyRot1_eq (z : ℂ) : z * cexp (-(2 * π * I / 3)) = airyRot1 z := by
  rw [airyRot1]; congr 2; push_cast; ring

theorem airyRot2_eq (z : ℂ) : z * cexp (2 * π * I / 3) = airyRot2 z := by
  rw [airyRot2, cexp_two_pi_third_eq]

/-- 9.2.12 at `z₁`, `z₂`. -/
theorem airyAi_conn_rot (z : ℂ) : airyAi z = -(cexp (-(2 * π * I / 3)) * airyAi (airyRot1 z)) -
    cexp (2 * π * I / 3) * airyAi (airyRot2 z) := by
  have h := dlmf_9_2_12 z
  rw [airyRot1_eq, airyRot2_eq] at h
  linear_combination h

theorem airyAiD_conn_rot (z : ℂ) : airyAiD z = -(cexp (-(2 * π * I / 3)) ^ 2 *
    airyAiD (airyRot1 z)) - cexp (2 * π * I / 3) ^ 2 * airyAiD (airyRot2 z) := by
  have h := dlmf_9_2_12_deriv z
  rw [airyRot1_eq, airyRot2_eq] at h
  linear_combination h

section Geometry

variable {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ arg z) (h2 : arg z < π)
include hz h1 h2

theorem arg_airyRot1 : arg (airyRot1 z) = arg z - 2 * π / 3 := by
  rw [airyRot1, airy_arg_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring

theorem arg_airyRot2 : arg (airyRot2 z) = arg z - 4 * π / 3 := by
  rw [airyRot2, airy_arg_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]; ring

theorem airyZeta_airyRot1 : airyZeta (airyRot1 z) = -airyZeta z := by
  rw [airyRot1, airyZeta_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show (3 / 2 : ℂ) * ((-(2 * π / 3) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
    exp_pi_mul_I]
  ring

theorem airyZeta_airyRot2 : airyZeta (airyRot2 z) = airyZeta z := by
  rw [airyRot2, airyZeta_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show (3 / 2 : ℂ) * ((-(4 * π / 3) : ℝ) : ℂ) * I = -(2 * π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

theorem cpow_airyRot2 : airyRot2 z ^ (1 / 4 : ℂ) = z ^ (1 / 4 : ℂ) * cexp (-(π * I / 3)) := by
  rw [airyRot2, cpow_rot hz (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  congr 2; push_cast; ring

theorem abs_arg_airyRot1 : |arg (airyRot1 z)| < π / 3 := by
  rw [arg_airyRot1 hz h1 h2, abs_lt]; constructor <;> linarith [Real.pi_pos]

theorem abs_arg_airyRot2 : |arg (airyRot2 z)| ≤ 2 * π / 3 := by
  rw [arg_airyRot2 hz h1 h2, abs_le]; constructor <;> linarith [Real.pi_pos]

omit hz in
theorem cos_row3_neg : Real.cos (3 / 2 * arg z) < 0 := by
  have : Real.cos (3 / 2 * arg z - π) > 0 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.cos_sub_pi] at this; linarith

/-- `ℜ ζ(z₁) = |ζ| |cos(3 ph z/2)| > 0`. -/
theorem re_airyZeta_airyRot1 :
    (airyZeta (airyRot1 z)).re = ‖airyZeta z‖ * |Real.cos (3 / 2 * arg z)| := by
  have h1' := abs_arg_airyRot1 hz h1 h2
  have hz1 : airyRot1 z ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  rw [← norm_mul_cos_arg, arg_airyZeta hz1 (by linarith [Real.pi_pos]), arg_airyRot1 hz h1 h2,
    airyZeta_airyRot1 hz h1 h2, norm_neg, abs_of_neg (cos_row3_neg h1 h2),
    show 3 / 2 * (arg z - 2 * π / 3) = 3 / 2 * arg z - π by ring, Real.cos_sub_pi]

end Geometry

theorem norm_airyRot1 (z : ℂ) : ‖airyRot1 z‖ = ‖z‖ := by
  rw [airyRot1, norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem norm_quarter_eq {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ (1 / 4 : ℝ) = airySA * ‖airyZeta z‖ ^ (1 / 6 : ℝ) := by
  have hn := norm_pos_iff.2 hz
  rw [norm_airyZeta_rpow, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn.le,
    airySA, ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- **The Stokes decomposition of `R_n`**: `R_n(z) = R_n(z₂) − 2√π e^{−2πi/3} z^{1/4} e^{ζ} Ai(z₁)`. -/
theorem airyAiRem_row3_eq {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ arg z) (h2 : arg z < π) (n : ℕ) :
    airyAiRem n z = airyAiRem n (airyRot2 z) - 2 * Real.sqrt π * cexp (-(2 * π * I / 3)) *
      z ^ (1 / 4 : ℂ) * cexp (airyZeta z) * airyAi (airyRot1 z) := by
  rw [airyAiRem, airyAiRem, airyZeta_airyRot2 hz h1 h2, cpow_airyRot2 hz h1 h2,
    airyAi_conn_rot z]
  have hd : cexp (2 * π * I / 3) = -cexp (-(π * I / 3)) := by
    rw [show 2 * (π : ℂ) * I / 3 = π * I + -(π * I / 3) by ring, Complex.exp_add, exp_pi_mul_I]
    ring
  rw [hd]
  ring

/-- **The Stokes decomposition of `S_n`**. -/
theorem airyAiDRem_row3_eq {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ arg z) (h2 : arg z < π) (n : ℕ) :
    airyAiDRem n z = airyAiDRem n (airyRot2 z) + 2 * Real.sqrt π * cexp (-(2 * π * I / 3)) ^ 2 *
      cexp (airyZeta z) / z ^ (1 / 4 : ℂ) * airyAiD (airyRot1 z) := by
  rw [airyAiDRem, airyAiDRem, airyZeta_airyRot2 hz h1 h2, cpow_airyRot2 hz h1 h2,
    airyAiD_conn_rot z]
  have hd : cexp (2 * π * I / 3) = -cexp (-(π * I / 3)) := by
    rw [show 2 * (π : ℂ) * I / 3 = π * I + -(π * I / 3) by ring, Complex.exp_add, exp_pi_mul_I]
    ring
  have hP3 : cexp (-(π * I / 3)) ^ 3 = -1 := by
    rw [← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * -(π * I / 3) = -(π * I) by push_cast; ring,
      Complex.exp_neg, exp_pi_mul_I]; norm_num
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hz)
  have hP : cexp (-(π * I / 3)) ≠ 0 := Complex.exp_ne_zero _
  rw [hd]
  generalize cexp (-(π * I / 3)) = P at *
  field_simp
  linear_combination (2 * (Real.sqrt π : ℂ) * cexp (airyZeta z) * airyAiD (airyRot2 z)) * hP3

/-! ### Row 3 for `2π/3 ≤ ph z < π` -/

theorem norm_cexp_neg_two_pi_third : ‖cexp (-(2 * π * I / 3))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_cpow_quarter {z : ℂ} (hz : z ≠ 0) : ‖z ^ (1 / 4 : ℂ)‖ = ‖z‖ ^ (1 / 4 : ℝ) := by
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, bess_norm_cpow_real hz]

theorem dlmf_9_7_17_Ai_row3_pos {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ arg z) (h2 : arg z < π)
    (n : ℕ) :
    ‖airyAiRem n z‖ ≤ airyU n / ‖airyZeta z‖ ^ n *
      (Real.sqrt (2 * π * ((n : ℝ) + 1 / 6)) / |Real.cos (3 / 2 * arg z)| ^ ((n : ℝ) + 1 / 6) +
        airyChi ((n : ℝ) + 1 / 6) + 1) := by
  set ρ := ‖airyZeta z‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 (airyZeta_ne_zero hz)
  set co := |Real.cos (3 / 2 * arg z)| with hcodef
  have hco : 0 < co := abs_pos.2 (cos_row3_neg h1 h2).ne
  have hz1 : airyRot1 z ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  have hz2 : airyRot2 z ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  have hre := re_airyZeta_airyRot1 hz h1 h2
  rw [← hρdef, ← hcodef] at hre
  have hrepos : 0 < (airyZeta (airyRot1 z)).re := by rw [hre]; positivity
  have hA := airyAi_zOf hrepos
  rw [zOf_airyZeta (by have := abs_arg_airyRot1 hz h1 h2; linarith [Real.pi_pos])] at hA
  have hc1L : 0 < Airy.c₁ / lapL := by have := lapL_pos; have := Airy.c₁_pos; positivity
  have hAn : ‖airyAi (airyRot1 z)‖ ≤ Airy.c₁ / lapL * lapM 0 (ρ * co) := by
    rw [hA, norm_mul, norm_real, Real.norm_of_nonneg hc1L.le, ← hre]
    exact mul_le_mul_of_nonneg_left (norm_cLapM_le 0 hrepos) hc1L.le
  have hreζ : (airyZeta z).re = -(ρ * co) := by
    rw [← hre, airyZeta_airyRot1 hz h1 h2, neg_re, neg_neg]
  have hT : ‖2 * Real.sqrt π * cexp (-(2 * π * I / 3)) * z ^ (1 / 4 : ℂ) * cexp (airyZeta z) *
      airyAi (airyRot1 z)‖ ≤ 2 * Real.sqrt π * (airySA * ρ ^ (1 / 6 : ℝ)) *
        Real.exp (-(ρ * co)) * (Airy.c₁ / lapL * lapM 0 (ρ * co)) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_neg_two_pi_third,
      norm_cpow_quarter hz, norm_quarter_eq hz, Complex.norm_exp, hreζ, norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_ofNat, mul_one]
    have := airySA_pos
    gcongr
  have hR2 := dlmf_9_7_17_Ai_chi hz2 (abs_arg_airyRot2 hz h1 h2) n
  rw [airyZeta_airyRot2 hz h1 h2] at hR2
  have hS := stokes_Ai_le hρ hco n
  rw [airyAiRem_row3_eq hz h1 h2]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (airyChi ((n : ℝ) + 1 / 6) + 1) * airyU n / ρ ^ n +
        Real.sqrt (2 * π * ((n : ℝ) + 1 / 6)) / co ^ ((n : ℝ) + 1 / 6) * (airyU n / ρ ^ n) :=
      add_le_add hR2 (hT.trans hS)
    _ = _ := by ring

theorem dlmf_9_7_17_AiD_row3_pos {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ arg z) (h2 : arg z < π)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ |airyV n| / ‖airyZeta z‖ ^ n *
      (Real.sqrt (2 * π * n) / |Real.cos (3 / 2 * arg z)| ^ (n : ℝ) + airyChi n + 1) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set ρ := ‖airyZeta z‖ with hρdef
  have hρ : 0 < ρ := norm_pos_iff.2 (airyZeta_ne_zero hz)
  set co := |Real.cos (3 / 2 * arg z)| with hcodef
  have hco : 0 < co := abs_pos.2 (cos_row3_neg h1 h2).ne
  have hz1 : airyRot1 z ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  have hz2 : airyRot2 z ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  have hre := re_airyZeta_airyRot1 hz h1 h2
  rw [← hρdef, ← hcodef] at hre
  set X := ρ * co with hX
  have hrepos : 0 < (airyZeta (airyRot1 z)).re := by rw [hre]; positivity
  set ζ₁ := airyZeta (airyRot1 z) with hζ₁
  have hnζ₁ : ‖ζ₁‖ = ρ := by rw [hζ₁, airyZeta_airyRot1 hz h1 h2, norm_neg]
  have hζ₁0 : ζ₁ ≠ 0 := fun h => by rw [h] at hrepos; simp at hrepos
  have hA := airyAiD_zOf hrepos
  rw [zOf_airyZeta (by have := abs_arg_airyRot1 hz h1 h2; linarith [Real.pi_pos])] at hA
  have hc1L : 0 < Airy.c₁ / lapL := by have := lapL_pos; have := Airy.c₁_pos; positivity
  -- the bracket
  set B := Real.Gamma (1 / 6) * lapPhi 0 + 1 / Real.Gamma (5 / 6) *
    ∫ q, mixK q * Real.exp (-(X * mixC q)) ∂mixNu with hB
  have hF : ρ ^ (1 / 6 : ℝ) * ‖cLapF ζ₁‖ ≤ B := by
    have h := cpow_mul_cLapF hrepos
    have hn6 : ‖ζ₁ ^ (1 / 6 : ℂ)‖ = ρ ^ (1 / 6 : ℝ) := by
      rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; ring, bess_norm_cpow_real hζ₁0, hnζ₁]
    have hφ0 := lapPhi_nonneg (le_refl (0 : ℝ))
    have hΓ6 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)
    have hG' := Real.Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)
    have hM := norm_cMix_le hrepos
    rw [hre] at hM
    calc ρ ^ (1 / 6 : ℝ) * ‖cLapF ζ₁‖ = ‖ζ₁ ^ (1 / 6 : ℂ) * cLapF ζ₁‖ := by rw [norm_mul, hn6]
      _ = _ := by rw [h]
      _ ≤ ‖((Real.Gamma (1 / 6) * lapPhi 0 : ℝ) : ℂ)‖ +
          ‖((1 / Real.Gamma (5 / 6) : ℝ) : ℂ) * cMix ζ₁‖ := norm_add_le _ _
      _ ≤ B := by
        rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), hB]
        gcongr
  have hreζ : (airyZeta z).re = -X := by
    rw [← hre, hζ₁, airyZeta_airyRot1 hz h1 h2, neg_re, neg_neg]
  have hreζ₁ : (-ζ₁).re = -X := by rw [neg_re, hre]
  have hr4 := norm_quarter_eq hz
  rw [← hρdef] at hr4
  have hr4p : 0 < ‖z‖ ^ (1 / 4 : ℝ) := by have := norm_pos_iff.2 hz; positivity
  have hhalf : ‖airyRot1 z ^ (1 / 2 : ℂ)‖ = ‖z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, bess_norm_cpow_real hz1,
      norm_airyRot1, ← Real.rpow_add (norm_pos_iff.2 hz)]
    norm_num
  have hT : ‖2 * Real.sqrt π * cexp (-(2 * π * I / 3)) ^ 2 * cexp (airyZeta z) / z ^ (1 / 4 : ℂ) *
      airyAiD (airyRot1 z)‖ ≤ 2 * Real.sqrt π * airySA * (Airy.c₁ / lapL) *
        Real.exp (-(2 * X)) * B := by
    have hnorm : ‖2 * Real.sqrt π * cexp (-(2 * π * I / 3)) ^ 2 * cexp (airyZeta z) /
        z ^ (1 / 4 : ℂ) * airyAiD (airyRot1 z)‖ = 2 * Real.sqrt π * 1 ^ 2 * Real.exp (-X) /
          ‖z‖ ^ (1 / 4 : ℝ) * (Airy.c₁ / lapL * (‖z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) *
            (Real.exp (-X) * ‖cLapF ζ₁‖))) := by
      rw [hA, cLapM_one_eq]
      simp only [norm_mul, norm_div, norm_pow, norm_neg,
        norm_cpow_quarter hz, hhalf, Complex.norm_exp, hreζ, hreζ₁, Complex.norm_real,
        Real.norm_of_nonneg hc1L.le, Complex.norm_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg π)]
      have h0 : (-(2 * (π : ℂ) * I / 3)).re = 0 := by simp
      rw [h0, Real.exp_zero]
    rw [hnorm]
    have e2 : Real.exp (-(2 * X)) = Real.exp (-X) * Real.exp (-X) := by
      rw [← Real.exp_add]; ring_nf
    rw [e2]
    calc 2 * Real.sqrt π * 1 ^ 2 * Real.exp (-X) / ‖z‖ ^ (1 / 4 : ℝ) * (Airy.c₁ / lapL *
          (‖z‖ ^ (1 / 4 : ℝ) * ‖z‖ ^ (1 / 4 : ℝ) * (Real.exp (-X) * ‖cLapF ζ₁‖)))
        = 2 * Real.sqrt π * airySA * (Airy.c₁ / lapL) * (Real.exp (-X) * Real.exp (-X)) *
            (ρ ^ (1 / 6 : ℝ) * ‖cLapF ζ₁‖) := by
          rw [hr4]; field_simp
      _ ≤ _ := by have := airySA_pos; gcongr
  have hR2 := dlmf_9_7_17_AiD_chi hz2 (abs_arg_airyRot2 hz h1 h2) hn
  rw [airyZeta_airyRot2 hz h1 h2] at hR2
  have hS := stokes_AiD_le hρ hco N
  have hv : |airyV (N + 1)| = -airyV (N + 1) := by
    have := airySMomD_eq N; have := airySMomD_nonneg N
    rw [abs_of_nonpos (by linarith)]
  rw [airyAiDRem_row3_eq hz h1 h2]
  push_cast
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (airyChi ((N : ℝ) + 1) + 1) * |airyV (N + 1)| / ρ ^ (N + 1) +
        Real.sqrt (2 * π * ((N : ℝ) + 1)) / co ^ ((N : ℝ) + 1) * (-airyV (N + 1) / ρ ^ (N + 1)) := by
      refine add_le_add ?_ (hT.trans ?_)
      · exact_mod_cast hR2
      · rw [← hX, ← hB] at hS; exact hS
    _ = _ := by rw [hv]; ring

/-! ### Conjugation and the final statements -/

theorem conj_cpow_ofReal' {z : ℂ} (hz : arg z ≠ π) (p : ℝ) : conj z ^ (p : ℂ) = conj (z ^ (p : ℂ)) := by
  rw [conj_cpow _ _ hz, conj_ofReal]

theorem conj_cpow_quarter {z : ℂ} (hz : arg z ≠ π) : conj z ^ (1 / 4 : ℂ) = conj (z ^ (1 / 4 : ℂ)) := by
  have := conj_cpow_ofReal' hz (1 / 4); push_cast at this; exact this

theorem airyZeta_conj {z : ℂ} (hz : arg z ≠ π) : airyZeta (conj z) = conj (airyZeta z) := by
  have := conj_cpow_ofReal' hz (3 / 2); push_cast at this
  rw [airyZeta, airyZeta, this, map_mul, map_div₀, map_ofNat, map_ofNat]

theorem airyAiRem_conj {z : ℂ} (hz : arg z ≠ π) (n : ℕ) :
    airyAiRem n (conj z) = conj (airyAiRem n z) := by
  rw [airyAiRem, airyAiRem, conj_cpow_quarter hz, airyZeta_conj hz, airyAi_conj,
    Complex.exp_conj]
  simp only [map_sub, map_mul, map_sum, map_div₀, map_pow, map_neg, map_one, conj_ofReal,
    map_ofNat]

theorem airyAiDRem_conj {z : ℂ} (hz : arg z ≠ π) (n : ℕ) :
    airyAiDRem n (conj z) = conj (airyAiDRem n z) := by
  rw [airyAiDRem, airyAiDRem, conj_cpow_quarter hz, airyZeta_conj hz, airyAiD_conj,
    Complex.exp_conj]
  simp only [map_sub, map_mul, map_sum, map_div₀, map_pow, map_neg, map_one, conj_ofReal,
    map_ofNat]

/-- Reduction of `ph z ≤ −2π/3` to `ph z ≥ 2π/3` by conjugation. -/
theorem row3_conj_reduce {z : ℂ} (h1 : 2 * π / 3 ≤ |arg z|) (h2 : |arg z| < π) (ha : arg z < 0) :
    2 * π / 3 ≤ arg (conj z) ∧ arg (conj z) < π ∧ conj (conj z) = z ∧ arg (conj z) ≠ π ∧
      Real.cos (3 / 2 * arg (conj z)) = Real.cos (3 / 2 * arg z) := by
  have hne : arg z ≠ π := by linarith [Real.pi_pos]
  have hc : arg (conj z) = -arg z := by rw [arg_conj]; simp [hne]
  rw [abs_of_neg ha] at h1 h2
  refine ⟨by rw [hc]; linarith, by rw [hc]; linarith, conj_conj z, by rw [hc]; linarith, ?_⟩
  rw [hc, show 3 / 2 * -arg z = -(3 / 2 * arg z) by ring, Real.cos_neg]

/-- **DLMF 9.7.17, row 3 for (9.7.5)** (`σ = 1/6`, all `n ≥ 0`): for `2π/3 ≤ |ph z| < π`,
`|R_n(z)| ≤ (u_n/|ζ|ⁿ)(√(2π(n + 1/6))/|cos ph ζ|^{n+1/6} + χ(n + 1/6) + 1)`, `ph ζ = (3/2) ph z`. -/
theorem dlmf_9_7_17_Ai_row3 {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ |arg z|) (h2 : |arg z| < π)
    (n : ℕ) :
    ‖airyAiRem n z‖ ≤ airyU n / ‖airyZeta z‖ ^ n *
      (Real.sqrt (2 * π * ((n : ℝ) + 1 / 6)) / |Real.cos (3 / 2 * arg z)| ^ ((n : ℝ) + 1 / 6) +
        airyChi ((n : ℝ) + 1 / 6) + 1) := by
  rcases le_or_gt 0 (arg z) with ha | ha
  · rw [abs_of_nonneg ha] at h1 h2
    exact dlmf_9_7_17_Ai_row3_pos hz h1 h2 n
  obtain ⟨g1, g2, gc, gne, gcos⟩ := row3_conj_reduce h1 h2 ha
  have hne : arg z ≠ π := by intro hpi; rw [abs_lt] at h2; linarith
  have h := dlmf_9_7_17_Ai_row3_pos (z := conj z) (by simpa using hz) g1 g2 n
  rw [gcos, airyZeta_conj hne, RCLike.norm_conj, airyAiRem_conj hne, RCLike.norm_conj] at h
  exact h

/-- **DLMF 9.7.17, row 3 for (9.7.6)** (`σ = 0`, `n ≥ 1`): for `2π/3 ≤ |ph z| < π`,
`|S_n(z)| ≤ (|v_n|/|ζ|ⁿ)(√(2πn)/|cos ph ζ|ⁿ + χ(n) + 1)`. -/
theorem dlmf_9_7_17_AiD_row3 {z : ℂ} (hz : z ≠ 0) (h1 : 2 * π / 3 ≤ |arg z|) (h2 : |arg z| < π)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖airyAiDRem n z‖ ≤ |airyV n| / ‖airyZeta z‖ ^ n *
      (Real.sqrt (2 * π * n) / |Real.cos (3 / 2 * arg z)| ^ (n : ℝ) + airyChi n + 1) := by
  rcases le_or_gt 0 (arg z) with ha | ha
  · rw [abs_of_nonneg ha] at h1 h2
    exact dlmf_9_7_17_AiD_row3_pos hz h1 h2 hn
  obtain ⟨g1, g2, gc, gne, gcos⟩ := row3_conj_reduce h1 h2 ha
  have hne : arg z ≠ π := by intro hpi; rw [abs_lt] at h2; linarith
  have h := dlmf_9_7_17_AiD_row3_pos (z := conj z) (by simpa using hz) g1 g2 hn
  rw [gcos, airyZeta_conj hne, RCLike.norm_conj, airyAiDRem_conj hne, RCLike.norm_conj] at h
  exact h

end Azurite.DLMF
