/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section10Laplace
public import Azurite.Texts.DLMF.Chapter9.Section8Mono
public import Azurite.Texts.DLMF.Chapter8.Section12T
public import Azurite.Texts.DLMF.Chapter8.Section12Asymp
public import Azurite.Texts.DLMF.Chapter5.Section9Trig

@[expose] public section

/-!
# DLMF §9.10(v): Laplace transforms on the negative axis — growth bounds

For a real solution `A` of Airy's equation bounded on `(−∞, 0]` (`Ai`, `Bi`: `|A| ≤ M ≤ M(0)`), put
`f(t) = A(−t)`, so `f″ = −tf`. The energy `H = f′² + t f²` has `H′ = f² ≤ B²`, hence
`f′(t)² ≤ H(0) + B² t`: both `f` and `f′` grow at most like `1 + t`.
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

/-- `|Ai(x)|, |Bi(x)| ≤ M(0)` for `x ≤ 0` (`M` is increasing). -/
theorem airyM_le_zero {x : ℝ} (hx : x ≤ 0) : airyM x ≤ airyM 0 := by
  have hd : ∀ y, HasDerivAt airyM (deriv airyM y) y := fun y => by
    refine (differentiableAt_of_deriv_ne_zero (deriv_airyM_pos y).ne').hasDerivAt
  have hm : Monotone airyM := monotone_of_deriv_nonneg
    (fun y => (hd y).differentiableAt) (fun y => (deriv_airyM_pos y).le)
  exact hm hx

/-- **Energy bound**: if `A″ = xA` and `|A| ≤ B` on `(−∞, 0]`, then `A′(−t)² ≤ A′(0)² + B² t`. -/
theorem airy_neg_deriv_sq_le {A AD : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (AD x) x)
    (hAD : ∀ x, HasDerivAt AD (x * A x) x) {B : ℝ} (hB : ∀ x ≤ 0, |A x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    AD (-t) ^ 2 ≤ AD 0 ^ 2 + B ^ 2 * t := by
  set H : ℝ → ℝ := fun t => AD (-t) ^ 2 + t * A (-t) ^ 2 - B ^ 2 * t with hH
  have hHd : ∀ t, HasDerivAt H (A (-t) ^ 2 - B ^ 2) t := fun t => by
    have h1 := (hAD (-t)).comp t (hasDerivAt_neg t)
    have h2 := (hA (-t)).comp t (hasDerivAt_neg t)
    have := ((h1.pow 2).add ((hasDerivAt_id t).mul (h2.pow 2))).sub
      ((hasDerivAt_id t).const_mul (B ^ 2))
    refine this.congr_deriv ?_
    simp only [Function.comp, id, Pi.pow_apply]; push_cast; ring
  have hanti : AntitoneOn H (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s _ => (hHd s).continuousAt.continuousWithinAt)
      (fun s _ => (hHd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hHd s).deriv]
        have := hB (-s) (by linarith [show 0 < s from hs])
        have h0 : 0 ≤ |A (-s)| := abs_nonneg _
        nlinarith [sq_abs (A (-s))])
  have h := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show t ∈ Ici 0 from ht) ht
  simp only [hH, neg_zero, zero_mul, add_zero, mul_zero, sub_zero] at h
  nlinarith [mul_nonneg ht (sq_nonneg (A (-t)))]

theorem airyAi_neg_bound {t : ℝ} (ht : 0 ≤ t) : |Airy.Ai (-t)| ≤ airyM 0 :=
  (airyM_envelope (-t)).1.trans (airyM_le_zero (by linarith))

theorem airyBi_neg_bound {t : ℝ} (ht : 0 ≤ t) : |Airy.Bi (-t)| ≤ airyM 0 :=
  (airyM_envelope (-t)).2.trans (airyM_le_zero (by linarith))

/-! ### Generic Laplace transform on the negative axis -/

section Generic

variable {A AD : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (AD x) x) (hAD : ∀ x, HasDerivAt AD (x * A x) x)
  {B : ℝ} (hB : ∀ x ≤ 0, |A x| ≤ B)

include hA hAD hB in
/-- `|A(−t)|, |A′(−t)| ≤ C(1 + t)` with `C = |A′(0)| + B + 1`. -/
theorem airy_neg_growth {t : ℝ} (ht : 0 ≤ t) :
    |A (-t)| ≤ (|AD 0| + B + 1) * (1 + t) ∧ |AD (-t)| ≤ (|AD 0| + B + 1) * (1 + t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  have h1 := hB (-t) (by linarith)
  have h2 := airy_neg_deriv_sq_le hA hAD hB ht
  have hAD0 := abs_nonneg (AD 0)
  refine ⟨by nlinarith, ?_⟩
  have h3 : |AD (-t)| ^ 2 ≤ ((|AD 0| + B + 1) * (1 + t)) ^ 2 := by
    rw [sq_abs]
    refine h2.trans ?_
    have hX : |AD 0| + B * (1 + t) ≤ (|AD 0| + B + 1) * (1 + t) := by nlinarith
    have hX0 : 0 ≤ |AD 0| + B * (1 + t) := by positivity
    have h4 : (|AD 0| + B * (1 + t)) ^ 2 ≤ ((|AD 0| + B + 1) * (1 + t)) ^ 2 :=
      pow_le_pow_left₀ hX0 hX 2
    nlinarith [sq_abs (AD 0), mul_nonneg hB0 ht, mul_nonneg (mul_nonneg hB0 hB0) ht,
      mul_nonneg (mul_nonneg hB0 hB0) (sq_nonneg t), mul_nonneg hAD0 (mul_nonneg hB0 (by linarith : (0 : ℝ) ≤ 1 + t))]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h3

/-- The dominating function `C(t^k + t^{k+1}) e^{−σt}`. -/
noncomputable def negLapBound (C σ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  C * (t ^ k * Real.exp (-(σ * t)) + t ^ (k + 1) * Real.exp (-(σ * t)))

theorem integrableOn_negLapBound (C : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    IntegrableOn (negLapBound C σ k) (Ioi 0) :=
  ((integrableOn_pow_mul_exp_neg_mul k hσ).add (integrableOn_pow_mul_exp_neg_mul (k + 1) hσ)).const_mul C

theorem norm_cexp_neg_mul_le_re {p : ℂ} {σ : ℝ} (hσ : σ ≤ p.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(p * t))‖ ≤ Real.exp (-(σ * t)) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  simp only [neg_re, re_mul_ofReal]
  nlinarith

include hA hAD hB in
theorem norm_negLap_le {p : ℂ} {σ : ℝ} (hσ : σ ≤ p.re) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ k * cexp (-(p * t)) * (A (-t) : ℂ)‖ ≤ negLapBound (|AD 0| + B + 1) σ k t ∧
      ‖(t : ℂ) ^ k * cexp (-(p * t)) * (AD (-t) : ℂ)‖ ≤ negLapBound (|AD 0| + B + 1) σ k t := by
  obtain ⟨g1, g2⟩ := airy_neg_growth hA hAD hB ht
  have he := norm_cexp_neg_mul_le_re hσ ht
  have hC : 0 ≤ |AD 0| + B + 1 := by
    have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  have key : ∀ y : ℝ, |y| ≤ (|AD 0| + B + 1) * (1 + t) →
      ‖(t : ℂ) ^ k * cexp (-(p * t)) * (y : ℂ)‖ ≤ negLapBound (|AD 0| + B + 1) σ k t := fun y hy => by
    rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg ht, Real.norm_eq_abs]
    unfold negLapBound
    calc t ^ k * ‖cexp (-(p * t))‖ * |y| ≤ t ^ k * Real.exp (-(σ * t)) *
        ((|AD 0| + B + 1) * (1 + t)) := by gcongr
      _ = _ := by ring
  exact ⟨key _ g1, key _ g2⟩

/-- `K(p) = ∫₀^∞ e^{−pt} A(−t) dt`. -/
noncomputable def negLap (A : ℝ → ℝ) (p : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * (A (-t) : ℂ)

theorem continuous_of_hasDerivAt' {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (h x).continuousAt

include hA hAD hB in
theorem integrableOn_negLap {p : ℂ} (hp : 0 < p.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-(p * t)) * (A (-t) : ℂ)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-(p * t)) * (AD (-t) : ℂ)) (Ioi 0) := by
  have hcA := continuous_of_hasDerivAt' hA
  have hcD := continuous_of_hasDerivAt' hAD
  refine ⟨(integrableOn_negLapBound _ hp k).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t (ht : 0 < t) => (norm_negLap_le hA hAD hB le_rfl k ht.le).1)),
    (integrableOn_negLapBound _ hp k).mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t (ht : 0 < t) => (norm_negLap_le hA hAD hB le_rfl k ht.le).2))⟩
  · exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k * cexp (-(p * t))).mul
      (continuous_ofReal.comp (hcA.comp continuous_neg))).aestronglyMeasurable
  · exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k * cexp (-(p * t))).mul
      (continuous_ofReal.comp (hcD.comp continuous_neg))).aestronglyMeasurable

include hA hAD hB in
theorem hasDerivAt_negLap {p₀ : ℂ} (hp₀ : 0 < p₀.re) :
    HasDerivAt (negLap A) (-∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(p₀ * t)) * (A (-t) : ℂ)) p₀ := by
  set σ := p₀.re / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hint0 := (integrableOn_negLap hA hAD hB hp₀ 0).1
  simp only [pow_zero, one_mul] at hint0
  have hball : ∀ q ∈ Metric.ball p₀ σ, σ ≤ q.re := fun q hq => by
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have := abs_le.1 ((abs_re_le_norm (q - p₀)).trans hq.le)
    rw [sub_re] at this; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun q (t : ℝ) => cexp (-(q * t)) * (A (-t) : ℂ))
    (F' := fun q (t : ℝ) => -((t : ℂ) * cexp (-(q * t)) * (A (-t) : ℂ)))
    (bound := negLapBound (|AD 0| + B + 1) σ 1) (s := Metric.ball p₀ σ)
    (Metric.ball_mem_nhds p₀ hσ0)
    (eventually_of_mem (Metric.ball_mem_nhds p₀ hσ0) fun q hq => by
      have := (integrableOn_negLap hA hAD hB (lt_of_lt_of_le hσ0 (hball q hq)) 0).1
      exact (this.congr_fun (fun t _ => by simp) measurableSet_Ioi).aestronglyMeasurable)
    hint0
    ((integrableOn_negLap hA hAD hB hp₀ 1).1.neg.congr_fun (fun t _ => by simp) measurableSet_Ioi
      |>.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) q hq => by
      rw [norm_neg]
      have := (norm_negLap_le hA hAD hB (hball q hq) 1 ht.le).1
      simpa using this))
    (integrableOn_negLapBound _ hσ0 1)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) q _ => by
      have := ((hasDerivAt_id q).mul_const (t : ℂ)).neg.cexp.mul_const (A (-t) : ℂ)
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply, id]; ring))
  rw [integral_neg] at h
  exact h.2

theorem tendsto_pow_mul_exp_neg_mul_atTop (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-(σ * t))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hσ)
  have h2 := h.const_mul (1 / σ ^ k)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp, id]
  rw [mul_pow]; field_simp

theorem tendsto_negLapBound (C : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Tendsto (negLapBound C σ k) atTop (𝓝 0) := by
  have := ((tendsto_pow_mul_exp_neg_mul_atTop k hσ).add
    (tendsto_pow_mul_exp_neg_mul_atTop (k + 1) hσ)).const_mul C
  rw [add_zero, mul_zero] at this
  exact this

include hA hAD hB in
/-- `∫₀^∞ t e^{−pt} A(−t) dt = −A′(0) + pA(0) − p² K(p)`. -/
theorem integral_mul_negLap {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(p * t)) * (A (-t) : ℂ) =
      -(AD 0 : ℂ) + p * A 0 - p ^ 2 * negLap A p := by
  have hcA := continuous_of_hasDerivAt' hA
  have hcD := continuous_of_hasDerivAt' hAD
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => cexp (-(p * t))) (-p * cexp (-(p * t))) t :=
    fun t _ => by
      have := ((hasDerivAt_id (t : ℂ)).const_mul p).neg.cexp.comp_ofReal
      refine this.congr_deriv ?_; simp; ring
  have hv1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(AD (-t) : ℂ)) (-((t : ℂ) * A (-t))) t :=
    fun t _ => by
      have := ((hAD (-t)).comp t (hasDerivAt_neg t)).ofReal_comp.neg
      refine this.congr_deriv ?_; simp
  have hv2 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (A (-t) : ℂ)) (-(AD (-t) : ℂ)) t :=
    fun t _ => by
      have := ((hA (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
      refine this.congr_deriv ?_; push_cast; ring
  have hlim : ∀ f : ℝ → ℂ, (∀ t : ℝ, 0 ≤ t →
      ‖cexp (-(p * (t : ℂ))) * f t‖ ≤ negLapBound (|AD 0| + B + 1) p.re 0 t) →
      Tendsto (fun t : ℝ => cexp (-(p * t)) * f t) atTop (𝓝 0) := fun f hf => by
    have hb : ∀ᶠ t : ℝ in atTop, ‖cexp (-(p * (t : ℂ))) * f t‖ ≤ negLapBound (|AD 0| + B + 1) p.re 0 t := by
      filter_upwards [eventually_ge_atTop 0] with t ht using hf t ht
    exact squeeze_zero_norm' hb (tendsto_negLapBound _ hp 0)
  have hlimA : Tendsto (fun t : ℝ => cexp (-(p * t)) * (A (-t) : ℂ)) atTop (𝓝 0) := by
    refine hlim _ fun t ht => ?_
    have := (norm_negLap_le hA hAD hB (le_refl p.re) 0 ht).1
    simpa only [pow_zero, one_mul] using this
  have hlimD : Tendsto (fun t : ℝ => cexp (-(p * t)) * -(AD (-t) : ℂ)) atTop (𝓝 0) := by
    refine hlim _ fun t ht => ?_
    have := (norm_negLap_le hA hAD hB (le_refl p.re) 0 ht).2
    rw [mul_neg, norm_neg]; simpa only [pow_zero, one_mul] using this
  have hz : ∀ f : ℝ → ℂ, Continuous f →
      Tendsto (fun t : ℝ => cexp (-(p * t)) * f t) (𝓝[>] 0) (𝓝 (f 0)) := fun f hf => by
    have := ((by fun_prop : Continuous fun t : ℝ => cexp (-(p * t))).mul hf).tendsto 0
    have h' := this.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [Pi.mul_apply, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h'
    exact h'
  obtain ⟨i0A, i0D⟩ := integrableOn_negLap hA hAD hB hp 0
  obtain ⟨i1A, -⟩ := integrableOn_negLap hA hAD hB hp 1
  have hi1a : IntegrableOn (fun t : ℝ => cexp (-(p * t)) * (-((t : ℂ) * A (-t)))) (Ioi 0) :=
    (show IntegrableOn (fun t : ℝ => -1 * ((t : ℂ) ^ 1 * cexp (-(p * t)) * (A (-t) : ℂ))) (Ioi 0) volume
      from i1A.const_mul (-1)).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hi1b : IntegrableOn (fun t : ℝ => -p * cexp (-(p * t)) * -(AD (-t) : ℂ)) (Ioi 0) :=
    (show IntegrableOn (fun t : ℝ => p * ((t : ℂ) ^ 0 * cexp (-(p * t)) * (AD (-t) : ℂ))) (Ioi 0) volume
      from i0D.const_mul p).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hi2a : IntegrableOn (fun t : ℝ => cexp (-(p * t)) * -(AD (-t) : ℂ)) (Ioi 0) :=
    (show IntegrableOn (fun t : ℝ => -1 * ((t : ℂ) ^ 0 * cexp (-(p * t)) * (AD (-t) : ℂ))) (Ioi 0) volume
      from i0D.const_mul (-1)).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hi2b : IntegrableOn (fun t : ℝ => -p * cexp (-(p * t)) * (A (-t) : ℂ)) (Ioi 0) :=
    (show IntegrableOn (fun t : ℝ => -p * ((t : ℂ) ^ 0 * cexp (-(p * t)) * (A (-t) : ℂ))) (Ioi 0) volume
      from i0A.const_mul (-p)).congr_fun (fun t _ => by ring) measurableSet_Ioi
  have h1 := integral_Ioi_mul_deriv_eq_deriv_mul hu hv1 hi1a hi1b
    (hz _ (continuous_ofReal.comp (hcD.comp continuous_neg)).neg) hlimD
  have h2 := integral_Ioi_mul_deriv_eq_deriv_mul hu hv2 hi2a hi2b
    (hz _ (continuous_ofReal.comp (hcA.comp continuous_neg))) hlimA
  have e1 : ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(p * t)) * (A (-t) : ℂ) =
      -∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * (-((t : ℂ) * A (-t))) := by
    rw [← integral_neg]; congr 1; funext t; ring
  have e2 : ∫ t in Ioi (0 : ℝ), -p * cexp (-(p * t)) * -(AD (-t) : ℂ) =
      -p * ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * -(AD (-t) : ℂ) := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  have e3 : ∫ t in Ioi (0 : ℝ), -p * cexp (-(p * t)) * (A (-t) : ℂ) = -p * negLap A p := by
    rw [negLap, ← integral_const_mul]; congr 1; funext t; ring
  rw [e1, h1, e2, h2, e3]
  simp only [neg_zero]
  ring

/-- `w(p) = 3 ln p − ln 3`, a logarithm of `p³/3` (continuous on `ℜp > 0`). -/
noncomputable def airyLapW (p : ℂ) : ℂ := 3 * log p - log 3

theorem cexp_airyLapW {p : ℂ} (hp : p ≠ 0) : cexp (airyLapW p) = p ^ 3 / 3 := by
  rw [airyLapW, Complex.exp_sub, show 3 * log p = (3 : ℕ) * log p by norm_num, Complex.exp_natCast_mul,
    exp_log hp, exp_log (by norm_num)]

theorem cexp_third_airyLapW {p : ℂ} (hp : p ≠ 0) :
    cexp (1 / 3 * airyLapW p) = p * (3 : ℂ) ^ (-(1 / 3 : ℂ)) := by
  rw [airyLapW, cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0), ← exp_log hp, ← Complex.exp_add,
    exp_log hp]
  congr 1; ring

theorem cexp_twothird_airyLapW {p : ℂ} (hp : p ≠ 0) :
    cexp (2 / 3 * airyLapW p) = p ^ 2 * (3 : ℂ) ^ (-(2 / 3 : ℂ)) := by
  rw [airyLapW, cpow_def_of_ne_zero (by norm_num : (3 : ℂ) ≠ 0),
    show p ^ 2 = cexp (2 * log p) by rw [show 2 * log p = (2 : ℕ) * log p by norm_num,
      Complex.exp_natCast_mul, exp_log hp], ← Complex.exp_add]
  congr 1; ring

theorem re_pos_mem_slitPlane {p : ℂ} (hp : 0 < p.re) : p ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hp)

theorem hasDerivAt_airyLapW {p : ℂ} (hp : 0 < p.re) : HasDerivAt airyLapW (3 / p) p := by
  have := ((hasDerivAt_log (re_pos_mem_slitPlane hp)).const_mul 3).sub_const (log 3)
  refine this.congr_deriv ?_; field_simp

/-- The candidate `e^{p³/3}(−A′(0) 3^{−2/3} Γ(1/3, e^w) + A(0) 3^{−1/3} Γ(2/3, e^w))`. -/
noncomputable def negLapR (a0 a1 : ℝ) (p : ℂ) : ℂ :=
  cexp (p ^ 3 / 3) * (-(a1 : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) * incGammaUpperW (1 / 3) (airyLapW p) +
    (a0 : ℂ) * (3 : ℂ) ^ (-(1 / 3 : ℂ)) * incGammaUpperW (2 / 3) (airyLapW p))

theorem hasDerivAt_negLapR (a0 a1 : ℝ) {p : ℂ} (hp : 0 < p.re) :
    HasDerivAt (negLapR a0 a1) (a1 - p * a0 + p ^ 2 * negLapR a0 a1 p) p := by
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_re] at hp; exact lt_irrefl _ hp
  have hw := hasDerivAt_airyLapW hp
  have h1 := (hasDerivAt_incGammaUpperW (1 / 3) (airyLapW p)).comp p hw
  have h2 := (hasDerivAt_incGammaUpperW (2 / 3) (airyLapW p)).comp p hw
  have he : HasDerivAt (fun p : ℂ => cexp (p ^ 3 / 3)) (cexp (p ^ 3 / 3) * p ^ 2) p := by
    have := ((hasDerivAt_pow 3 p).div_const 3).cexp
    refine this.congr_deriv ?_; push_cast; ring
  have h := he.mul (((h1.const_mul (-(a1 : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ)))).add
    (h2.const_mul ((a0 : ℂ) * (3 : ℂ) ^ (-(1 / 3 : ℂ))))))
  refine h.congr_deriv ?_
  rw [cexp_airyLapW hp0, cexp_third_airyLapW hp0, cexp_twothird_airyLapW hp0, negLapR]
  have hE : cexp (p ^ 3 / 3) * cexp (-(p ^ 3 / 3)) = 1 := by rw [← Complex.exp_add]; simp
  have h3 : (3 : ℂ) ^ (-(2 / 3 : ℂ)) * (3 : ℂ) ^ (-(1 / 3 : ℂ)) = 1 / 3 := by
    rw [← cpow_add _ _ (by norm_num)]; norm_num [cpow_neg_one]
  have h3' : (3 : ℂ) ^ (-(1 / 3 : ℂ)) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) = 1 / 3 := by rw [mul_comm, h3]
  simp only [Pi.add_apply, Function.comp]
  field_simp
  linear_combination (3 * cexp (p ^ 3 / 3) * cexp (-(p ^ 3 / 3)) * ((a1 : ℂ) - p * a0)) * h3 +
    ((a1 : ℂ) - p * a0) * hE

theorem airyLapW_ofReal {x : ℝ} (hx : 0 < x) : airyLapW x = log ((x : ℂ) ^ 3 / 3) := by
  have h1 : log (x : ℂ) = (Real.log x : ℂ) := (ofReal_log hx.le).symm
  have h2 : log (3 : ℂ) = (Real.log 3 : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]; exact (ofReal_log (by norm_num)).symm
  have h3 : log ((x : ℂ) ^ 3 / 3) = (Real.log (x ^ 3 / 3) : ℂ) := by
    rw [show ((x : ℂ) ^ 3 / 3) = ((x ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact (ofReal_log (by positivity)).symm
  rw [airyLapW, h1, h2, h3, Real.log_div (by positivity) (by norm_num), Real.log_pow]
  push_cast; ring

theorem tendsto_incGammaUpperW_airyLapW (a : ℂ) :
    Tendsto (fun x : ℝ => incGammaUpperW a (airyLapW x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 3 / 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  have h := (tendsto_incGammaUpper_atTop a).comp h1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  rw [airyLapW_ofReal hx, incGammaUpperW_log a (by
    rw [show ((x : ℂ) ^ 3 / 3) = ((x ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.2 (by positivity))]
  push_cast; rfl

include hA hAD hB in
/-- **The Laplace transform on the negative axis**: for `ℜp > 0`,
`∫₀^∞ e^{−pt} A(−t) dt = e^{p³/3}(−A′(0) 3^{−2/3} Γ(1/3, p³/3) + A(0) 3^{−1/3} Γ(2/3, p³/3))`,
`Γ(a, ·)` on the Riemann surface at `w = 3 ln p − ln 3`. -/
theorem negLap_eq {p : ℂ} (hp : 0 < p.re) : negLap A p = negLapR (A 0) (AD 0) p := by
  set U : Set ℂ := {p | 0 < p.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  set D : ℂ → ℂ := fun p => cexp (-(p ^ 3 / 3)) * (negLap A p - negLapR (A 0) (AD 0) p) with hD
  have hDd : ∀ q ∈ U, HasDerivAt D 0 q := fun q hq => by
    have hK := hasDerivAt_negLap hA hAD hB hq
    rw [integral_mul_negLap hA hAD hB hq] at hK
    have hR := hasDerivAt_negLapR (A 0) (AD 0) hq
    have he : HasDerivAt (fun p : ℂ => cexp (-(p ^ 3 / 3))) (cexp (-(q ^ 3 / 3)) * -(q ^ 2)) q := by
      have := ((hasDerivAt_pow 3 q).div_const 3).neg.cexp
      refine this.congr_deriv ?_; simp only [Pi.neg_apply]; push_cast; ring
    have := he.mul (hK.sub hR)
    refine this.congr_deriv ?_; simp only [Pi.sub_apply]; ring
  have hdiff : DifferentiableOn ℂ D U :=
    fun q hq => (hDd q hq).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv D) 0 := fun q hq => (hDd q hq).deriv
  -- `D → 0` along the reals
  have hlim : Tendsto (fun x : ℝ => D x) atTop (𝓝 0) := by
    set M := ∫ t in Ioi (0 : ℝ), negLapBound (|AD 0| + B + 1) 1 0 t
    have hK : ∀ x : ℝ, 1 ≤ x → ‖negLap A x‖ ≤ M := fun x hx => by
      refine norm_integral_le_of_norm_le (integrableOn_negLapBound _ one_pos 0) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
      have := (norm_negLap_le hA hAD hB (p := x) (σ := 1) (by simpa using hx) 0 ht.le).1
      simpa only [pow_zero, one_mul] using this
    have he : Tendsto (fun x : ℝ => Real.exp (-(x ^ 3 / 3))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))
    have h1 : Tendsto (fun x : ℝ => cexp (-((x : ℂ) ^ 3 / 3)) * negLap A x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using he.mul_const M)
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [norm_mul, show -((x : ℂ) ^ 3 / 3) = ((-(x ^ 3 / 3) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact mul_le_mul_of_nonneg_left (hK x hx) (Real.exp_pos _).le
    have h2 : Tendsto (fun x : ℝ => cexp (-((x : ℂ) ^ 3 / 3)) * negLapR (A 0) (AD 0) x) atTop
        (𝓝 0) := by
      have := ((tendsto_incGammaUpperW_airyLapW (1 / 3)).const_mul
        (-(AD 0 : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ)))).add
        ((tendsto_incGammaUpperW_airyLapW (2 / 3)).const_mul ((A 0 : ℂ) * (3 : ℂ) ^ (-(1 / 3 : ℂ))))
      rw [mul_zero, mul_zero, add_zero] at this
      refine this.congr fun x => ?_
      rw [negLapR, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr fun x => ?_
    simp only [hD]; ring
  have hev : ∀ x : ℝ, 1 ≤ x → D x = D p := fun x hx =>
    hUo.is_const_of_deriv_eq_zero hUc hdiff hderiv (by simp [hU]; linarith) hp
  have hDp : D p = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    exact tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with x hx
                                         using (hev x hx).symm)
  have hne := Complex.exp_ne_zero (-(p ^ 3 / 3))
  have := (mul_eq_zero.1 hDp).resolve_left hne
  exact sub_eq_zero.1 this

include hA hAD hB in
theorem abs_neg_deriv_le_sqrt {t : ℝ} (ht : 1 ≤ t) : |AD (-t)| ≤ (|AD 0| + B) * Real.sqrt t := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl)
  have h := airy_neg_deriv_sq_le hA hAD hB (by linarith : (0 : ℝ) ≤ t)
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
  have h2 : AD (-t) ^ 2 ≤ ((|AD 0| + B) * Real.sqrt t) ^ 2 := by
    rw [mul_pow, hst]
    nlinarith [sq_abs (AD 0), abs_nonneg (AD 0), mul_nonneg (abs_nonneg (AD 0)) hB0]
  exact abs_le.2 (abs_le_of_sq_le_sq' h2 (by positivity))

include hA hAD hB in
/-- The improper integral `∫₀^∞ A(−t) dt` converges. -/
theorem exists_tendsto_integral_neg :
    ∃ L : ℝ, Tendsto (fun R => ∫ t in (0 : ℝ)..R, A (-t)) atTop (𝓝 L) := by
  have hcA := continuous_of_hasDerivAt' hA
  have hcD := continuous_of_hasDerivAt' hAD
  set c := |AD 0| + B
  have hc : 0 ≤ c := by have := (abs_nonneg _).trans (hB 0 le_rfl); positivity
  -- integrability of `A′(−t)/t²` on `(1, ∞)`
  have hint : IntegrableOn (fun t : ℝ => AD (-t) / t ^ 2) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos).const_mul c).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : t ≠ 0 := by have : (1 : ℝ) < t := ht; positivity
      exact ((hcD.comp continuous_neg).continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
    · have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
      have h := abs_neg_deriv_le_sqrt hA hAD hB ht.le
      have hsq : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
      rw [div_le_iff₀ (by positivity)]
      calc |AD (-t)| ≤ c * Real.sqrt t := h
        _ = c * t ^ (-(3 / 2) : ℝ) * t ^ 2 := by
            rw [hsq, mul_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
  -- `∫₁^R A(−t) = A′(−R)/R − A′(−1) + ∫₁^R A′(−t)/t²`
  have hftc : ∀ R : ℝ, 1 ≤ R → ∫ t in (1 : ℝ)..R, A (-t) =
      AD (-R) / R - AD (-1) / 1 + ∫ t in (1 : ℝ)..R, AD (-t) / t ^ 2 := fun R hR => by
    have hd : ∀ t ∈ uIcc (1 : ℝ) R, HasDerivAt (fun t => AD (-t) / t) (A (-t) - AD (-t) / t ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hR] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have := ((hAD (-t)).comp t (hasDerivAt_neg t)).div (hasDerivAt_id t) ht0
      refine this.congr_deriv ?_
      simp only [Function.comp, id]; field_simp
    have hcont : ContinuousOn (fun t => A (-t) - AD (-t) / t ^ 2) (uIcc 1 R) := by
      refine ((hcA.comp continuous_neg).continuousOn).sub ?_
      refine ((hcD.comp continuous_neg).continuousOn).div (by fun_prop) fun t ht => ?_
      rw [uIcc_of_le hR] at ht; have : (0 : ℝ) < t := by linarith [ht.1]
      positivity
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    have hiA : IntervalIntegrable (fun t => A (-t)) volume 1 R :=
      (show Continuous fun t => A (-t) from hcA.comp continuous_neg).intervalIntegrable 1 R
    have hiD : IntervalIntegrable (fun t => AD (-t) / t ^ 2) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((hcD.comp continuous_neg).continuousOn).div (by fun_prop) fun t ht => ?_
      rw [uIcc_of_le hR] at ht; have : (0 : ℝ) < t := by linarith [ht.1]
      positivity
    rw [intervalIntegral.integral_sub hiA hiD] at this
    linarith
  -- limits
  have h1 : Tendsto (fun R : ℝ => AD (-R) / R) atTop (𝓝 0) := by
    have hb : ∀ᶠ R : ℝ in atTop, ‖AD (-R) / R‖ ≤ c * (Real.sqrt R)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hR0 : 0 < R := by linarith
      have h := abs_neg_deriv_le_sqrt hA hAD hB hR
      have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hR0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
      calc |AD (-R)| ≤ c * Real.sqrt R := h
        _ = c * (Real.sqrt R)⁻¹ * R := by
            field_simp; rw [Real.sq_sqrt hR0.le]
    refine squeeze_zero_norm' hb ?_
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop)).const_mul c
    simpa using this
  have h2 := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  refine ⟨(∫ t in (0 : ℝ)..1, A (-t)) + (0 - AD (-1) / 1 + ∫ t in Ioi (1 : ℝ), AD (-t) / t ^ 2), ?_⟩
  have h3 := ((h1.sub_const (AD (-1) / 1)).add h2).const_add (∫ t in (0 : ℝ)..1, A (-t))
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hiA : ∀ a b : ℝ, IntervalIntegrable (fun t => A (-t)) volume a b := fun a b =>
    (show Continuous fun t => A (-t) from hcA.comp continuous_neg).intervalIntegrable a b
  simp only [id]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiA 0 1) (hiA 1 R), hftc R hR]

end Generic

/-! ### 9.10.15, 9.10.16 -/

theorem cpow_three_ofReal (y : ℝ) : (3 : ℂ) ^ (y : ℂ) = (((3 : ℝ) ^ y : ℝ) : ℂ) := by
  rw [ofReal_cpow (by norm_num)]; push_cast; ring_nf

theorem airy_c₂_mul_cpow : (Airy.c₂ : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) = 1 / (3 * Gamma (1 / 3)) := by
  rw [show (-(2 / 3 : ℂ)) = ((-(2 / 3) : ℝ) : ℂ) by push_cast; ring, cpow_three_ofReal,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Airy.c₂]
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
  have h : (3 : ℝ) ^ (-(1 / 3) : ℝ) * (3 : ℝ) ^ (-(2 / 3) : ℝ) = 1 / 3 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [← ofReal_mul, div_mul_eq_mul_div, h]
  push_cast; field_simp

theorem airy_c₁_mul_cpow : (Airy.c₁ : ℂ) * (3 : ℂ) ^ (-(1 / 3 : ℂ)) = 1 / (3 * Gamma (2 / 3)) := by
  rw [show (-(1 / 3 : ℂ)) = ((-(1 / 3) : ℝ) : ℂ) by push_cast; ring, cpow_three_ofReal,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Airy.c₁]
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
  have h : (3 : ℝ) ^ (-(2 / 3) : ℝ) * (3 : ℝ) ^ (-(1 / 3) : ℝ) = 1 / 3 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [← ofReal_mul, div_mul_eq_mul_div, h]
  push_cast; field_simp

theorem airyAi_neg_bounded : ∀ x ≤ (0 : ℝ), |Airy.Ai x| ≤ airyM 0 :=
  fun x hx => (airyM_envelope x).1.trans (airyM_le_zero hx)

theorem airyBi_neg_bounded : ∀ x ≤ (0 : ℝ), |Airy.Bi x| ≤ airyM 0 :=
  fun x hx => (airyM_envelope x).2.trans (airyM_le_zero hx)

/-- **DLMF 9.10.15**: `∫₀^∞ e^{−pt} Ai(−t) dt = (1/3) e^{p³/3} (Γ(1/3, p³/3)/Γ(1/3) +
Γ(2/3, p³/3)/Γ(2/3))`, `ℜp > 0`; `Γ(a, ·)` is continued along `p³/3` (logarithm `3 ln p − ln 3`). -/
theorem dlmf_9_10_15 {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * (Airy.Ai (-t) : ℂ) =
      1 / 3 * cexp (p ^ 3 / 3) * (incGammaUpperW (1 / 3) (airyLapW p) / Gamma (1 / 3) +
        incGammaUpperW (2 / 3) (airyLapW p) / Gamma (2 / 3)) := by
  have h := negLap_eq Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hp
  rw [negLap] at h
  rw [h, negLapR, Airy.AiD_zero, Airy.Ai_zero]
  push_cast
  rw [show -(-(Airy.c₂ : ℂ)) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) = (Airy.c₂ : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) by
    ring, airy_c₂_mul_cpow, airy_c₁_mul_cpow]
  ring

/-- **DLMF 9.10.16**: `∫₀^∞ e^{−pt} Bi(−t) dt = (1/√3) e^{p³/3} (Γ(2/3, p³/3)/Γ(2/3) −
Γ(1/3, p³/3)/Γ(1/3))`, `ℜp > 0`. -/
theorem dlmf_9_10_16 {p : ℂ} (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * (Airy.Bi (-t) : ℂ) =
      1 / Real.sqrt 3 * cexp (p ^ 3 / 3) * (incGammaUpperW (2 / 3) (airyLapW p) / Gamma (2 / 3) -
        incGammaUpperW (1 / 3) (airyLapW p) / Gamma (1 / 3)) := by
  have h := negLap_eq Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD airyBi_neg_bounded hp
  rw [negLap] at h
  rw [h, negLapR, Airy.BiD_zero, Airy.Bi_zero]
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  push_cast
  have e1 := airy_c₂_mul_cpow
  have e2 := airy_c₁_mul_cpow
  have hG1 : Gamma (1 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2 : Gamma (2 / 3 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [show -((Real.sqrt 3 : ℂ) * Airy.c₂) * (3 : ℂ) ^ (-(2 / 3 : ℂ)) =
      -(Real.sqrt 3 : ℂ) * ((Airy.c₂ : ℂ) * (3 : ℂ) ^ (-(2 / 3 : ℂ))) by ring,
    show (Real.sqrt 3 : ℂ) * Airy.c₁ * (3 : ℂ) ^ (-(1 / 3 : ℂ)) =
      (Real.sqrt 3 : ℂ) * ((Airy.c₁ : ℂ) * (3 : ℂ) ^ (-(1 / 3 : ℂ))) by ring, e1, e2]
  field_simp
  linear_combination (incGammaUpperW (2 / 3) (airyLapW p) * Gamma (1 / 3) -
    incGammaUpperW (1 / 3) (airyLapW p) * Gamma (2 / 3)) * hs2

/-! ### 9.10.11 (second part) and 9.10.12 -/

theorem tendsto_incGammaUpperW_airyLapW_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => incGammaUpperW a (airyLapW x)) (𝓝[>] 0) (𝓝 (Gamma a)) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 3 / 3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_pow 3).div_const (3 : ℝ)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      show 0 < x ^ 3 / 3; positivity
  have h2 := ((tendsto_incGammaLowerR_zero ha).comp h1).const_sub (Real.Gamma a)
  rw [sub_zero] at h2
  have h3 := (continuous_ofReal.tendsto _).comp h2
  rw [← Complex.Gamma_ofReal] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx3 : 0 < x ^ 3 / 3 := by positivity
  simp only [Function.comp]
  rw [airyLapW_ofReal hx, incGammaUpperW_log _ (by
    rw [show ((x : ℂ) ^ 3 / 3) = ((x ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.2 hx3),
    show ((x : ℂ) ^ 3 / 3) = ((x ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring,
    incGammaUpper_ofReal a hx3.le, ← incGammaLowerR_add_upperR ha hx3]
  push_cast; ring

/-- The improper integral `∫_{−∞}^0` equals the Abel limit of the Laplace transform. -/
theorem integral_neg_eq_of_laplace {A AD : ℝ → ℝ} (hA : ∀ x, HasDerivAt A (AD x) x)
    (hAD : ∀ x, HasDerivAt AD (x * A x) x) {B : ℝ} (hB : ∀ x ≤ 0, |A x| ≤ B) {L : ℂ}
    (hlap : Tendsto (fun ε : ℝ => negLap A ε) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..0, A t) atTop (𝓝 L.re) := by
  obtain ⟨L', hL'⟩ := exists_tendsto_integral_neg hA hAD hB
  have hcA := continuous_of_hasDerivAt' hA
  have hg : Continuous fun t : ℝ => (A (-t) : ℂ) := continuous_ofReal.comp (hcA.comp continuous_neg)
  have habel := tendsto_laplace_of_tendsto_integral (g := fun t : ℝ => (A (-t) : ℂ)) (L := L')
    hg.continuousOn (hg.integrableOn_Ioc) (fun ε hε => by
      have := (integrableOn_negLap hA hAD hB (p := ε) (by simpa using hε) 0).1
      simpa only [pow_zero, one_mul] using this)
    (by
      have := (continuous_ofReal.tendsto _).comp hL'
      refine this.congr fun R => ?_
      simp only [Function.comp]; rw [intervalIntegral.integral_ofReal])
  have hLL : (L' : ℂ) = L := tendsto_nhds_unique habel (by simpa [negLap] using hlap)
  have : L' = L.re := by rw [← hLL, ofReal_re]
  rw [← this]
  refine hL'.congr fun R => ?_
  rw [intervalIntegral.integral_comp_neg (fun t => A t)]; simp

theorem tendsto_negLap_airyAi : Tendsto (fun ε : ℝ => negLap Airy.Ai ε) (𝓝[>] 0) (𝓝 (2 / 3 : ℂ)) := by
  have h1 := tendsto_incGammaUpperW_airyLapW_zero (a := 1 / 3) (by norm_num)
  have h2 := tendsto_incGammaUpperW_airyLapW_zero (a := 2 / 3) (by norm_num)
  have he : Tendsto (fun x : ℝ => cexp ((x : ℂ) ^ 3 / 3)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) ^ 3 / 3)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hG1 : Gamma ((1 / 3 : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2 : Gamma ((2 / 3 : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h := ((he.const_mul (1 / 3 : ℂ)).mul ((h1.div_const (Gamma ((1 / 3 : ℝ) : ℂ))).add
    (h2.div_const (Gamma ((2 / 3 : ℝ) : ℂ)))))
  rw [div_self hG1, div_self hG2] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [negLap, dlmf_9_10_15 (by simpa using hx)]

/-- **DLMF 9.10.11**, second part: `∫_{−∞}^0 Ai(t) dt = 2/3` (improper). -/
theorem dlmf_9_10_11_neg : Tendsto (fun R : ℝ => ∫ t in (-R)..0, Airy.Ai t) atTop (𝓝 (2 / 3)) := by
  have hlap := tendsto_negLap_airyAi
  have := integral_neg_eq_of_laplace Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hlap
  simpa using this

/-- **DLMF 9.10.12**: `∫_{−∞}^0 Bi(t) dt = 0` (improper). -/
theorem dlmf_9_10_12 : Tendsto (fun R : ℝ => ∫ t in (-R)..0, Airy.Bi t) atTop (𝓝 0) := by
  have hlap : Tendsto (fun ε : ℝ => negLap Airy.Bi ε) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    have h1 := tendsto_incGammaUpperW_airyLapW_zero (a := 1 / 3) (by norm_num)
    have h2 := tendsto_incGammaUpperW_airyLapW_zero (a := 2 / 3) (by norm_num)
    have he : Tendsto (fun x : ℝ => cexp ((x : ℂ) ^ 3 / 3)) (𝓝[>] 0) (𝓝 1) := by
      have := ((by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) ^ 3 / 3)).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    have hG1 : Gamma ((1 / 3 : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hG2 : Gamma ((2 / 3 : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have h := ((he.const_mul (1 / Real.sqrt 3 : ℂ)).mul ((h2.div_const (Gamma ((2 / 3 : ℝ) : ℂ))).sub
      (h1.div_const (Gamma ((1 / 3 : ℝ) : ℂ)))))
    rw [div_self hG1, div_self hG2, sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [negLap, dlmf_9_10_16 (by simpa using hx)]
    push_cast; ring
  have := integral_neg_eq_of_laplace Airy.hasDerivAt_Bi Airy.hasDerivAt_BiD airyBi_neg_bounded hlap
  simpa using this

/-! ### 9.10.13 -/

theorem hasDerivAt_airyLapG_neg (p : ℂ) :
    HasDerivAt (fun p => airyLapG (-p)) (Airy.c₂ + Airy.c₁ * p + p ^ 2 * airyLapG (-p)) p := by
  have := (hasDerivAt_airyLapG' (-p)).comp p (hasDerivAt_neg p)
  refine this.congr_deriv ?_; ring

theorem hasDerivAt_negLap_airyAi {p : ℂ} (hp : 0 < p.re) :
    HasDerivAt (negLap Airy.Ai) (-Airy.c₂ - Airy.c₁ * p + p ^ 2 * negLap Airy.Ai p) p := by
  have h := hasDerivAt_negLap Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hp
  rw [integral_mul_negLap Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hp,
    Airy.AiD_zero, Airy.Ai_zero] at h
  refine h.congr_deriv ?_; push_cast; ring

/-- **DLMF 9.10.13**: `∫_{−∞}^{∞} e^{pt} Ai(t) dt = e^{p³/3}`, `ℜp > 0`. -/
theorem dlmf_9_10_13 {p : ℂ} (hp : 0 < p.re) :
    ∫ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) = cexp (p ^ 3 / 3) := by
  -- splitting at `0`
  have hIoi : IntegrableOn (fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ)) (Ioi 0) :=
    (integrableOn_laplace_airyAi (-p) 0).congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => cexp (-(p * t)) * (Airy.Ai (-t) : ℂ)) (Ioi 0) := by
    have := (integrableOn_negLap Airy.hasDerivAt_Ai Airy.hasDerivAt_AiD airyAi_neg_bounded hp 0).1
    simpa only [pow_zero, one_mul] using this
  have hIic : IntegrableOn (fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (hneg.congr_fun (fun t _ => by push_cast; ring_nf) measurableSet_Ioi)
  have hsplit : ∫ t : ℝ, cexp (p * t) * (Airy.Ai t : ℂ) = negLap Airy.Ai p + airyLapG (-p) := by
    have h := setIntegral_union (Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi hIic hIoi
    rw [Iic_union_Ioi, Measure.restrict_univ] at h
    rw [h, negLap, airyLapG]
    congr 1
    · have := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ => cexp (p * t) * (Airy.Ai t : ℂ))
      rw [neg_zero] at this
      rw [← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast; ring_nf
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring_nf
  rw [hsplit]
  -- the ODE `F′ = p²F`
  set U : Set ℂ := {p | 0 < p.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
  set D : ℂ → ℂ := fun p => cexp (-(p ^ 3 / 3)) * (negLap Airy.Ai p + airyLapG (-p)) with hD
  have hDd : ∀ q ∈ U, HasDerivAt D 0 q := fun q hq => by
    have he : HasDerivAt (fun p : ℂ => cexp (-(p ^ 3 / 3))) (cexp (-(q ^ 3 / 3)) * -(q ^ 2)) q := by
      have := ((hasDerivAt_pow 3 q).div_const 3).neg.cexp
      refine this.congr_deriv ?_; simp only [Pi.neg_apply]; push_cast; ring
    have := he.mul ((hasDerivAt_negLap_airyAi hq).add (hasDerivAt_airyLapG_neg q))
    refine this.congr_deriv ?_; simp only [Pi.add_apply]; ring
  have hdiff : DifferentiableOn ℂ D U :=
    fun q hq => (hDd q hq).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv D) 0 := fun q hq => (hDd q hq).deriv
  -- the limit at `0⁺`
  have hlim : Tendsto (fun x : ℝ => D x) (𝓝[>] 0) (𝓝 1) := by
    have he : Tendsto (fun x : ℝ => cexp (-((x : ℂ) ^ 3 / 3))) (𝓝[>] 0) (𝓝 1) := by
      have := ((by fun_prop : Continuous fun x : ℝ => cexp (-((x : ℂ) ^ 3 / 3))).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    have hG : Tendsto (fun x : ℝ => airyLapG (-(x : ℂ))) (𝓝[>] 0) (𝓝 (1 / 3)) := by
      have hc : Continuous airyLapG := continuous_iff_continuousAt.2 fun q =>
        (hasDerivAt_airyLapG' q).continuousAt
      have := ((hc.comp (continuous_neg.comp continuous_ofReal)).tendsto 0)
      simp only [Function.comp, ofReal_zero, neg_zero, airyLapG_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := he.mul (tendsto_negLap_airyAi.add hG)
    norm_num at this
    exact this
  have hDp : D p = 1 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact hUo.is_const_of_deriv_eq_zero hUc hdiff hderiv hp (by simpa [hU] using hx)
  have he : cexp (p ^ 3 / 3) * cexp (-(p ^ 3 / 3)) = 1 := by rw [← Complex.exp_add]; simp
  calc negLap Airy.Ai p + airyLapG (-p) = cexp (p ^ 3 / 3) * D p := by
        simp only [hD]; rw [← mul_assoc, he, one_mul]
    _ = cexp (p ^ 3 / 3) := by rw [hDp, mul_one]

end Azurite.DLMF




