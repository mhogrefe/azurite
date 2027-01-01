/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransContour
public import Azurite.Texts.DLMF.Chapter10.Section19TransFar
public import Azurite.Texts.DLMF.Chapter11.Section10A

@[expose] public section

/-!
# `𝐀_ν` on the Riemann surface of `ln z` (for DLMF §11.11(iii))

`angerAL ν w` is `𝐀_ν(e^w)`: by 11.10.4 with the path `0 → iy → iy + ∞`, `y = −ℑw`, on which `ℜ(e^w sinh t) → +∞`.

* `tendsto_angerPrim`: every path that ends horizontally at a height `y` with `|ℑw + y| < ½π` gives the same value (`angerAL_eq_path`).
* `differentiable_angerAL`: `angerAL (n(L)) (w(L))` is entire if `n`, `w` are; `angerAL_log`: on `|ph z| < π` it is `angerAc`; `angerAL_conj`.
* `norm_angerAL_le`: growth.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `e^{−νt − ζ sinh t}`. -/
noncomputable def angerInt (ν ζ t : ℂ) : ℂ := cexp (-(ν * t) - ζ * sinh t)

theorem differentiable_angerInt (ν ζ : ℂ) : Differentiable ℂ (angerInt ν ζ) := by unfold angerInt; fun_prop

theorem continuous_angerInt_comp (ν ζ : ℂ) {γ : ℝ → ℂ} (hγ : Continuous γ) : Continuous fun x => angerInt ν ζ (γ x) :=
  (differentiable_angerInt ν ζ).continuous.comp hγ

/-- `|e^{−νt − e^w sinh t}| ≤ e^{|ν||y| + r}e^{|ν|x − rc sinh x}`, `t = x + iy`, `x ≥ 0`, `r = |e^w|`, if `cos(ℑw + y) ≥ c`. -/
theorem norm_angerInt_le (ν w : ℂ) {x y c : ℝ} (hx : 0 ≤ x) (hc : c ≤ Real.cos (w.im + y)) :
    ‖angerInt ν (cexp w) (x + y * I)‖ ≤ Real.exp (‖ν‖ * |y| + Real.exp w.re) * Real.exp (‖ν‖ * x - Real.exp w.re * c * Real.sinh x) := by
  rw [angerInt, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  set r := Real.exp w.re with hr
  have hr0 : 0 < r := Real.exp_pos _
  have h1 : (cexp w * sinh (x + y * I)).re = r * (Real.sinh x * Real.cos (w.im + y) - Real.sin w.im * Real.sin y * Real.exp (-x)) := by
    have e1 : sinh ((x : ℂ) + y * I) = ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * I := by
      rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
    rw [e1, mul_re, Complex.exp_re, Complex.exp_im, ← hr, ← Real.cosh_sub_sinh x, Real.cos_add]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have h2 : (ν * (x + y * I)).re = ν.re * x - ν.im * y := by simp
  rw [sub_re, neg_re, h1, h2]
  have h3 : -(ν.re * x) ≤ ‖ν‖ * x := by
    have := (neg_le_abs ν.re).trans (abs_re_le_norm ν); nlinarith
  have h4 : ν.im * y ≤ ‖ν‖ * |y| := by
    calc ν.im * y ≤ |ν.im * y| := le_abs_self _
      _ = |ν.im| * |y| := abs_mul _ _
      _ ≤ _ := by gcongr; exact abs_im_le_norm ν
  have h5 : Real.sin w.im * Real.sin y * Real.exp (-x) ≤ 1 := by
    have a1 : |Real.sin w.im * Real.sin y| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one w.im, Real.abs_sin_le_one y, abs_nonneg (Real.sin w.im), abs_nonneg (Real.sin y)]
    have a2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ 1 * Real.exp (-x) := by gcongr; exact (le_abs_self _).trans a1
      _ ≤ 1 := by rwa [one_mul]
  have h6 : c * Real.sinh x ≤ Real.sinh x * Real.cos (w.im + y) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc (Real.sinh_nonneg_iff.2 hx)
  nlinarith [mul_le_mul_of_nonneg_left h5 hr0.le, mul_le_mul_of_nonneg_left h6 hr0.le]

theorem cos_ge_of_abs {a b : ℝ} (hb : |b| < π / 2) (h : |a| ≤ |b|) : Real.cos b ≤ Real.cos a := by
  rw [← Real.cos_abs a, ← Real.cos_abs b]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h

theorem cos_pos_of_abs {b : ℝ} (hb : |b| < π / 2) : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb |> fun h => ⟨by linarith [h.1], h.2⟩)

theorem norm_angerInt_shift (ν w : ℂ) {p : ℂ} (hp : 0 ≤ p.re) {x c : ℝ} (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc : c ≤ Real.cos (w.im + p.im)) :
    ‖angerInt ν (cexp w) (p + x)‖ ≤ Real.exp (‖ν‖ * (|p.im| + p.re) + Real.exp w.re) * Real.exp (‖ν‖ * x - Real.exp w.re * c * Real.sinh x) := by
  have e : p + x = ((p.re + x : ℝ) : ℂ) + p.im * I := by
    conv_lhs => rw [← re_add_im p]
    push_cast; ring
  rw [e]
  refine (norm_angerInt_le ν w (by linarith) hc).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : Real.sinh x ≤ Real.sinh (p.re + x) := Real.sinh_le_sinh.2 (by linarith)
  have h2 : 0 ≤ Real.exp w.re * c := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem integrableOn_angerInt (ν w : ℂ) {p : ℂ} (hp : 0 ≤ p.re) (hy : |w.im + p.im| < π / 2) :
    IntegrableOn (fun x : ℝ => angerInt ν (cexp w) (p + x)) (Ioi 0) := by
  have hc := cos_pos_of_abs hy
  refine ((integrableOn_exp_mul_sub_sinh ‖ν‖ (mul_pos (Real.exp_pos w.re) hc)).const_mul _).mono'
    (continuous_angerInt_comp ν (cexp w) (by fun_prop : Continuous fun x : ℝ => p + x)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => norm_angerInt_shift ν w hp (le_of_lt hx) hc.le le_rfl))

/-- `𝐀_ν(e^w)`, by the path `0 → −iℑw → −iℑw + ∞` in 11.10.4. -/
noncomputable def angerAL (ν w : ℂ) : ℂ := 1 / π * ((∫ u in (0 : ℝ)..(-w.im), angerInt ν (cexp w) (0 + u * I) * I) +
  ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) (((-w.im : ℝ) : ℂ) * I + x))

theorem exists_angerPrim (ν ζ : ℂ) : ∃ G : ℂ → ℂ, ∀ t, HasDerivAt G (angerInt ν ζ t) t := by
  obtain ⟨g, hg⟩ := (differentiable_angerInt ν ζ).isExactOn_univ
  exact ⟨g, fun z => hg z (mem_univ z)⟩

theorem tendsto_prim_ray {ν w : ℂ} {G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (angerInt ν (cexp w) t) t) {p : ℂ} (hp : 0 ≤ p.re) (hy : |w.im + p.im| < π / 2) :
    Tendsto (fun x : ℝ => G (p + x)) atTop (𝓝 (G p + ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) (p + x))) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_angerInt ν w hp hy) tendsto_id
  refine (h1.const_add (G p)).congr fun x => ?_
  have h2 := integral_segment_primitive (differentiable_angerInt ν (cexp w)).continuous hG p 1 0 x
  simp only [mul_one, ofReal_zero, add_zero] at h2
  rw [id, h2]; ring

theorem tendsto_exp_mul_sub_sinh (N : ℝ) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun x : ℝ => Real.exp (N * x - ε * Real.sinh x)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exp_mul_sub_sinh_le N hε
  have h1 : Tendsto (fun x : ℝ => K * Real.exp (-x)) atTop (𝓝 0) := by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
  exact squeeze_zero' (Eventually.of_forall fun x => (Real.exp_pos _).le) ((eventually_ge_atTop 0).mono fun x hx => hK x hx) h1

/-- The primitive has the same limit at the end of every admissible horizontal line. -/
theorem tendsto_prim_shift {ν w : ℂ} {G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (angerInt ν (cexp w) t) t) {y₁ y₂ : ℝ} (h₁ : |w.im + y₁| < π / 2) (h₂ : |w.im + y₂| < π / 2) :
    Tendsto (fun x : ℝ => G (x + y₂ * I) - G (x + y₁ * I)) atTop (𝓝 0) := by
  set c := min (Real.cos (w.im + y₁)) (Real.cos (w.im + y₂)) with hc
  have hc0 : 0 < c := lt_min (cos_pos_of_abs h₁) (cos_pos_of_abs h₂)
  have hcy : ∀ u ∈ uIcc y₁ y₂, c ≤ Real.cos (w.im + u) := fun u hu => by
    have h3 : |w.im + u| ≤ max |w.im + y₁| |w.im + y₂| := by
      rcases le_total y₁ y₂ with h | h
      · rw [uIcc_of_le h] at hu; exact abs_le_max_abs_abs (by linarith [hu.1]) (by linarith [hu.2])
      · rw [uIcc_of_ge h] at hu; rw [max_comm]; exact abs_le_max_abs_abs (by linarith [hu.1]) (by linarith [hu.2])
    rcases le_max_iff.1 h3 with h | h
    · exact (min_le_left _ _).trans (cos_ge_of_abs h₁ h)
    · exact (min_le_right _ _).trans (cos_ge_of_abs h₂ h)
  set Y := max |y₁| |y₂|
  have hb : ∀ x : ℝ, 0 ≤ x → ‖G (x + y₂ * I) - G (x + y₁ * I)‖ ≤
      Real.exp (‖ν‖ * Y + Real.exp w.re) * |y₂ - y₁| * Real.exp (‖ν‖ * x - Real.exp w.re * c * Real.sinh x) := fun x hx => by
    rw [← integral_segment_primitive (differentiable_angerInt ν (cexp w)).continuous hG x I y₁ y₂]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (‖ν‖ * Y + Real.exp w.re) * Real.exp (‖ν‖ * x - Real.exp w.re * c * Real.sinh x)) fun u hu => ?_).trans
      (le_of_eq (by ring))
    have hu' := uIoc_subset_uIcc hu
    rw [norm_mul, norm_I, mul_one]
    refine (norm_angerInt_le ν w hx (hcy u hu')).trans ?_
    have h4 : |u| ≤ Y := by
      rcases le_total y₁ y₂ with h | h
      · rw [uIcc_of_le h] at hu'; exact abs_le_max_abs_abs hu'.1 hu'.2
      · rw [uIcc_of_ge h] at hu'; simp only [Y]; rw [max_comm]; exact abs_le_max_abs_abs hu'.1 hu'.2
    gcongr
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun x hx => hb x hx) ?_
  simpa using (tendsto_exp_mul_sub_sinh ‖ν‖ (mul_pos (Real.exp_pos w.re) hc0)).const_mul (Real.exp (‖ν‖ * Y + Real.exp w.re) * |y₂ - y₁|)

theorem tendsto_angerPrim {ν w : ℂ} {G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (angerInt ν (cexp w) t) t) {y : ℝ} (hy : |w.im + y| < π / 2) :
    Tendsto (fun x : ℝ => G (x + y * I)) atTop (𝓝 (G 0 + π * angerAL ν w)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h0 : |w.im + -w.im| < π / 2 := by rw [add_neg_cancel, abs_zero]; positivity
  have h1 := tendsto_prim_ray hG (p := ((-w.im : ℝ) : ℂ) * I) (by simp) (by simpa using h0)
  have h2 := integral_segment_primitive (differentiable_angerInt ν (cexp w)).continuous hG 0 I 0 (-w.im)
  have e : G 0 + π * angerAL ν w = G (((-w.im : ℝ) : ℂ) * I) + ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) (((-w.im : ℝ) : ℂ) * I + x) := by
    rw [angerAL, h2, ofReal_zero, zero_mul, zero_add, zero_add]; field_simp; ring
  rw [e]
  have h3 := h1.add (tendsto_prim_shift hG h0 hy)
  rw [add_zero] at h3
  refine h3.congr fun x => ?_
  rw [add_comm (((-w.im : ℝ) : ℂ) * I)]; ring

/-- **Deformation of the path**: from `0` to `p` (by a primitive), then horizontally to `∞`. -/
theorem angerAL_eq_path {ν w : ℂ} {G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (angerInt ν (cexp w) t) t) {p : ℂ} (hp : 0 ≤ p.re) (hy : |w.im + p.im| < π / 2) :
    π * angerAL ν w = (G p - G 0) + ∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) (p + x) := by
  have h1 := tendsto_prim_ray hG hp hy
  have h2 : Tendsto (fun x : ℝ => G (p + x)) atTop (𝓝 (G 0 + π * angerAL ν w)) := by
    refine ((tendsto_angerPrim hG hy).comp (tendsto_atTop_add_const_right atTop p.re tendsto_id)).congr fun x => ?_
    simp only [Function.comp, id]
    congr 1
    conv_rhs => rw [← re_add_im p]
    push_cast; ring
  linear_combination tendsto_nhds_unique h2 h1

/-- On the principal half-plane `angerAL` is the integral 11.10.4. -/
theorem angerAL_eq_angerA (ν : ℂ) {w : ℂ} (hw : |w.im| < π / 2) : angerAL ν w = angerA ν (cexp w) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨G, hG⟩ := exists_angerPrim ν (cexp w)
  have h := angerAL_eq_path hG (p := 0) le_rfl (by simpa using hw)
  rw [sub_self, zero_add] at h
  rw [angerA]
  simp only [zero_add, angerInt] at h
  rw [← h]; field_simp

/-! ### Dependence on `ν` and `w` -/

theorem differentiableOn_integral_angerInt {n w : ℂ → ℂ} (hn : Differentiable ℂ n) (hw : Differentiable ℂ w) {S : Set ℝ} (hS : MeasurableSet S) {γ : ℝ → ℂ} (hγ : Continuous γ)
    {V : Set ℂ} (hV : IsOpen V) {g : ℝ → ℝ} (hg : IntegrableOn g S) (hb : ∀ L ∈ V, ∀ x ∈ S, ‖angerInt (n L) (cexp (w L)) (γ x)‖ ≤ g x) :
    DifferentiableOn ℂ (fun L => ∫ x in S, angerInt (n L) (cexp (w L)) (γ x)) V := by
  refine differentiableOn_integral_of_holo (μ := volume.restrict S) (F := fun L (x : ℝ) => angerInt (n L) (cexp (w L)) (γ x))
    (F' := fun L (x : ℝ) => angerInt (n L) (cexp (w L)) (γ x) * (-(deriv n L * γ x) - cexp (w L) * deriv w L * sinh (γ x)))
    (fun L _ => (continuous_angerInt_comp _ _ hγ).aestronglyMeasurable)
    (fun L _ => ((continuous_angerInt_comp _ _ hγ).mul (by fun_prop)).aestronglyMeasurable) fun L₀ hL₀ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV L₀ hL₀
  have hsub : Metric.closedBall L₀ (2 * (ε / 3)) ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨ε / 3, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball, g, hg, Eventually.of_forall fun x L _ => ?_,
    (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx L hL => hb L (hsub hL) x hx)⟩
  have h1 := (((hn L).hasDerivAt.mul_const (γ x)).neg.sub ((hw L).hasDerivAt.cexp.mul_const (sinh (γ x)))).cexp
  exact h1

/-- `L ↦ 𝐀_{n(L)}(e^{w(L)})` is entire for entire `n`, `w`. -/
theorem differentiable_angerAL {n w : ℂ → ℂ} (hn : Differentiable ℂ n) (hw : Differentiable ℂ w) : Differentiable ℂ fun L => angerAL (n L) (w L) := by
  intro L₀
  set y := -(w L₀).im with hy
  set N := ‖n L₀‖ + 1
  set R := Real.exp (w L₀).re + 1
  set r₀ := Real.exp (w L₀).re / 2
  have hr₀ : 0 < r₀ := by positivity
  have hπ := Real.pi_pos
  set V : Set ℂ := {L | |(w L).im + y| < π / 3 ∧ ‖n L‖ < N ∧ Real.exp (w L).re < R ∧ r₀ < Real.exp (w L).re} with hVdef
  have hnc := hn.continuous
  have hwc := hw.continuous
  have c1 : Continuous fun L => |(w L).im + y| := by fun_prop
  have c2 : Continuous fun L => Real.exp (w L).re := by fun_prop
  have hV : IsOpen V := (isOpen_lt c1 continuous_const).inter ((isOpen_lt hnc.norm continuous_const).inter
    ((isOpen_lt c2 continuous_const).inter (isOpen_lt continuous_const c2)))
  have hL₀ : L₀ ∈ V := ⟨by rw [hy, add_neg_cancel, abs_zero]; positivity, lt_add_one _, lt_add_one _, half_lt_self (Real.exp_pos _)⟩
  have hcos : ∀ L ∈ V, 1 / 2 ≤ Real.cos ((w L).im + y) := fun L hL => by
    rw [← Real.cos_pi_div_three]
    refine cos_ge_of_abs (by rw [abs_of_pos (by positivity)]; linarith) ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 3)]; exact hL.1.le
  -- the segment
  have hseg : DifferentiableOn ℂ (fun L => ∫ u in (0 : ℝ)..y, angerInt (n L) (cexp (w L)) (0 + u * I) * I) V := by
    have h1 := differentiableOn_integral_angerInt hn hw (S := uIoc 0 y) measurableSet_uIoc (γ := fun u : ℝ => (0 : ℂ) + u * I) (by fun_prop) hV
      (g := fun _ => Real.exp (N * |y| + R)) (integrableOn_const (by simp)) fun L hL u hu => by
        have h2 := norm_angerInt_le (n L) (w L) (x := 0) (y := u) (c := -1) le_rfl (Real.neg_one_le_cos _)
        rw [ofReal_zero] at h2
        refine h2.trans ?_
        rw [mul_zero, Real.sinh_zero, mul_zero, sub_zero, Real.exp_zero, mul_one, Real.exp_le_exp]
        have h3 : |u| ≤ |y| := by
          rcases le_total 0 y with h | h
          · rw [uIoc_of_le h] at hu; rw [abs_of_pos hu.1, abs_of_nonneg h]; exact hu.2
          · rw [uIoc_of_ge h] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
        have h4 := hL.2.1.le
        have h5 := hL.2.2.1.le
        gcongr
    refine ((h1.mul_const I).const_smul (if (0 : ℝ) ≤ y then (1 : ℝ) else -1)).congr fun L _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [Pi.smul_apply, smul_mul_assoc]
  -- the ray
  have hray : DifferentiableOn ℂ (fun L => ∫ x in Ioi (0 : ℝ), angerInt (n L) (cexp (w L)) ((y : ℂ) * I + x)) V := by
    refine differentiableOn_integral_angerInt hn hw measurableSet_Ioi (γ := fun x : ℝ => (y : ℂ) * I + x) (by fun_prop) hV
      (g := fun x => Real.exp (N * |y| + R) * Real.exp (N * x - r₀ / 2 * Real.sinh x)) ((integrableOn_exp_mul_sub_sinh N (by positivity)).const_mul _) fun L hL x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have h2 := norm_angerInt_shift (n L) (w L) (p := (y : ℂ) * I) (by simp) hx0 (c := 1 / 2) (by norm_num) (by simpa using hcos L hL)
    refine h2.trans ?_
    have h4 := hL.2.1.le
    have h5 := hL.2.2.1.le
    have h6 := hL.2.2.2.le
    have h7 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx0
    have e1 : |((y : ℂ) * I).im| + ((y : ℂ) * I).re = |y| := by simp
    rw [e1]
    gcongr ?_ * ?_
    · gcongr
    · rw [Real.exp_le_exp]
      have h8 : r₀ / 2 * Real.sinh x ≤ Real.exp (w L).re * (1 / 2) * Real.sinh x := by gcongr; linarith
      have h9 : ‖n L‖ * x ≤ N * x := by gcongr
      linarith
  refine (((hseg.add hray).const_mul (1 / π : ℂ)).differentiableAt (hV.mem_nhds hL₀)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hL₀] with L hL
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨G, hG⟩ := exists_angerPrim (n L) (cexp (w L))
  have h1 := angerAL_eq_path hG (p := (y : ℂ) * I) (by simp) (by simpa using hL.1.trans (by linarith))
  have h2 := integral_segment_primitive (differentiable_angerInt (n L) (cexp (w L))).continuous hG 0 I 0 y
  rw [zero_add, ofReal_zero, zero_mul, zero_add] at h2
  rw [← h2] at h1
  simp only [Pi.add_apply]
  rw [← h1]; field_simp

/-- On `|ph z| < π` the continuation is `angerAc`. -/
theorem angerAL_eq_angerAc (ν : ℂ) {w : ℂ} (hw : |w.im| < π) : angerAL ν w = angerAc ν (cexp w) := by
  set U : Set ℂ := {w | |w.im| < π}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hUc : IsPreconnected U := by
    have : U = im ⁻¹' Ioo (-π) π := Set.ext fun w => abs_lt (a := w.im) (b := π)
    rw [this]; exact ((convex_Ioo (-π) π).linear_preimage imLm).isPreconnected
  have hexp : ∀ w ∈ U, cexp w ∈ slitPlane := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |w.im| < π from hw)
    rw [mem_slitPlane_iff_arg, ← Complex.log_im, Complex.log_exp h1 h2.le]
    exact ⟨h2.ne, Complex.exp_ne_zero _⟩
  have h1 : DifferentiableOn ℂ (angerAL ν) U := (differentiable_angerAL (differentiable_const ν) differentiable_id).differentiableOn
  have h2 : DifferentiableOn ℂ (fun w => angerAc ν (cexp w)) U := (differentiableOn_angerAc_z ν).comp Complex.differentiable_exp.differentiableOn hexp
  refine (h1.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (h2.analyticOnNhd hU) hUc (z₀ := 0) (by simp [U, Real.pi_pos]) ?_ hw
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const).mem_nhds (show |(0 : ℂ).im| < π / 2 by simp [Real.pi_pos])] with w hw
  have hw' : |w.im| < π / 2 := hw
  rw [angerAL_eq_angerA ν hw', angerA_eq_angerAc ν]
  rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (cos_pos_of_abs hw')

/-- `𝐀_{ν̄}(z̄)` is the conjugate of `𝐀_ν(z)`. -/
theorem angerAL_conj (ν w : ℂ) : angerAL (conj ν) (conj w) = conj (angerAL ν w) := by
  have hc : ∀ t, angerInt (conj ν) (cexp (conj w)) (conj t) = conj (angerInt ν (cexp w) t) := fun t => by
    rw [angerInt, angerInt, ← Complex.exp_conj, Complex.exp_conj w]
    simp only [map_sub, map_neg, map_mul, Complex.sinh_conj]
  rw [angerAL, angerAL, map_mul, map_add]
  congr 1
  · simp
  congr 1
  · rw [conj_im, neg_neg, ← intervalIntegral.intervalIntegral_conj]
    have h := intervalIntegral.integral_comp_neg (fun u : ℝ => conj (angerInt ν (cexp w) (0 + u * I) * I)) (a := 0) (b := w.im)
    rw [neg_zero] at h
    rw [intervalIntegral.integral_symm (-w.im) 0, ← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [map_mul, conj_I, ← hc]
    simp only [map_add, map_zero, map_mul, conj_ofReal, conj_I]
    push_cast; ring_nf
  · rw [← integral_conj]
    congr 1; funext x
    rw [← hc]
    simp only [map_add, map_mul, conj_ofReal, conj_I, conj_im]
    push_cast; ring_nf

/-! ### Growth -/

theorem sub_mul_sinh_le {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) : x - κ * Real.sinh x ≤ √(6 / κ) := by
  have h1 := sinh_ge_cubic hx
  have h2 : 0 ≤ √(6 / κ) := Real.sqrt_nonneg _
  have h3 : κ * (x + x ^ 3 / 6) ≤ κ * Real.sinh x := by gcongr
  rcases le_total x (√(6 / κ)) with h | h
  · have : 0 ≤ κ * (x + x ^ 3 / 6) := by positivity
    linarith
  · have h4 : 6 / κ ≤ x ^ 2 := by rw [← Real.sq_sqrt (by positivity : 0 ≤ 6 / κ)]; gcongr
    rw [div_le_iff₀ hκ] at h4
    have h5 : x * 6 ≤ x * (x ^ 2 * κ) := by gcongr
    have : 0 ≤ κ * x := by positivity
    nlinarith

/-- `𝐀_ν(z) = O(e^{BN})` for `|ν| ≤ N`, `N ≥ 1`, `κ₁N ≤ |z| ≤ κ₂N`, `|ph z| ≤ Y`. -/
theorem exists_angerAL_growth {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 ≤ κ₂) {Y : ℝ} (hY : 0 ≤ Y) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (ν w : ℂ) (N : ℝ), 1 ≤ N → ‖ν‖ ≤ N →
    κ₁ * N ≤ Real.exp w.re → Real.exp w.re ≤ κ₂ * N → |w.im| ≤ Y → ‖angerAL ν w‖ ≤ A * Real.exp (B * N) := by
  set M := √(6 / (κ₁ / 2)) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨Y + 2 / κ₁, Y + κ₂ + M, by positivity, by positivity, fun ν w N hν hN h1 h2 h3 => ?_⟩
  have hν0 : 0 < N := by linarith
  have hπ3 := Real.pi_gt_three
  have hE : Real.exp (‖ν‖ * |w.im| + Real.exp w.re) ≤ Real.exp ((Y + κ₂) * N) := by
    rw [Real.exp_le_exp]
    have : ‖ν‖ * |w.im| ≤ N * Y := by gcongr
    linarith
  -- the segment
  have hs : ‖∫ u in (0 : ℝ)..(-w.im), angerInt ν (cexp w) (0 + u * I) * I‖ ≤ Real.exp ((Y + κ₂) * N) * Y := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp ((Y + κ₂) * N)) fun u hu => ?_).trans ?_
    · have h4 := norm_angerInt_le ν w (x := 0) (y := u) (c := -1) le_rfl (Real.neg_one_le_cos _)
      rw [ofReal_zero, mul_zero, Real.sinh_zero, mul_zero, sub_zero, Real.exp_zero, mul_one] at h4
      rw [norm_mul, norm_I, mul_one]
      refine h4.trans (le_trans ?_ hE)
      have h5 : |u| ≤ |w.im| := by
        rw [← abs_neg w.im]
        rcases le_total 0 (-w.im) with h | h
        · rw [uIoc_of_le h] at hu; rw [abs_of_pos hu.1, abs_of_nonneg h]; exact hu.2
        · rw [uIoc_of_ge h] at hu; rw [abs_of_nonpos hu.2, abs_of_nonpos h]; linarith [hu.1]
      gcongr
    · rw [sub_zero, abs_neg]; gcongr
  -- the ray
  have hr : ‖∫ x in Ioi (0 : ℝ), angerInt ν (cexp w) (((-w.im : ℝ) : ℂ) * I + x)‖ ≤ Real.exp ((Y + κ₂) * N) * (Real.exp (M * N) * (2 / κ₁)) := by
    have hint : IntegrableOn (fun x : ℝ => Real.exp ((Y + κ₂) * N) * (Real.exp (M * N) * Real.exp (-(κ₁ / 2) * x))) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _).const_mul _
    refine (norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))).trans (le_of_eq ?_)
    · have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
      have h4 := norm_angerInt_shift ν w (p := ((-w.im : ℝ) : ℂ) * I) (by simp) hx0 (c := 1) zero_le_one (by simp)
      have e1 : |(((-w.im : ℝ) : ℂ) * I).im| + (((-w.im : ℝ) : ℂ) * I).re = |w.im| := by simp
      rw [e1] at h4
      refine h4.trans (mul_le_mul hE ?_ (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp, mul_one]
      have h5 := sub_mul_sinh_le (half_pos hκ₁) hx0
      have h6 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx0
      have h7 : κ₁ * N * Real.sinh x ≤ Real.exp w.re * Real.sinh x := by gcongr
      have h8 : κ₁ / 2 * x ≤ N * (κ₁ / 2 * Real.sinh x) := by
        calc κ₁ / 2 * x ≤ κ₁ / 2 * Real.sinh x := by gcongr
          _ = 1 * (κ₁ / 2 * Real.sinh x) := (one_mul _).symm
          _ ≤ _ := by gcongr
      have h9 : ‖ν‖ * x ≤ N * x := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left h5 hν0.le]
    · rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]; simp
  have hπn : ‖(1 / π : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one Real.pi_pos]; linarith
  rw [angerAL, norm_mul]
  have hM1 : 1 ≤ Real.exp (M * N) := Real.one_le_exp (by positivity)
  calc _ ≤ 1 * (Real.exp ((Y + κ₂) * N) * Y + Real.exp ((Y + κ₂) * N) * (Real.exp (M * N) * (2 / κ₁))) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add hs hr)
    _ ≤ 1 * (Real.exp ((Y + κ₂) * N) * (Real.exp (M * N) * Y) + Real.exp ((Y + κ₂) * N) * (Real.exp (M * N) * (2 / κ₁))) := by
        gcongr; exact le_mul_of_one_le_left hY hM1
    _ = _ := by rw [add_mul (Y + κ₂) M, Real.exp_add]; ring

end Azurite.DLMF
