/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Muldoon

@[expose] public section

/-!
# `Ai²(x) = (c/π) ∫_0^∞ Ai(c(x + t²)) dt`, `c = 4^{1/3}`, `x ∈ ℝ`

A representation used for the Mellin transform 9.11.15.

Method. `G(x) = ∫_0^∞ Ai(c(x + t²)) dt` (`sqInt c Ai`) is differentiated under the integral sign
(`hasDerivAt_sqInt`, for integrands with `|φ(u)| ≤ Ce^{−u/2}` at `+∞`, `ExpDecay`), and, for
`c³ = 4`, satisfies 9.11.1: `G‴ − 4xG′ − 2G = 2∫_0^∞ d/dt[t Ai(c(x + t²))] dt = 0` (`sqInt_ode`).
So does `Ai²`. The difference `H = G − (π/c)Ai²` has `H(0) = H′(0) = H″(0) = 0`, by the
substitution `s = ct²` and the Mellin transform 9.10.17 (`A(1/2)`, `A(3/2)`, and
`∫ s^{−1/2}Ai′ = −2A(5/2)` by parts), with Legendre's duplication formula; hence `H = 0` on
`[0, ∞)` by an energy estimate (`ode3_eq_zero_real`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Exponential decay -/

theorem continuous_airyAiReal : Continuous Airy.Ai :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt

theorem continuous_airyAiDReal : Continuous Airy.AiD :=
  continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_AiD x).continuousAt

/-- `φ` is continuous with `|φ(u)| ≤ Ce^{−u/2}` for large `u`. -/
def ExpDecay (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ ∃ U C : ℝ, ∀ u, U ≤ u → |φ u| ≤ C * Real.exp (-u / 2)

theorem ExpDecay.bound {φ : ℝ → ℝ} (h : ExpDecay φ) (L : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ u, -L ≤ u → |φ u| ≤ M * Real.exp (-u / 2) := by
  obtain ⟨hc, U, C, hC⟩ := h
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -L) (b := U)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (max C 0) (M0 * Real.exp (U / 2)), le_max_of_le_left (le_max_right _ _),
    fun u hu => ?_⟩
  rcases le_or_gt U u with h | h
  · exact (hC u h).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _))
      (Real.exp_pos _).le)
  · have h1 := hM0 u ⟨hu, h.le⟩
    rw [Real.norm_eq_abs] at h1
    have h0 : 0 ≤ M0 := (abs_nonneg _).trans h1
    calc |φ u| ≤ M0 := h1
      _ = M0 * Real.exp (U / 2) * Real.exp (-U / 2) := by
          rw [mul_assoc, ← Real.exp_add, show U / 2 + -U / 2 = 0 by ring, Real.exp_zero,
            mul_one]
      _ ≤ M0 * Real.exp (U / 2) * Real.exp (-u / 2) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem ExpDecay.add {φ ψ : ℝ → ℝ} (h : ExpDecay φ) (h' : ExpDecay ψ) :
    ExpDecay fun u => φ u + ψ u := by
  obtain ⟨hc, U, C, hC⟩ := h
  obtain ⟨hc', U', C', hC'⟩ := h'
  refine ⟨hc.add hc', max U U', C + C', fun u hu => ?_⟩
  calc |φ u + ψ u| ≤ |φ u| + |ψ u| := abs_add_le _ _
    _ ≤ C * Real.exp (-u / 2) + C' * Real.exp (-u / 2) :=
        add_le_add (hC u (le_of_max_le_left hu)) (hC' u (le_of_max_le_right hu))
    _ = _ := by ring

theorem one_add_sq_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 2 * Real.exp (-(2 / 3) * u) ≤ 144 * Real.exp (-u / 2) := by
  have h1 : 1 + u / 12 ≤ Real.exp (u / 12) := by
    have := Real.add_one_le_exp (u / 12); linarith
  have h2 : (1 + u) ^ 2 ≤ 144 * Real.exp (u / 6) := by
    have h3 : (1 + u) ^ 2 ≤ 144 * (1 + u / 12) ^ 2 := by nlinarith
    have h4 : (1 + u / 12) ^ 2 ≤ Real.exp (u / 12) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_natCast_mul] at h4
    rw [show ((2 : ℕ) : ℝ) * (u / 12) = u / 6 by push_cast; ring] at h4
    linarith
  calc (1 + u) ^ 2 * Real.exp (-(2 / 3) * u)
      ≤ 144 * Real.exp (u / 6) * Real.exp (-(2 / 3) * u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 144 * Real.exp (-u / 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem abs_airyAi_le_exp {u : ℝ} (hu : 1 ≤ u) : |Airy.Ai u| ≤ Real.exp (-(2 / 3) * u) := by
  simpa using airyAi_real_le_exp hu

theorem exists_abs_airyAiD_le : ∃ K, 0 ≤ K ∧ ∀ u : ℝ, 1 ≤ u →
    |Airy.AiD u| ≤ K * ((1 + u) * Real.exp (-(2 / 3) * u)) := by
  obtain ⟨K, hK0, hK⟩ := exists_airyAiD_env
  refine ⟨K, hK0, fun u hu => ?_⟩
  have := hK u (by simp; linarith)
  rw [airyAiD_ofReal, norm_real, re_airyZeta_ofReal (by linarith), Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    hK0)
  · simp [abs_of_nonneg (show (0 : ℝ) ≤ u by linarith)]
  · refine Real.exp_le_exp.2 ?_
    have : u ≤ u ^ (3 / 2 : ℝ) := one_le_rpow_three_halves hu
    nlinarith

theorem expDecay_airyAi : ExpDecay Airy.Ai := by
  refine ⟨continuous_airyAiReal, 1, 1, fun u hu => ?_⟩
  refine (abs_airyAi_le_exp hu).trans ?_
  rw [one_mul]
  exact Real.exp_le_exp.2 (by linarith)

theorem expDecay_airyAiD : ExpDecay Airy.AiD := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAiD_le
  refine ⟨continuous_airyAiDReal, 1, 144 * K, fun u hu => ?_⟩
  have h := one_add_sq_mul_exp_le (show (0 : ℝ) ≤ u by linarith)
  refine (hK u hu).trans ?_
  have : (1 + u) * Real.exp (-(2 / 3) * u) ≤ (1 + u) ^ 2 * Real.exp (-(2 / 3) * u) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  nlinarith

theorem expDecay_mul_airyAi : ExpDecay fun u => u * Airy.Ai u := by
  refine ⟨continuous_id.mul continuous_airyAiReal, 1, 144, fun u hu => ?_⟩
  have h := one_add_sq_mul_exp_le (show (0 : ℝ) ≤ u by linarith)
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ u by linarith)]
  have h1 := abs_airyAi_le_exp hu
  have : u * Real.exp (-(2 / 3) * u) ≤ (1 + u) ^ 2 * Real.exp (-(2 / 3) * u) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ u by linarith)]

theorem expDecay_mul_airyAiD : ExpDecay fun u => u * Airy.AiD u := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_airyAiD_le
  refine ⟨continuous_id.mul continuous_airyAiDReal, 1, 144 * K, fun u hu => ?_⟩
  have h := one_add_sq_mul_exp_le (show (0 : ℝ) ≤ u by linarith)
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ u by linarith)]
  have h1 := mul_le_mul_of_nonneg_left (hK u hu) (show (0 : ℝ) ≤ u by linarith)
  have : u * ((1 + u) * Real.exp (-(2 / 3) * u)) ≤ (1 + u) ^ 2 * Real.exp (-(2 / 3) * u) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  nlinarith

/-! ### `G(x) = ∫_0^∞ φ(c(x + t²)) dt` -/

/-- `∫_0^∞ φ(c(x + t²)) dt`. -/
noncomputable def sqInt (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), φ (c * (x + t ^ 2))

variable {c : ℝ}

theorem sqInt_bound (hc : 0 < c) {φ : ℝ → ℝ} (h : ExpDecay φ) (x₀ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ x t, x₀ - 1 ≤ x → |φ (c * (x + t ^ 2))| ≤ M * Real.exp (-(c / 2) * t ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := h.bound (c * (|x₀| + 1))
  refine ⟨M * Real.exp (c * (|x₀| + 1) / 2), by positivity, fun x t hx => ?_⟩
  have hx' : -(|x₀| + 1) ≤ x := by linarith [neg_abs_le x₀]
  have hu : -(c * (|x₀| + 1)) ≤ c * (x + t ^ 2) := by nlinarith [sq_nonneg t]
  refine (hM _ hu).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
  nlinarith

theorem integrableOn_sqInt (hc : 0 < c) {φ : ℝ → ℝ} (h : ExpDecay φ) (x : ℝ) :
    IntegrableOn (fun t => φ (c * (x + t ^ 2))) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := sqInt_bound hc h x
  refine (((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul M).integrableOn).mono'
    ((h.1.comp (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact hM x t (by linarith)

theorem hasDerivAt_sqInt (hc : 0 < c) {φ φ' : ℝ → ℝ} (hd : ∀ u, HasDerivAt φ (φ' u) u)
    (h : ExpDecay φ) (h' : ExpDecay φ') (x₀ : ℝ) :
    HasDerivAt (sqInt c φ) (c * sqInt c φ' x₀) x₀ := by
  obtain ⟨M, hM0, hM⟩ := sqInt_bound hc h' x₀
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x t => φ (c * (x + t ^ 2))) (F' := fun x t => φ' (c * (x + t ^ 2)) * c) (x₀ := x₀)
    (bound := fun t => c * (M * Real.exp (-(c / 2) * t ^ 2))) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (h.1.comp (by fun_prop)).aestronglyMeasurable)
    (integrableOn_sqInt hc h x₀)
    (((h'.1.comp (by fun_prop)).mul continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun t x hx => by
      have hx' : x₀ - 1 ≤ x := by
        have := Metric.mem_ball.1 hx
        rw [Real.dist_eq] at this
        linarith [neg_abs_le (x - x₀)]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, mul_comm]
      exact mul_le_mul_of_nonneg_left (hM x t hx') hc.le)
    ((((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul M).const_mul
      c).integrableOn)
    (Eventually.of_forall fun t x _ => by
      have := (hd (c * (x + t ^ 2))).comp x (((hasDerivAt_id x).add_const (t ^ 2)).const_mul c)
      simp only [Function.comp_def, id_eq, mul_one] at this
      exact this)
  refine this.2.congr_deriv ?_
  rw [integral_mul_const, sqInt]
  ring

/-! ### The equation 9.11.1 for `G` -/

theorem tendsto_id_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => t * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hb)).const_mul b⁻¹
  simp only [Function.comp_def, id_eq, pow_one, mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← mul_assoc, inv_mul_cancel_left₀ hb.ne']
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ t ^ 2 by nlinarith) hb.le]

/-- For `c³ = 4`: `c³ G₃ − 4xcG₁ − 2G₀ = 0` with `G₀ = ∫Ai(v)`, `G₁ = ∫Ai′(v)`,
`G₃ = ∫(Ai(v) + vAi′(v))`, `v = c(x + t²)`. -/
theorem sqInt_ode (hc : 0 < c) (hc3 : c ^ 3 = 4) (x : ℝ) :
    c ^ 3 * sqInt c (fun u => Airy.Ai u + u * Airy.AiD u) x - 4 * x * (c * sqInt c Airy.AiD x)
      - 2 * sqInt c Airy.Ai x = 0 := by
  set h : ℝ → ℝ := fun t => t * Airy.Ai (c * (x + t ^ 2))
  set h' : ℝ → ℝ := fun t => Airy.Ai (c * (x + t ^ 2)) +
    2 * ((c * (x + t ^ 2)) * Airy.AiD (c * (x + t ^ 2)) - c * x * Airy.AiD (c * (x + t ^ 2)))
  have i0 := integrableOn_sqInt hc expDecay_airyAi x
  have i1 := integrableOn_sqInt hc expDecay_airyAiD x
  have i5 := integrableOn_sqInt hc expDecay_mul_airyAiD x
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t _ => by
    have := (hasDerivAt_id t).mul ((Airy.hasDerivAt_Ai (c * (x + t ^ 2))).comp t
      (((hasDerivAt_pow 2 t).const_add x).const_mul c))
    refine this.congr_deriv ?_
    simp only [h', id_eq, Function.comp_apply]
    push_cast
    ring
  have hint : IntegrableOn h' (Ioi 0) := i0.add ((i5.sub (i1.const_mul (c * x))).const_mul 2)
  have hlim : Tendsto h atTop (𝓝 0) := by
    obtain ⟨M, -, hM⟩ := sqInt_bound hc expDecay_airyAi x
    have hT := (tendsto_id_mul_exp_neg_sq (by positivity : 0 < c / 2)).const_mul M
    rw [mul_zero] at hT
    refine squeeze_zero_norm' ?_ hT
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
      calc t * |Airy.Ai (c * (x + t ^ 2))| ≤ t * (M * Real.exp (-(c / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (hM x t (by linarith)) ht
        _ = M * (t * Real.exp (-(c / 2) * t ^ 2)) := by ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto
    (((continuous_id.mul (continuous_airyAiReal.comp (by fun_prop))).continuousWithinAt)) hd hint
    hlim
  simp only [Pi.mul_apply, Function.comp_apply, id_eq, zero_mul, sub_zero] at hI
  have e : ∫ t in Ioi (0 : ℝ), h' t = sqInt c Airy.Ai x +
      2 * (sqInt c (fun u => u * Airy.AiD u) x - c * x * sqInt c Airy.AiD x) := by
    simp only [h', sqInt]
    rw [integral_add (f := fun t => Airy.Ai (c * (x + t ^ 2)))
      (g := fun t => 2 * (c * (x + t ^ 2) * Airy.AiD (c * (x + t ^ 2)) -
        c * x * Airy.AiD (c * (x + t ^ 2)))) i0 ((i5.sub (i1.const_mul (c * x))).const_mul 2),
      integral_const_mul,
      integral_sub (f := fun t => c * (x + t ^ 2) * Airy.AiD (c * (x + t ^ 2)))
        (g := fun t => c * x * Airy.AiD (c * (x + t ^ 2))) i5 (i1.const_mul (c * x)),
      integral_const_mul]
  have e3 : sqInt c (fun u => Airy.Ai u + u * Airy.AiD u) x =
      sqInt c Airy.Ai x + sqInt c (fun u => u * Airy.AiD u) x := by
    simp only [sqInt]
    exact integral_add i0 i5
  rw [e3, hc3]
  rw [e] at hI
  linear_combination 2 * hI

/-! ### Uniqueness by an energy estimate -/

/-- A real solution of `w‴ = 4xw′ + 2w` with `w(0) = w′(0) = w″(0) = 0` vanishes on `[0, ∞)`. -/
theorem ode3_eq_zero_real {f f₁ f₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₂ : ∀ x, HasDerivAt f₂ (4 * x * f₁ x + 2 * f x) x)
    (i₀ : f 0 = 0) (i₁ : f₁ 0 = 0) (i₂ : f₂ 0 = 0) {X : ℝ} (hX : 0 ≤ X) : f X = 0 := by
  set C := 4 * X + 4
  set E : ℝ → ℝ := fun x => (f x ^ 2 + f₁ x ^ 2 + f₂ x ^ 2) * Real.exp (-C * x)
  have hE : ∀ x, HasDerivAt E ((2 * f x * f₁ x + 2 * f₁ x * f₂ x + 2 * f₂ x *
      (4 * x * f₁ x + 2 * f x) - C * (f x ^ 2 + f₁ x ^ 2 + f₂ x ^ 2)) * Real.exp (-C * x)) x :=
    fun x => by
      have := ((((h₀ x).pow 2).add ((h₁ x).pow 2)).add ((h₂ x).pow 2)).mul
        (((hasDerivAt_id x).const_mul (-C)).exp)
      refine this.congr_deriv ?_
      simp only [id_eq, Pi.add_apply, Pi.pow_apply]
      push_cast
      ring
  have hanti : AntitoneOn E (Icc 0 X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
      (fun x _ => (hE x).continuousAt.continuousWithinAt)
      (fun x _ => (hE x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hE x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hx0 : 0 ≤ x := hx.1.le
    have hxX : x ≤ X := hx.2.le
    nlinarith [sq_nonneg (f x - f₁ x), sq_nonneg (f₁ x - f₂ x), sq_nonneg (f x - f₂ x),
      mul_nonneg hx0 (sq_nonneg (f₁ x - f₂ x)), mul_nonneg (sub_nonneg.2 hxX) (sq_nonneg (f₁ x)),
      mul_nonneg (sub_nonneg.2 hxX) (sq_nonneg (f₂ x)), sq_nonneg (f x), sq_nonneg (f₁ x),
      sq_nonneg (f₂ x)]
  have h0 : E 0 = 0 := by simp [E, i₀, i₁, i₂]
  have hXle := hanti ⟨le_rfl, hX⟩ ⟨hX, le_rfl⟩ hX
  rw [h0] at hXle
  have hpos := Real.exp_pos (-C * X)
  have : f X ^ 2 + f₁ X ^ 2 + f₂ X ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    simp only [E] at hXle
    linarith
  nlinarith [sq_nonneg (f X), sq_nonneg (f₁ X), sq_nonneg (f₂ X)]

/-- The energy estimate for `w‴ = a x w′ + b w` with zero data at `0`: `w = 0` on `[0, ∞)`. -/
theorem ode3_eq_zero_real_gen {a b : ℝ} {f f₁ f₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₂ : ∀ x, HasDerivAt f₂ (a * x * f₁ x + b * f x) x)
    (i₀ : f 0 = 0) (i₁ : f₁ 0 = 0) (i₂ : f₂ 0 = 0) {X : ℝ} (hX : 0 ≤ X) : f X = 0 := by
  set C := 2 + |a| * X + |b| with hC
  set E : ℝ → ℝ := fun x => (f x ^ 2 + f₁ x ^ 2 + f₂ x ^ 2) * Real.exp (-C * x)
  have hE : ∀ x, HasDerivAt E ((2 * f x * f₁ x + 2 * f₁ x * f₂ x + 2 * f₂ x *
      (a * x * f₁ x + b * f x) - C * (f x ^ 2 + f₁ x ^ 2 + f₂ x ^ 2)) * Real.exp (-C * x)) x :=
    fun x => by
      have := ((((h₀ x).pow 2).add ((h₁ x).pow 2)).add ((h₂ x).pow 2)).mul
        (((hasDerivAt_id x).const_mul (-C)).exp)
      refine this.congr_deriv ?_
      simp only [id_eq, Pi.add_apply, Pi.pow_apply]
      push_cast
      ring
  have hanti : AntitoneOn E (Icc 0 X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
      (fun x _ => (hE x).continuousAt.continuousWithinAt)
      (fun x _ => (hE x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Icc] at hx
    rw [(hE x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hx0 : 0 ≤ x := hx.1.le
    have hxX : x ≤ X := hx.2.le
    have k12 : |2 * f₁ x * f₂ x| ≤ f₁ x ^ 2 + f₂ x ^ 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (f₁ x + f₂ x)], by nlinarith [sq_nonneg (f₁ x - f₂ x)]⟩
    have k02 : |2 * f x * f₂ x| ≤ f x ^ 2 + f₂ x ^ 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (f x + f₂ x)], by nlinarith [sq_nonneg (f x - f₂ x)]⟩
    have t1 : a * x * (2 * f₁ x * f₂ x) ≤ |a| * X * (f₁ x ^ 2 + f₂ x ^ 2) := by
      calc a * x * (2 * f₁ x * f₂ x) ≤ |a * x * (2 * f₁ x * f₂ x)| := le_abs_self _
        _ = |a| * x * |2 * f₁ x * f₂ x| := by rw [abs_mul, abs_mul, abs_of_nonneg hx0]
        _ ≤ |a| * X * (f₁ x ^ 2 + f₂ x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxX (abs_nonneg a)) k12 (abs_nonneg _)
            (by positivity)
    have t2 : b * (2 * f x * f₂ x) ≤ |b| * (f x ^ 2 + f₂ x ^ 2) := by
      calc b * (2 * f x * f₂ x) ≤ |b * (2 * f x * f₂ x)| := le_abs_self _
        _ = |b| * |2 * f x * f₂ x| := abs_mul _ _
        _ ≤ |b| * (f x ^ 2 + f₂ x ^ 2) := mul_le_mul_of_nonneg_left k02 (abs_nonneg b)
    have hS : 0 ≤ |a| * X * (f x ^ 2 + f₁ x ^ 2) + |b| * f₁ x ^ 2 := by positivity
    rw [hC]
    have q1 := sq_nonneg (f x - f₁ x)
    have q2 := sq_nonneg (f₁ x - f₂ x)
    have q3 := sq_nonneg (f x)
    have q4 := sq_nonneg (f₂ x)
    have q5 : 0 ≤ |a| * X * f x ^ 2 := by positivity
    have q6 : 0 ≤ |b| * f₁ x ^ 2 := by positivity
    linarith
  have h0 : E 0 = 0 := by simp [E, i₀, i₁, i₂]
  have hXle := hanti ⟨le_rfl, hX⟩ ⟨hX, le_rfl⟩ hX
  rw [h0] at hXle
  have hpos := Real.exp_pos (-C * X)
  have : f X ^ 2 + f₁ X ^ 2 + f₂ X ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    simp only [E] at hXle
    linarith
  nlinarith [sq_nonneg (f X), sq_nonneg (f₁ X), sq_nonneg (f₂ X)]

/-- A real solution of 9.11.1 with zero data at `0` vanishes on `ℝ`. -/
theorem ode3_eq_zero_real_all {f f₁ f₂ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₂ : ∀ x, HasDerivAt f₂ (4 * x * f₁ x + 2 * f x) x)
    (i₀ : f 0 = 0) (i₁ : f₁ 0 = 0) (i₂ : f₂ 0 = 0) (X : ℝ) : f X = 0 := by
  rcases le_total 0 X with hX | hX
  · exact ode3_eq_zero_real h₀ h₁ h₂ i₀ i₁ i₂ hX
  · have h := ode3_eq_zero_real_gen (a := -4) (b := -2) (f := fun y => f (-y))
      (f₁ := fun y => -f₁ (-y)) (f₂ := fun y => f₂ (-y))
      (fun y => ((h₀ (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring))
      (fun y => (((h₁ (-y)).comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring))
      (fun y => by
        have := (h₂ (-y)).comp y (hasDerivAt_neg y)
        refine this.congr_deriv ?_
        ring)
      (by simpa using i₀) (by simpa using i₁) (by simpa using i₂) (X := -X) (by linarith)
    simpa using h

/-! ### Values at `0` -/

/-- **9.10.17** for real `a > 0`: `∫_0^∞ t^{a−1} Ai(t) dt = Γ(a)/(3^{(a+2)/3} Γ((a+2)/3))`. -/
theorem mellin_airyAi_real {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Airy.Ai t =
      Real.Gamma a / ((3 : ℝ) ^ ((a + 2) / 3) * Real.Gamma (a / 3 + 2 / 3)) := by
  have h := dlmf_9_10_17 (α := (a : ℂ)) (by simpa using ha)
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1) * (Airy.Ai t : ℂ) =
      ((∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Airy.Ai t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0 : ℝ) ≤ t := le_of_lt ht
    rw [ofReal_mul, ofReal_cpow ht]
    push_cast
    ring_nf
  have r : Gamma (a : ℂ) / ((3 : ℂ) ^ (((a : ℂ) + 2) / 3) * Gamma ((a : ℂ) / 3 + 2 / 3)) =
      ((Real.Gamma a / ((3 : ℝ) ^ ((a + 2) / 3) * Real.Gamma (a / 3 + 2 / 3)) : ℝ) : ℂ) := by
    rw [ofReal_div, ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      Complex.ofReal_cpow (by norm_num)]
    push_cast
    ring_nf
  rw [e, r] at h
  exact_mod_cast h

/-- `∫_0^∞ φ(ct²) dt = (1/(2√c)) ∫_0^∞ s^{−1/2} φ(s) ds`. -/
theorem integral_comp_mul_sq (hc : 0 < c) (φ : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), φ (c * t ^ 2) =
      1 / (2 * Real.sqrt c) * ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * φ s := by
  have h1 := integral_comp_rpow_Ioi (fun y => (1 / 2 : ℝ) * (y ^ (-(1 / 2) : ℝ) * φ (c * y)))
    (p := 2) two_ne_zero
  have h2 : ∫ t in Ioi (0 : ℝ), φ (c * t ^ 2) =
      ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      ((fun y => (1 / 2 : ℝ) * (y ^ (-(1 / 2) : ℝ) * φ (c * y))) (x ^ (2 : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : (0 : ℝ) < x := hx
    have e1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have e3 : (x ^ 2) ^ (-(1 / 2) : ℝ) = x⁻¹ := by
      rw [Real.rpow_neg (sq_nonneg x), ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
    rw [smul_eq_mul, Real.rpow_two, e1]
    beta_reduce
    rw [e3, abs_two]
    field_simp
  have h3 := integral_comp_mul_left_Ioi (fun s => (s / c) ^ (-(1 / 2) : ℝ) * φ s) 0 hc
  rw [h2, h1, integral_const_mul]
  have h4 : ∫ y in Ioi (0 : ℝ), y ^ (-(1 / 2) : ℝ) * φ (c * y) =
      ∫ y in Ioi (0 : ℝ), (c * y / c) ^ (-(1 / 2) : ℝ) * φ (c * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [mul_div_cancel_left₀ _ hc.ne']
  rw [h4, h3, mul_zero, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : (0 : ℝ) < s := hs
  rw [Real.div_rpow hs.le hc.le, Real.rpow_neg hc.le, Real.sqrt_eq_rpow]
  have hc12 : 0 < c ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hc _
  field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  norm_num

theorem integrableOn_rpow_mul_of_expDecay {a : ℝ} (ha : -1 < a) {φ : ℝ → ℝ} (h : ExpDecay φ) :
    IntegrableOn (fun s => s ^ a * φ s) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := h.bound 0
  have hI := (integrableOn_rpow_mul_exp_neg_mul_rpow ha (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M
  refine hI.mono' (((continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs)).mul
    h.1.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  have hs : (0 : ℝ) < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _), Real.rpow_one]
  calc s ^ a * |φ s| ≤ s ^ a * (M * Real.exp (-s / 2)) :=
        mul_le_mul_of_nonneg_left (hM s (by simpa using hs.le)) (Real.rpow_pos_of_pos hs _).le
    _ = M * (s ^ a * Real.exp (-(1 / 2) * s)) := by ring_nf

/-- `∫_0^∞ s^{−1/2} Ai′(s) ds = −2∫_0^∞ s^{3/2} Ai(s) ds` (by parts). -/
theorem integral_airyAiD_mul_rpow :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * Airy.AiD s =
      -2 * ∫ s in Ioi (0 : ℝ), s ^ (5 / 2 - 1 : ℝ) * Airy.Ai s := by
  set k : ℝ → ℝ := fun s => 2 * (s ^ (1 / 2 : ℝ) * Airy.AiD s)
  set k' : ℝ → ℝ := fun s => s ^ (-(1 / 2) : ℝ) * Airy.AiD s + 2 * (s ^ (5 / 2 - 1 : ℝ) * Airy.Ai s)
  have i1 := integrableOn_rpow_mul_of_expDecay (a := -(1 / 2)) (by norm_num) expDecay_airyAiD
  have i2 := integrableOn_rpow_mul_of_expDecay (a := 5 / 2 - 1) (by norm_num) expDecay_airyAi
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt k (k' s) s := fun s hs => by
    have hs : (0 : ℝ) < s := hs
    have := ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).mul
      (Airy.hasDerivAt_AiD s)).const_mul 2
    refine this.congr_deriv ?_
    simp only [k']
    have e1 : s ^ (1 / 2 - 1 : ℝ) = s ^ (-(1 / 2) : ℝ) := by norm_num
    have e2 : s ^ (5 / 2 - 1 : ℝ) = s ^ (1 / 2 : ℝ) * s := by
      rw [show (5 / 2 - 1 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hs.ne']
    rw [e1, e2]
    ring
  have hlim : Tendsto k atTop (𝓝 0) := by
    obtain ⟨M, -, hM⟩ := expDecay_airyAiD.bound 0
    have hT : Tendsto (fun s : ℝ => 2 * M * (2 * ((s / 2) ^ 1 * Real.exp (-(s / 2))))) atTop
        (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      simpa using (this.const_mul 2).const_mul (2 * M)
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have e : s ^ (1 / 2 : ℝ) ≤ s := by
      calc s ^ (1 / 2 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
        _ = s := Real.rpow_one s
    have h1 := hM s (by linarith)
    have hM0 : 0 ≤ M * Real.exp (-s / 2) := (abs_nonneg _).trans h1
    calc 2 * (s ^ (1 / 2 : ℝ) * |Airy.AiD s|) ≤ 2 * (s * (M * Real.exp (-s / 2))) := by
          gcongr
      _ = _ := by ring_nf
  have hcont : ContinuousWithinAt k (Ici 0) 0 :=
    ((continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).mul
      continuous_airyAiDReal))).continuousWithinAt
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (i1.add (i2.const_mul 2)) hlim
  have hk0 : k 0 = 0 := by simp [k]
  rw [hk0, sub_zero] at hI
  simp only [k'] at hI
  rw [integral_add (f := fun s => s ^ (-(1 / 2) : ℝ) * Airy.AiD s)
    (g := fun s => 2 * (s ^ (5 / 2 - 1 : ℝ) * Airy.Ai s)) i1 (i2.const_mul 2),
    integral_const_mul] at hI
  linarith

/-! ### The representation -/

/-- `c = 4^{1/3} = (2^{1/3})²`. -/
noncomputable def airySqC : ℝ := ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2

theorem airySqC_pos : 0 < airySqC := by unfold airySqC; positivity

theorem airySqC_cube : airySqC ^ 3 = 4 := by
  have ha := muldoon_gamma_facts.1
  unfold airySqC
  rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, ha]
  norm_num

theorem sqrt_airySqC : Real.sqrt airySqC = (2 : ℝ) ^ (1 / 3 : ℝ) := by
  unfold airySqC
  exact Real.sqrt_sq (by positivity)

theorem three_rpow_nat_sixth (n : ℕ) : (3 : ℝ) ^ ((n : ℝ) / 6) = ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- `G(0) = ∫_0^∞ Ai(ct²) dt` and friends, through 9.10.17. -/
theorem sqInt_airy_zero :
    sqInt airySqC Airy.Ai 0 = 1 / (2 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
      (Real.sqrt π / (((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 5 * Real.Gamma (5 / 6))) ∧
    sqInt airySqC Airy.AiD 0 = 1 / (2 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
      (-2 * (3 / 2 / ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 9)) ∧
    sqInt airySqC (fun u => u * Airy.Ai u) 0 = 1 / (2 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
      (3 * Real.sqrt π / (((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 7 * Real.Gamma (1 / 6))) := by
  have hsub : ∀ φ : ℝ → ℝ, sqInt airySqC φ 0 = 1 / (2 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
      ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * φ s := fun φ => by
    rw [sqInt, ← sqrt_airySqC, ← integral_comp_mul_sq airySqC_pos]
    simp only [zero_add]
  have g32 : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have g52 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have g76 : Real.Gamma (7 / 6) = 1 / 6 * Real.Gamma (1 / 6) := by
    rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have gp := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub]
    congr 1
    have := mellin_airyAi_real (a := 1 / 2) (by norm_num)
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, show ((1 / 2 + 2) / 3 : ℝ) = (5 : ℕ) / 6 by
      norm_num, show (1 / 2 / 3 + 2 / 3 : ℝ) = 5 / 6 by norm_num, three_rpow_nat_sixth,
      Real.Gamma_one_half_eq] at this
    exact this
  · rw [hsub, integral_airyAiD_mul_rpow]
    congr 2
    have := mellin_airyAi_real (a := 5 / 2) (by norm_num)
    rw [show ((5 / 2 + 2) / 3 : ℝ) = (9 : ℕ) / 6 by norm_num,
      show (5 / 2 / 3 + 2 / 3 : ℝ) = 3 / 2 by norm_num, three_rpow_nat_sixth, g52] at this
    rw [this]
    field_simp
  · rw [hsub]
    congr 1
    have := mellin_airyAi_real (a := 3 / 2) (by norm_num)
    rw [show ((3 / 2 + 2) / 3 : ℝ) = (7 : ℕ) / 6 by norm_num,
      show (3 / 2 / 3 + 2 / 3 : ℝ) = 7 / 6 by norm_num, three_rpow_nat_sixth, g76, g32] at this
    have g16 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)).ne'
    have e2 : 3 * Real.sqrt π / (((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 7 * Real.Gamma (1 / 6)) =
        ∫ t in Ioi (0 : ℝ), t ^ (3 / 2 - 1 : ℝ) * Airy.Ai t := by
      rw [this]; field_simp; ring
    rw [e2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs : (0 : ℝ) < s := hs
    have e : s ^ (3 / 2 - 1 : ℝ) = s ^ (-(1 / 2) : ℝ) * s := by
      rw [show (3 / 2 - 1 : ℝ) = -(1 / 2) + 1 by norm_num, Real.rpow_add_one hs.ne']
    rw [e]
    ring

/-- **`Ai²(x) = (c/π) ∫_0^∞ Ai(c(x + t²)) dt`**, `c = 4^{1/3}`, all real `x`. -/
theorem airyAi_sq_eq_sqInt (x : ℝ) :
    Airy.Ai x ^ 2 = airySqC / π * sqInt airySqC Airy.Ai x := by
  set c := airySqC
  have hc := airySqC_pos
  have hπ := Real.pi_pos
  set K : ℝ := π / c
  have d0 := hasDerivAt_sqInt hc Airy.hasDerivAt_Ai expDecay_airyAi expDecay_airyAiD
  have d1 := hasDerivAt_sqInt hc Airy.hasDerivAt_AiD expDecay_airyAiD expDecay_mul_airyAi
  have d2 := hasDerivAt_sqInt hc (φ := fun u => u * Airy.Ai u)
    (φ' := fun u => Airy.Ai u + u * Airy.AiD u)
    (fun u => ((hasDerivAt_id u).mul (Airy.hasDerivAt_Ai u)).congr_deriv (by simp))
    expDecay_mul_airyAi (expDecay_airyAi.add expDecay_mul_airyAiD)
  have h := ode3_eq_zero_real_all (f := fun x => sqInt c Airy.Ai x - K * Airy.Ai x ^ 2)
    (f₁ := fun x => c * sqInt c Airy.AiD x - K * (2 * Airy.Ai x * Airy.AiD x))
    (f₂ := fun x => c ^ 2 * sqInt c (fun u => u * Airy.Ai u) x -
      K * (2 * Airy.AiD x ^ 2 + 2 * x * Airy.Ai x ^ 2))
    (fun x => ((d0 x).sub (((Airy.hasDerivAt_Ai x).pow 2).const_mul K)).congr_deriv (by
      push_cast; ring))
    (fun x => (((d1 x).const_mul c).sub ((((Airy.hasDerivAt_Ai x).const_mul 2).mul
      (Airy.hasDerivAt_AiD x)).const_mul K)).congr_deriv (by ring))
    (fun x => (((d2 x).const_mul (c ^ 2)).sub (((((Airy.hasDerivAt_AiD x).pow 2).const_mul 2).add
      (((hasDerivAt_id x).const_mul 2).mul ((Airy.hasDerivAt_Ai x).pow 2))).const_mul
        K)).congr_deriv
      (by
        have := sqInt_ode hc airySqC_cube x
        simp only [id_eq, Pi.pow_apply]
        push_cast
        linear_combination this))
    ?_ ?_ ?_ x
  · have hK : K ≠ 0 := by positivity
    have hc0 : c ≠ 0 := airySqC_pos.ne'
    simp only [K] at h
    have e : sqInt c Airy.Ai x = π / c * Airy.Ai x ^ 2 := by linarith
    rw [e]
    field_simp
  all_goals
    obtain ⟨ha, hb, h3, hb4, hb2, hd16, hd13⟩ := muldoon_gamma_facts
    have hr := gamma_third_mul_gamma_two_thirds
    obtain ⟨s0, s1, s2⟩ := sqInt_airy_zero
    simp only [Airy.Ai_zero, Airy.AiD_zero, s0, s1, s2, K, c]
    simp only [airySqC, Airy.c₁, Airy.c₂, hb4, hb2]
    set a := (2 : ℝ) ^ (1 / 3 : ℝ)
    set b := (3 : ℝ) ^ (1 / 6 : ℝ)
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
    have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
    have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
    have g16 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)).ne'
    have g56 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6)).ne'
    have hsp := Real.sq_sqrt Real.pi_pos.le
    have hπ0 := Real.pi_pos.ne'
    rw [h3] at hr
  · have e56 : Real.Gamma (5 / 6) = Real.Gamma (2 / 3) * a * Real.sqrt π / Real.Gamma (1 / 3) := by
      rw [eq_div_iff g1, mul_comm, hd13]
    have e1 : Real.Gamma (1 / 3) = 2 * π / b ^ 3 / Real.Gamma (2 / 3) := by
      rw [eq_div_iff g2, hr]
    rw [e56, e1]
    field_simp
    linear_combination (0 : ℝ) * ha
  · have e1 : Real.Gamma (1 / 3) = 2 * π / b ^ 3 / Real.Gamma (2 / 3) := by
      rw [eq_div_iff g2, hr]
    rw [e1]
    field_simp
    linear_combination (-3 : ℝ) * ha + 2 * hb
  · have e16 : Real.Gamma (1 / 6) =
        Real.Gamma (1 / 3) * a ^ 2 * Real.sqrt π / Real.Gamma (2 / 3) := by
      rw [eq_div_iff g2, hd16]
    have e2 : Real.Gamma (2 / 3) = 2 * π / b ^ 3 / Real.Gamma (1 / 3) := by
      rw [eq_div_iff g1, mul_comm, hr]
    rw [e16, e2]
    field_simp
    linear_combination 6 * π ^ 2 * ha - 4 * π ^ 2 * hb

end Azurite.DLMF
