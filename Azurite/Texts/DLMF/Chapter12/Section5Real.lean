/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32
public import Azurite.Texts.DLMF.Chapter10.Section32MB
public import Azurite.Texts.DLMF.Chapter10.Section39
public import Azurite.Texts.DLMF.Chapter11.Section9Integral
public import Azurite.Texts.DLMF.Chapter12.Section4
public import Azurite.Texts.DLMF.Chapter12.Section5

@[expose] public section

/-!
# DLMF §12.5(i): the integrals 12.5.2–12.5.4

* **12.5.2** (`dlmf_12_5_2`). For `x > 0`, `e^{−xt} = (xt/(2√π))∫₀^∞τ^{−3/2}e^{−τ−x²t²/(4τ)}dτ` (`integral_subordinator`; 10.32.10 for `K_½`). Put this into 12.5.1
  and integrate over `t` first. Both sides are holomorphic for `ℜz > 0`.
* **12.5.3** (`dlmf_12_5_3`, `ℜa > −3/2`). By 12.8.2 and 12.5.2 for `a + 1`, the two sides, multiplied by `e^{¼z²}`, have the same derivative; both tend to
  `√π 2^{−½a−¼}/Γ(¾ + ½a)` as `z → 0+`.
* **12.5.4** (`dlmf_12_5_4`): 12.2.18 and 12.5.1.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### `∫₀^∞t^{p−1}e^{−t}(ζ + 2t)^{−s}dt` -/

/-- `(1 + t)^N ≤ Ce^{½t}`, `t ≥ 0`. -/
theorem one_add_rpow_le_exp_half {N : ℝ} (hN : 0 ≤ N) {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ N ≤ (2 * N + 1) ^ N * Real.exp (t / 2) := by
  have h1 : 1 + t ≤ (2 * N + 1) * Real.exp (t / (2 * N + 1)) := by
    have h2 := Real.add_one_le_exp (t / (2 * N + 1))
    have h3 : 1 + t ≤ (2 * N + 1) * (t / (2 * N + 1) + 1) := by field_simp; linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (1 + t) ^ N ≤ ((2 * N + 1) * Real.exp (t / (2 * N + 1))) ^ N := Real.rpow_le_rpow (by positivity) h1 hN
    _ = (2 * N + 1) ^ N * Real.exp (t / (2 * N + 1) * N) := by rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith

theorem integrableOn_rpow_exp_one_add {σ N : ℝ} (hσ : 0 < σ) (hN : 0 ≤ N) (K : ℝ) :
    IntegrableOn (fun t : ℝ => K * (t ^ (σ - 1) * Real.exp (-t) * (1 + t) ^ N)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => (2 * N + 1) ^ N * (t ^ (σ - 1) * Real.exp (-(1 / 2) * t ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by norm_num)).const_mul _
  refine Integrable.const_mul (Integrable.mono' h ?_ ?_) K
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := ht
    exact (((Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).mul (by fun_prop)).mul
      (ContinuousAt.rpow_const (by fun_prop) (Or.inr hN))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_one]
    calc _ ≤ t ^ (σ - 1) * Real.exp (-t) * ((2 * N + 1) ^ N * Real.exp (t / 2)) := mul_le_mul_of_nonneg_left (one_add_rpow_le_exp_half hN ht0.le) (by positivity)
      _ = _ := by rw [show -t = -(1 / 2) * t + -(t / 2) by ring, Real.exp_add, Real.exp_neg (t / 2)]; field_simp

/-- Bounds of `(ζ + 2t)^{−s}`, uniform for `ζ` near `ζ₀ ∉ (−∞, 0]`, `t ≥ 0`. -/
theorem exists_norm_shift_cpow_le (s : ℂ) {ζ₀ : ℂ} (h0 : ζ₀ ∈ slitPlane) : ∃ δ > 0, ∃ K : ℝ, Metric.ball ζ₀ δ ⊆ slitPlane ∧
    ∀ ζ ∈ Metric.ball ζ₀ δ, ∀ t : ℝ, 0 ≤ t → ‖(ζ + 2 * t) ^ (-s)‖ ≤ K * (1 + t) ^ |s.re| := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_slitPlane.mem_nhds h0)
  obtain ⟨ζ₁, hζ₁, hmin⟩ := (isCompact_closedBall ζ₀ δ).exists_isMinOn ⟨ζ₀, Metric.mem_closedBall_self hδ.le⟩
    (f := fun ζ : ℂ => (‖ζ‖ + ζ.re) / 2) (by fun_prop)
  set c := (‖ζ₁‖ + ζ₁.re) / 2 with hc
  have hc0 : 0 < c := half_pos (norm_add_re_pos (hsub hζ₁))
  set M := ‖ζ₀‖ + δ + 2 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨δ, hδ, Real.exp (π * |s.im|) * (c ^ (-s.re) + M ^ |s.re|), fun ζ hζ => hsub (Metric.ball_subset_closedBall hζ), fun ζ hζ t ht => ?_⟩
  have hsl := hsub (Metric.ball_subset_closedBall hζ)
  have hz0 : 0 < ‖ζ‖ := norm_pos_iff.2 (slitPlane_ne_zero hsl)
  have hw : ζ + 2 * t ∈ slitPlane := by
    have := add_nonneg_mem_slitPlane hsl (show 0 ≤ 2 * t by positivity)
    simpa using this
  have hlow : c ≤ ‖ζ + 2 * t‖ := by
    have h1 := norm_add_ofReal_ge_mul hsl (show 0 ≤ 2 * t by positivity)
    have h2 : (‖ζ₁‖ + ζ₁.re) / 2 ≤ (‖ζ‖ + ζ.re) / 2 := hmin (Metric.ball_subset_closedBall hζ)
    have h3 := norm_add_re_pos hsl
    have h4 : (‖ζ‖ + ζ.re) / 2 ≤ (‖ζ‖ + ζ.re) / (2 * ‖ζ‖) * (‖ζ‖ + 2 * t) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos (by positivity)]; nlinarith [mul_nonneg h3.le ht]
    push_cast at h1
    exact (h2.trans h4).trans h1
  have hup : ‖ζ + 2 * t‖ ≤ M * (1 + t) := by
    have h1 := norm_add_le ζ (2 * t)
    have h2 : ‖(2 * t : ℂ)‖ = 2 * t := by rw [show (2 * t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖ζ‖ ≤ ‖ζ₀‖ + δ := by
      have := norm_sub_norm_le ζ ζ₀
      have h4 : ‖ζ - ζ₀‖ < δ := by rw [← dist_eq_norm]; exact hζ
      linarith
    rw [h2] at h1
    have h5 : 0 ≤ (‖ζ₀‖ + δ) * t := by positivity
    simp only [hM]; nlinarith
  have hpos : 0 < ‖ζ + 2 * t‖ := hc0.trans_le hlow
  have h1t : 1 ≤ (1 + t) ^ |s.re| := Real.one_le_rpow (by linarith) (abs_nonneg _)
  have hpow : ‖ζ + 2 * t‖ ^ (-s.re) ≤ (c ^ (-s.re) + M ^ |s.re|) * (1 + t) ^ |s.re| := by
    have hcp : 0 < c ^ (-s.re) := Real.rpow_pos_of_pos hc0 _
    have hMp : 0 < M ^ |s.re| := Real.rpow_pos_of_pos hM0 _
    rcases le_total 0 s.re with h | h
    · calc _ ≤ c ^ (-s.re) := Real.rpow_le_rpow_of_nonpos hc0 hlow (by linarith)
        _ ≤ c ^ (-s.re) + M ^ |s.re| := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h1t
    · calc _ ≤ (M * (1 + t)) ^ (-s.re) := Real.rpow_le_rpow hpos.le hup (by linarith)
        _ = M ^ |s.re| * (1 + t) ^ |s.re| := by rw [abs_of_nonpos h, Real.mul_rpow hM0.le (by linarith)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [norm_cpow_of_ne_zero (slitPlane_ne_zero hw), neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
  have harg : Real.exp (-(arg (ζ + 2 * t) * -s.im)) ≤ Real.exp (π * |s.im|) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_neg, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  calc _ ≤ (c ^ (-s.re) + M ^ |s.re|) * (1 + t) ^ |s.re| * Real.exp (π * |s.im|) := mul_le_mul hpow harg (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- `∫₀^∞t^{p−1}e^{−t}(ζ + 2t)^{−s}dt`. -/
noncomputable def pcfShift (p s ζ : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-s)

theorem aestronglyMeasurable_pcfShift (p s : ℂ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-s)) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have hw : ζ + 2 * t ∈ slitPlane := by
    have := add_nonneg_mem_slitPlane hζ (show 0 ≤ 2 * t from mul_nonneg two_pos.le (le_of_lt ht))
    simpa using this
  exact (((hasDerivAt_cpow_ofReal (p - 1) ht).continuousAt.mul (by fun_prop)).mul
    ((by fun_prop : ContinuousAt (fun t : ℝ => ζ + 2 * (t : ℂ)) t).cpow continuousAt_const hw)).continuousWithinAt

theorem norm_pcfShift_integrand_le {p s : ℂ} {ζ : ℂ} {K t : ℝ} (ht : 0 < t) (h : ‖(ζ + 2 * t) ^ (-s)‖ ≤ K * (1 + t) ^ |s.re|) :
    ‖(t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-s)‖ ≤ K * (t ^ (p.re - 1) * Real.exp (-t) * (1 + t) ^ |s.re|) := by
  rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht, norm_exp, sub_re, one_re, neg_re, ofReal_re]
  calc _ ≤ t ^ (p.re - 1) * Real.exp (-t) * (K * (1 + t) ^ |s.re|) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem integrableOn_pcfShift {p : ℂ} (hp : 0 < p.re) (s : ℂ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-s)) (Ioi 0) := by
  obtain ⟨δ, hδ, K, -, hK⟩ := exists_norm_shift_cpow_le s hζ
  exact Integrable.mono' (integrableOn_rpow_exp_one_add hp (abs_nonneg s.re) K) (aestronglyMeasurable_pcfShift p s hζ)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => norm_pcfShift_integrand_le ht (hK ζ (Metric.mem_ball_self hδ) t (le_of_lt ht))))

/-- `d/dζ ∫t^{p−1}e^{−t}(ζ + 2t)^{−s} = −s∫t^{p−1}e^{−t}(ζ + 2t)^{−s−1}`, `ζ ∉ (−∞, 0]`. -/
theorem hasDerivAt_pcfShift {p : ℂ} (hp : 0 < p.re) (s : ℂ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) : HasDerivAt (pcfShift p s) (-s * pcfShift p (s + 1) ζ) ζ := by
  obtain ⟨δ, hδ, K, hsub, hK⟩ := exists_norm_shift_cpow_le (s + 1) hζ
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := ζ) (s := Metric.ball ζ δ)
    (F := fun ζ t => (t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-s))
    (F' := fun ζ t => -s * ((t : ℂ) ^ (p - 1) * cexp (-t) * (ζ + 2 * t) ^ (-(s + 1))))
    (bound := fun t => ‖s‖ * (K * (t ^ (p.re - 1) * Real.exp (-t) * (1 + t) ^ |(s + 1).re|)))
    (Metric.ball_mem_nhds ζ hδ) (by filter_upwards [Metric.ball_mem_nhds ζ hδ] with w hw using aestronglyMeasurable_pcfShift p s (hsub hw)) (integrableOn_pcfShift hp s hζ)
    ((aestronglyMeasurable_pcfShift p (s + 1) hζ).const_mul (-s))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht w hw => by
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (norm_pcfShift_integrand_le ht (hK w hw t (le_of_lt ht))) (norm_nonneg s)))
    ((integrableOn_rpow_exp_one_add hp (abs_nonneg _) K).const_mul ‖s‖)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht w hw => by
      have hm : w + 2 * t ∈ slitPlane := by
        have := add_nonneg_mem_slitPlane (hsub hw) (show 0 ≤ 2 * t from mul_nonneg two_pos.le (le_of_lt ht))
        simpa using this
      have h1 := ((hasDerivAt_id w).add_const (2 * (t : ℂ))).cpow_const (c := -s) hm
      refine (h1.const_mul ((t : ℂ) ^ (p - 1) * cexp (-t))).congr_deriv ?_
      simp only [id]
      rw [show -(s + 1) = -s - 1 by ring]; ring))
  refine h.2.congr_deriv ?_
  rw [integral_const_mul]; rfl

/-! ### 12.5.2 -/

/-- `∫₀^∞τ^{−3/2}e^{−τ−y²/(4τ)}dτ = (2√π/y)e^{−y}`, `y > 0`. -/
theorem integral_subordinator {y : ℝ} (hy : 0 < y) : IntegrableOn (fun τ : ℝ => τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ))) (Ioi 0) ∧
    ∫ τ in Ioi (0 : ℝ), τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) = 2 * √π / y * Real.exp (-y) := by
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hπ := Real.pi_pos
  have h := dlmf_10_32_10 (1 / 2) hyc (by rw [arg_ofReal_of_nonneg hy.le, abs_zero]; positivity)
  have hK := dlmf_10_39_2 (Complex.ofReal_mem_slitPlane.2 hy)
  rw [hK.1, hK.2] at h
  have e : ∀ τ ∈ Ioi (0 : ℝ), cexp (-(τ : ℂ) - (y : ℂ) ^ 2 / (4 * τ)) / (τ : ℂ) ^ (1 / 2 + 1 : ℂ) = ((τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) : ℝ) : ℂ) := fun τ hτ => by
    have hτ0 : (0 : ℝ) < τ := hτ
    rw [ofReal_mul, ofReal_cpow hτ0.le, div_eq_mul_inv, ← cpow_neg]; push_cast; rw [mul_comm]; congr 2; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal] at h
  have e1 : (π / (2 * (y : ℂ))) ^ (1 / 2 : ℂ) = ((√(π / (2 * y)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  have e2 : (1 / 2 * (y : ℂ)) ^ (1 / 2 : ℂ) = ((√(1 / 2 * y) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  rw [e1, e2, show cexp (-(y : ℂ)) = Real.exp (-y) by push_cast; rfl] at h
  have h' : √(π / (2 * y)) * Real.exp (-y) = 1 / 2 * √(1 / 2 * y) * ∫ τ in Ioi (0 : ℝ), τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl] at h
    exact_mod_cast h
  have hs : √(1 / 2 * y) * √(π / (2 * y)) = √π / 2 := by
    rw [← Real.sqrt_mul (by positivity), show 1 / 2 * y * (π / (2 * y)) = π / 2 ^ 2 by field_simp, Real.sqrt_div hπ.le, Real.sqrt_sq two_pos.le]
  have hs2 : √(1 / 2 * y) * √(1 / 2 * y) = 1 / 2 * y := Real.mul_self_sqrt (by positivity)
  have hval : ∫ τ in Ioi (0 : ℝ), τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) = 2 * √π / y * Real.exp (-y) := by
    generalize ∫ τ in Ioi (0 : ℝ), τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) = A at h' ⊢
    have h1 : √(1 / 2 * y) * (√(π / (2 * y)) * Real.exp (-y)) = 1 / 2 * (√(1 / 2 * y) * √(1 / 2 * y)) * A := by rw [h']; ring
    rw [← mul_assoc, hs, hs2] at h1
    field_simp; linarith
  refine ⟨?_, hval⟩
  by_contra hn
  rw [integral_undef hn] at hval
  have : 0 < 2 * √π / y * Real.exp (-y) := by have := Real.sqrt_pos.2 hπ; positivity
  linarith

/-- 12.5.2 for `z = x > 0`, in terms of `pcfJ`. -/
theorem pcfJ_eq_pcfShift_real {a : ℂ} (ha : -1 / 2 < a.re) {x : ℝ} (hx : 0 < x) :
    2 * √π / x * pcfJ (a + 1 / 2) x = 1 / 2 * Gamma (a / 2 + 3 / 4) * 4 ^ (a / 2 + 3 / 4) * pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) (x ^ 2) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hs : 0 < (a + 1 / 2).re := by rw [add_re]; norm_num; linarith
  have hw : 0 < (a + 3 / 2).re := by rw [add_re]; norm_num; linarith
  set S : ℝ → ℝ → ℝ := fun y τ => τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ - y ^ 2 / (4 * τ)) with hS
  set F : ℝ → ℝ → ℂ := fun t τ => (t : ℂ) ^ (a + 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * ((S (x * t) τ : ℝ) : ℂ) with hF
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF, hS, Function.uncurry_def]
    fun_prop
  have hinner (t : ℝ) (ht : 0 < t) : ∫ τ in Ioi (0 : ℝ), F t τ = 2 * √π / x * ((t : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + x * t))) := by
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, (integral_subordinator (mul_pos hx ht)).2, cpow_sub _ _ htc, cpow_one, neg_add, Complex.exp_add]
    push_cast; field_simp
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (Integrable.ofReal (𝕜 := ℂ) (integral_subordinator (mul_pos hx ht)).1).const_mul ((t : ℂ) ^ (a + 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)))
    · have hi := (integrableOn_pcfJ hs x).norm.const_mul (2 * √π / x)
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      have e1 : ∀ τ ∈ Ioi (0 : ℝ), ‖Function.uncurry F (t, τ)‖ = ‖(t : ℂ) ^ (a + 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2))‖ * S (x * t) τ := fun τ hτ => by
        have hτ0 : (0 : ℝ) < τ := hτ
        simp only [hF, Function.uncurry_apply_pair]
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by simp only [hS]; positivity)]
      rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul, (integral_subordinator (mul_pos hx ht0)).2, neg_add, Complex.exp_add, cpow_sub _ _ htc, cpow_one,
        norm_mul, norm_mul, norm_mul, norm_div, show -((x : ℂ) * t) = ((-(x * t) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, norm_real, norm_real,
        Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (Real.exp_pos _).le]
      field_simp
  have hswap := integral_integral_swap hint
  have hL : ∫ t in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), F t τ = 2 * √π / x * pcfJ (a + 1 / 2) x := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => hinner t ht, integral_const_mul]; rfl
  have hR : ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F t τ = 1 / 2 * Gamma (a / 2 + 3 / 4) * 4 ^ (a / 2 + 3 / 4) * pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) (x ^ 2) := by
    rw [pcfShift, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : (0 : ℝ) < τ := hτ
    have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ0.ne'
    set q : ℝ := (x ^ 2 + 2 * τ) * (4 * τ)⁻¹ with hq
    have hq0 : 0 < q := by positivity
    have e1 : ∀ t : ℝ, F t τ = ((τ ^ (-(3 / 2) : ℝ) * Real.exp (-τ) : ℝ) : ℂ) * ((t : ℂ) ^ (a + 3 / 2 - 1) * cexp (-((q : ℂ) * (t : ℂ) ^ 2))) := fun t => by
      have e2 : Real.exp (-τ - (x * t) ^ 2 / (4 * τ)) = Real.exp (-τ) * Real.exp (-((x * t) ^ 2 / (4 * τ))) := by rw [← Real.exp_add]; congr 1
      have e3 : cexp (-((q : ℂ) * (t : ℂ) ^ 2)) = cexp (-(1 / 2 * (t : ℂ) ^ 2)) * ((Real.exp (-((x * t) ^ 2 / (4 * τ))) : ℝ) : ℂ) := by
        rw [ofReal_exp, ← Complex.exp_add]; congr 1; simp only [hq]; push_cast; field_simp; ring
      simp only [hF, hS]
      rw [e2, e3, show a + 3 / 2 - 1 = a + 1 / 2 by ring]; push_cast; ring
    rw [show (fun t => F t τ) = fun t => _ from funext e1, integral_const_mul, integral_cpow_mul_cexp_neg_sq hw (by simpa using hq0), show (a + 3 / 2) / 2 = a / 2 + 3 / 4 by ring]
    have e4 : (q : ℂ) ^ (-(a / 2 + 3 / 4)) = ((x : ℂ) ^ 2 + 2 * τ) ^ (-(a / 2 + 3 / 4)) * (4 ^ (a / 2 + 3 / 4) * (τ : ℂ) ^ (a / 2 + 3 / 4)) := by
      have h4 : (((4 * τ)⁻¹ : ℝ) : ℂ) ^ (-(a / 2 + 3 / 4)) = 4 ^ (a / 2 + 3 / 4) * (τ : ℂ) ^ (a / 2 + 3 / 4) := by
        have h5 : arg (((4 * τ : ℝ)) : ℂ) ≠ π := by rw [arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne
        rw [ofReal_inv, inv_cpow _ _ h5, cpow_neg, inv_inv, ofReal_mul, ofReal_mul_cpow (by norm_num)]; push_cast; rfl
      rw [hq, ofReal_mul, ofReal_mul_cpow (by positivity), h4]; push_cast; rfl
    have e5 : (τ : ℂ) ^ (a / 2 + 1 / 4 - 1) = ((τ ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * (τ : ℂ) ^ (a / 2 + 3 / 4) := by
      rw [ofReal_cpow hτ0.le, ← cpow_add _ _ hτc]; congr 1; push_cast; ring
    rw [e4, e5]; push_cast; ring
  rw [← hL, hswap, hR]

theorem re_half_add (a : ℂ) (c : ℝ) : (a / 2 + c).re = a.re / 2 + c := by
  rw [add_re, ofReal_re, show a / 2 = a / ((2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]

/-- `Γ(½ + a)√π = 2^{a−½}Γ(½a + ¼)Γ(½a + ¾)`. -/
theorem Gamma_half_add_dup (a : ℂ) : Gamma (1 / 2 + a) * √π * 2 = 2 ^ (a + 1 / 2) * (Gamma (a / 2 + 1 / 4) * Gamma (a / 2 + 3 / 4)) := by
  have h := Complex.Gamma_mul_Gamma_add_half (a / 2 + 1 / 4)
  rw [show a / 2 + 1 / 4 + 1 / 2 = a / 2 + 3 / 4 by ring, show 2 * (a / 2 + 1 / 4) = 1 / 2 + a by ring] at h
  have h2 : (2 : ℂ) ^ (a + 1 / 2) * 2 ^ (1 - (1 / 2 + a)) = 2 := by rw [← cpow_add _ _ two_ne_zero, show a + 1 / 2 + (1 - (1 / 2 + a)) = 1 by ring, cpow_one]
  rw [h]; linear_combination -(Gamma (1 / 2 + a) * √π) * h2

/-- **DLMF 12.5.2**: `U(a, z) = (ze^{−¼z²}/Γ(¼ + ½a))∫₀^∞t^{½a−¾}e^{−t}(z² + 2t)^{−½a−¾}dt`, `ℜa > −½`, `|ph z| < ½π`. -/
theorem dlmf_12_5_2 {a : ℂ} (ha : -1 / 2 < a.re) {z : ℂ} (hz : 0 < z.re) : pcfU a z =
    z * cexp (-(1 / 4 * z ^ 2)) / Gamma (1 / 4 + a / 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a / 2 - 3 / 4) * cexp (-t) * (z ^ 2 + 2 * t) ^ (-(a / 2) - 3 / 4) := by
  have hp : 0 < (a / 2 + 1 / 4).re := by
    have := re_half_add a (1 / 4); push_cast at this; rw [this]; linarith
  have hs : 0 < (a / 2 + 3 / 4).re := by
    have := re_half_add a (3 / 4); push_cast at this; rw [this]; linarith
  have hGp := Complex.Gamma_ne_zero_of_re_pos hp
  have hGs := Complex.Gamma_ne_zero_of_re_pos hs
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [add_re]; norm_num; linarith)
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hL : DifferentiableOn ℂ (pcfU a) {z : ℂ | 0 < z.re} := fun z _ => (isPCFOn_pcfU a z (mem_univ z)).1.differentiableAt.differentiableWithinAt
  have hR : DifferentiableOn ℂ (fun z => z * cexp (-(1 / 4 * z ^ 2)) / Gamma (a / 2 + 1 / 4) * pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) (z ^ 2)) {z : ℂ | 0 < z.re} := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z => pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) (z ^ 2)) z :=
      (hasDerivAt_pcfShift hp _ (sq_mem_slitPlane hz)).differentiableAt.comp z (f := fun z : ℂ => z ^ 2) (by fun_prop)
    exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z * cexp (-(1 / 4 * z ^ 2)) / Gamma (a / 2 + 1 / 4)) z).mul h1).differentiableWithinAt
  have key : pcfU a z = z * cexp (-(1 / 4 * z ^ 2)) / Gamma (a / 2 + 1 / 4) * pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) (z ^ 2) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hU) (hR.analyticOnNhd hU) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp)
      (frequently_real_near_one fun x hx => ?_) hz
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have h := pcfJ_eq_pcfShift_real ha hx
    have h1 := dlmf_12_5_1 ha (x : ℂ)
    rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + x * t))) = pcfJ (a + 1 / 2) x by rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring]] at h1
    have hd := Gamma_half_add_dup a
    have h44 (s : ℂ) : (4 : ℂ) ^ s = 2 ^ s * 2 ^ s := by
      have := ofReal_mul_cpow two_pos.le ((2 : ℝ) : ℂ) s
      rw [show ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = 4 by norm_num] at this
      rw [this]; push_cast; rfl
    have h4 : (4 : ℂ) ^ (a / 2 + 3 / 4) = 2 * 2 ^ (a + 1 / 2) := by
      rw [h44, ← cpow_add _ _ two_ne_zero, show a / 2 + 3 / 4 + (a / 2 + 3 / 4) = a + 1 / 2 + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one, mul_comm]
    have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [h4] at h
    rw [h1]
    generalize pcfJ (a + 1 / 2) x = J at h ⊢
    generalize pcfShift (a / 2 + 1 / 4) (a / 2 + 3 / 4) ((x : ℂ) ^ 2) = Y at h ⊢
    generalize Gamma (a / 2 + 3 / 4) = gs at *
    generalize Gamma (a / 2 + 1 / 4) = gp at *
    generalize Gamma (1 / 2 + a) = g at *
    generalize (2 : ℂ) ^ (a + 1 / 2) = w at *
    generalize ((√π : ℝ) : ℂ) = r at *
    generalize cexp (-(1 / 4 * (x : ℂ) ^ 2)) = E
    have h5 : J = x * gs * w * Y / (2 * r) := by field_simp at h ⊢; linear_combination h
    rw [h5]; field_simp; linear_combination (-(E * Y)) * hd
  rw [key, pcfShift, add_comm (1 / 4 : ℂ), show a / 2 + 1 / 4 - 1 = a / 2 - 3 / 4 by ring, show -(a / 2 + 3 / 4) = -(a / 2) - 3 / 4 by ring]

/-! ### 12.5.3 -/

theorem tendsto_pcfShift_zero {p r : ℂ} (hp : 0 < p.re) (hpr : 0 < (p - r).re) :
    Tendsto (fun x : ℝ => pcfShift p r ((x : ℂ) ^ 2)) (𝓝[>] 0) (𝓝 (2 ^ (-r) * Gamma (p - r))) := by
  have e1 : (2 : ℂ) ^ (-r) * Gamma (p - r) = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-t) * (2 * t) ^ (-r) := by
    rw [Complex.Gamma_eq_integral hpr, GammaIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have e2 : (2 * (t : ℂ)) ^ (-r) = 2 ^ (-r) * (t : ℂ) ^ (-r) := by
      have := ofReal_mul_cpow two_pos.le (t : ℂ) (-r); push_cast at this; exact this
    rw [e2, show p - r - 1 = p - 1 + -r by ring, cpow_add _ _ htc]; push_cast; ring
  rw [e1]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => t ^ (p.re - 1) * Real.exp (-t) * (2 ^ (-r.re) * t ^ (-r.re) + 2 ^ |r.re| * (1 + t) ^ |r.re|)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact aestronglyMeasurable_pcfShift p r (sq_mem_slitPlane (by simpa using hx))
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hb : 0 < x ^ 2 + 2 * t := by positivity
    rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, norm_exp, sub_re, one_re, neg_re, ofReal_re, show (x : ℂ) ^ 2 + 2 * t = ((x ^ 2 + 2 * t : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_ofReal_pos hb, neg_re]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 0 ≤ (2 : ℝ) ^ (-r.re) * t ^ (-r.re) := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ |r.re| * (1 + t) ^ |r.re| := by positivity
    rcases le_total 0 r.re with h | h
    · have h3 : (x ^ 2 + 2 * t) ^ (-r.re) ≤ (2 * t) ^ (-r.re) := Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg x]) (by linarith)
      rw [Real.mul_rpow two_pos.le ht0.le] at h3; linarith
    · have h3 : (x ^ 2 + 2 * t) ^ (-r.re) ≤ (2 * (1 + t)) ^ (-r.re) := Real.rpow_le_rpow hb.le (by nlinarith [hx.1, hx.2]) (by linarith)
      rw [Real.mul_rpow two_pos.le (by linarith)] at h3
      rw [abs_of_nonpos h] at h2 ⊢; linarith
  · have hpr' : 0 < p.re - r.re := by rwa [sub_re] at hpr
    have i1 := (integrableOn_rpow_exp_one_add hpr' le_rfl (2 ^ (-r.re)))
    have i2 := integrableOn_rpow_exp_one_add hp (abs_nonneg r.re) (2 ^ |r.re|)
    refine (i1.add i2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [Pi.add_apply]
    rw [Real.rpow_zero, show p.re - r.re - 1 = p.re - 1 + -r.re by ring, Real.rpow_add ht0]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hsl : (0 : ℂ) ^ 2 + 2 * t ∈ slitPlane := by
      rw [show (0 : ℂ) ^ 2 + 2 * t = ((2 * t : ℝ) : ℂ) by push_cast; ring]; exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    have hc : ContinuousAt (fun x : ℝ => (t : ℂ) ^ (p - 1) * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ (-r)) 0 := by
      refine continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
      simpa using hsl
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h

/-- **DLMF 12.5.3**: `U(a, z) = (e^{−¼z²}/Γ(¾ + ½a))∫₀^∞t^{½a−¼}e^{−t}(z² + 2t)^{−½a−¼}dt`, `ℜa > −3/2`, `|ph z| < ½π`. -/
theorem dlmf_12_5_3 {a : ℂ} (ha : -3 / 2 < a.re) {z : ℂ} (hz : 0 < z.re) : pcfU a z =
    cexp (-(1 / 4 * z ^ 2)) / Gamma (3 / 4 + a / 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) * (z ^ 2 + 2 * t) ^ (-(a / 2) - 1 / 4) := by
  have hp : 0 < (a / 2 + 3 / 4).re := by
    have := re_half_add a (3 / 4); push_cast at this; rw [this]; linarith
  have hGp := Complex.Gamma_ne_zero_of_re_pos hp
  have ha1 : -1 / 2 < (a + 1).re := by rw [add_re, one_re]; linarith
  set D : Set ℂ := {z : ℂ | 0 < z.re} with hD
  have hDo : IsOpen D := isOpen_lt continuous_const continuous_re
  set Φ : ℂ → ℂ := fun z => pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4) (z ^ 2) - Gamma (a / 2 + 3 / 4) * (cexp (1 / 4 * z ^ 2) * pcfU a z) with hΦ
  have hd : ∀ z ∈ D, HasDerivAt Φ 0 z := fun z hz => by
    have h1 : HasDerivAt (fun z => pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4) (z ^ 2)) (-(a / 2 + 1 / 4) * pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4 + 1) (z ^ 2) * (2 * z)) z := by
      have hs : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := (hasDerivAt_pow 2 z).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_pcfShift hp (a / 2 + 1 / 4) (sq_mem_slitPlane (show 0 < z.re from hz))).comp (h := fun z : ℂ => z ^ 2) z hs)
    have h2 : HasDerivAt (fun z : ℂ => cexp (1 / 4 * z ^ 2)) (z / 2 * cexp (1 / 4 * z ^ 2)) z := (hasDerivAt_quarter_sq z).cexp.congr_deriv (by ring)
    refine (h1.sub ((h2.mul (isPCFOn_pcfU a z (mem_univ z)).1).const_mul (Gamma (a / 2 + 3 / 4)))).congr_deriv ?_
    have hr := pcfU_raise a z
    have h52 := dlmf_12_5_2 ha1 (show 0 < z.re from hz)
    have eG : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a + 1) / 2 - 3 / 4) * cexp (-t) * (z ^ 2 + 2 * t) ^ (-((a + 1) / 2) - 3 / 4)) = pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4 + 1) (z ^ 2) := by
      rw [pcfShift, show (a + 1) / 2 - 3 / 4 = a / 2 + 3 / 4 - 1 by ring, show -((a + 1) / 2) - 3 / 4 = -(a / 2 + 1 / 4 + 1) by ring]
    rw [eG, show (1 : ℂ) / 4 + (a + 1) / 2 = a / 2 + 3 / 4 by ring] at h52
    rw [h52] at hr
    have hE := exp_quarter_mul z
    generalize pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4 + 1) (z ^ 2) = Y at *
    generalize Gamma (a / 2 + 3 / 4) = g at *
    generalize cexp (1 / 4 * z ^ 2) = E at *
    generalize cexp (-(1 / 4 * z ^ 2)) = E' at *
    have hr' : g * (pcfUD a z + z / 2 * pcfU a z) = -(a + 1 / 2) * (z * E' * Y) := by rw [hr]; field_simp
    linear_combination -E * hr' + (a + 1 / 2) * z * Y * hE
  have hconst : ∀ x : ℝ, 0 < x → Φ z = Φ x := fun x hx =>
    hDo.is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 0).isPreconnected (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
      hz (by simpa [hD] using hx)
  have hlim : Tendsto (fun x : ℝ => Φ x) (𝓝[>] 0) (𝓝 0) := by
    have t1 := tendsto_pcfShift_zero (p := a / 2 + 3 / 4) (r := a / 2 + 1 / 4) hp (by rw [show a / 2 + 3 / 4 - (a / 2 + 1 / 4) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; norm_num)
    rw [show a / 2 + 3 / 4 - (a / 2 + 1 / 4) = 1 / 2 by ring, Complex.Gamma_one_half_eq] at t1
    have hc : Continuous fun x : ℝ => Gamma (a / 2 + 3 / 4) * (cexp (1 / 4 * (x : ℂ) ^ 2) * pcfU a x) := by
      have : Continuous (pcfU a) := continuous_iff_continuousAt.2 fun z => (isPCFOn_pcfU a z (mem_univ z)).1.continuousAt
      fun_prop
    have t2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h := t1.sub t2
    have hval : (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (π : ℂ) ^ (1 / 2 : ℂ) - Gamma (a / 2 + 3 / 4) * (cexp (1 / 4 * ((0 : ℝ) : ℂ) ^ 2) * pcfU a ((0 : ℝ) : ℂ)) = 0 := by
      have h20 : (2 : ℂ) ^ (a / 2 + 1 / 4) ≠ 0 := fun h => two_ne_zero ((cpow_eq_zero_iff _ _).1 h).1
      rw [ofReal_zero, dlmf_12_2_6, show (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) by rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl, cpow_neg, add_comm (3 / 4 : ℂ)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Complex.exp_zero, one_mul]
      generalize Gamma (a / 2 + 3 / 4) = g at hGp ⊢
      field_simp; ring
    rwa [hval] at h
  have h0 : Φ z = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using hconst x hx)) hlim
  have hE := exp_quarter_mul z
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) * (z ^ 2 + 2 * t) ^ (-(a / 2) - 1 / 4)) = pcfShift (a / 2 + 3 / 4) (a / 2 + 1 / 4) (z ^ 2) by
    rw [pcfShift, show a / 2 + 3 / 4 - 1 = a / 2 - 1 / 4 by ring, show -(a / 2 + 1 / 4) = -(a / 2) - 1 / 4 by ring], add_comm (3 / 4 : ℂ), div_mul_eq_mul_div, eq_div_iff hGp]
  simp only [hΦ] at h0
  linear_combination -cexp (-(1 / 4 * z ^ 2)) * h0 - pcfU a z * Gamma (a / 2 + 3 / 4) * hE

/-! ### 12.5.4 -/

/-- **DLMF 12.5.4**: `U(a, z) = √(2/π)e^{¼z²}∫₀^∞t^{−a−½}e^{−½t²}cos(zt + (½a + ¼)π)dt`, `ℜa < ½`. -/
theorem dlmf_12_5_4 {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) : pcfU a z =
    √(2 / π) * cexp (1 / 4 * z ^ 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * Complex.cos (z * t + (a / 2 + 1 / 4) * π) := by
  have ha' : -1 / 2 < (-a).re := by rw [neg_re]; linarith
  have hs : 0 < (-a + 1 / 2).re := by rw [add_re]; norm_num at ha' ⊢; linarith
  have hG : Gamma (1 / 2 + -a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [add_comm])
  have hne : ∀ n : ℕ, 1 / 2 - a ≠ -n := fun n h => by
    have h1 := congrArg re h
    rw [sub_re, neg_re, natCast_re] at h1; norm_num at h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h18 := dlmf_12_2_18 hne z (σ := 1) (Or.inl rfl)
  have hJ (w : ℂ) : pcfU (-a) w = cexp (-(1 / 4 * w ^ 2)) / Gamma (1 / 2 + -a) * pcfJ (-a + 1 / 2) w := by
    rw [dlmf_12_5_1 ha' w, pcfJ, show -a + 1 / 2 - 1 = -a - 1 / 2 by ring]
  have e1 : ∀ w : ℂ, w ^ 2 = -z ^ 2 → cexp (-(1 / 4 * w ^ 2)) = cexp (1 / 4 * z ^ 2) := fun w hw => by rw [hw]; congr 1; ring
  rw [hJ, hJ, e1 _ (by rw [one_mul, mul_pow, I_sq]; ring), e1 _ (by rw [show (-1 * I * z) ^ 2 = I ^ 2 * z ^ 2 by ring, I_sq]; ring), one_mul, one_mul, neg_one_mul, sub_eq_add_neg (1 / 2 : ℂ) a] at h18
  have hi1 := integrableOn_pcfJ hs (I * z)
  have hi2 := integrableOn_pcfJ hs (-1 * I * z)
  have hint : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * Complex.cos (z * t + (a / 2 + 1 / 4) * π) =
      1 / 2 * cexp (π * (a / 2 + 1 / 4) * I) * pcfJ (-a + 1 / 2) (-1 * I * z) + 1 / 2 * cexp (-(π * (a / 2 + 1 / 4) * I)) * pcfJ (-a + 1 / 2) (I * z) := by
    rw [pcfJ, pcfJ, ← integral_const_mul, ← integral_const_mul, ← integral_add (hi2.const_mul _) (hi1.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show -a + 1 / 2 - 1 = -a - 1 / 2 by ring, Complex.cos, show (z * t + (a / 2 + 1 / 4) * π) * I = π * (a / 2 + 1 / 4) * I + z * t * I by ring,
      show -(z * t + (a / 2 + 1 / 4) * π) * I = -(π * (a / 2 + 1 / 4) * I) + -(z * t * I) by ring, Complex.exp_add, Complex.exp_add,
      show -(1 / 2 * (t : ℂ) ^ 2 + -1 * I * z * t) = -(1 / 2 * (t : ℂ) ^ 2) + z * t * I by ring, Complex.exp_add,
      show -(1 / 2 * (t : ℂ) ^ 2 + I * z * t) = -(1 / 2 * (t : ℂ) ^ 2) + -(z * t * I) by ring, Complex.exp_add]
    ring
  have h2 : ((√(2 * π) : ℝ) : ℂ) * √(2 / π) = 2 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp, Real.sqrt_sq two_pos.le]; norm_num
  have h3 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hint]
  refine mul_left_cancel₀ h3 ?_
  rw [h18]
  generalize Gamma (1 / 2 + -a) = g at hG ⊢
  generalize pcfJ (-a + 1 / 2) (I * z) = A
  generalize pcfJ (-a + 1 / 2) (-1 * I * z) = B
  generalize cexp (π * (a / 2 + 1 / 4) * I) = E₁
  generalize cexp (-(π * (a / 2 + 1 / 4) * I)) = E₂
  generalize cexp (1 / 4 * z ^ 2) = E
  field_simp
  linear_combination (-(E * (E₂ * A + E₁ * B))) * h2

end Azurite.DLMF
