/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section43KL

@[expose] public section

/-!
# DLMF §10.43(v): condition (b) needs absolute convergence at `0`

DLMF's condition (b) asks that `∫₀^{1/2} (g(x)/x) ln(1/x)dx` "converges", without absolute values (they are
present in the second integral of 10.43.32). Conditional convergence is not enough: for
`g(x) = K_i(x)/(L ln L)`, `L = ln(1/x)` near `0` (`klBad`), a continuous function of bounded variation on compact
intervals, both integrals of 10.43.32 converge, but the integral 10.43.30 for `f(1)` diverges
(`dlmf_10_43_32_conditional_false`).

With `a = K_i(x)` (real) and `c = ℜ(xK_{1+i}(x))`: `xa′ = −c`, `xc′ = a − x²a`, and `a² + c²` tends to
`|Γ(1+i)|² > 0`. So `a/(x ln L)` is a derivative up to integrable terms, while
`2a²/(xL ln L) ≥ (m/(xL ln L)) + ((ac)′/(L ln L))` has a divergent integral.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The system for `K_i` -/

/-- `K_i(x)`, which is real. -/
noncomputable def kiA (x : ℝ) : ℝ := (besselK I x).re

/-- `ℜ(xK_{1+i}(x))`. -/
noncomputable def kiC (x : ℝ) : ℝ := ((x : ℂ) * besselK (I + 1) x).re

theorem ki_real {x : ℝ} (hx : 0 < x) : besselK I x = kiA x ∧ ((x : ℂ) * besselK (I + 1) x).im = kiA x := by
  have hz : 0 < (x : ℂ).re := by simpa using hx
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have harg : (x : ℂ).arg ≠ π := by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne
  have h1 := (dlmf_10_34_7_complex I harg hxc).2
  rw [conj_ofReal, conj_I, besselK_neg _ hz] at h1
  have h2 : besselK I x = kiA x := (conj_eq_iff_re.1 h1.symm).symm
  refine ⟨h2, ?_⟩
  have h3 := (dlmf_10_34_7_complex (I + 1) harg hxc).2
  rw [conj_ofReal, map_add, conj_I, map_one, show -I + 1 = -(I - 1) by ring, besselK_neg _ hz] at h3
  have h4 := besselK_rec I hxc
  have h5 : (x : ℂ) * besselK (I - 1) x - x * besselK (I + 1) x = -(2 * I * kiA x) := by
    rw [← h2, ← mul_sub, h4]; field_simp
  have h6 : (x : ℂ) * besselK (I - 1) x = conj ((x : ℂ) * besselK (I + 1) x) := by
    rw [map_mul, conj_ofReal, h3, conj_conj]
  rw [h6] at h5
  have h7 := congrArg im h5
  simp only [sub_im, conj_im, neg_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat] at h7 ⊢
  linarith

theorem hasDerivAt_kiC {x : ℝ} (hx : 0 < x) : HasDerivAt kiC ((kiA x - x ^ 2 * kiA x) / x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mul_besselK_succ I hx).1
  refine h.congr_deriv ?_
  obtain ⟨h1, h2⟩ := ki_real hx
  have h3 : (I * besselK (I + 1) x).re = -(kiA x / x) := by
    rw [im_ofReal_mul] at h2
    rw [I_mul_re, ← h2]; field_simp
  rw [reCLM_apply, sub_re, neg_re, h3, h1, ← ofReal_mul, ofReal_re]
  field_simp; ring

theorem hasDerivAt_kiA {x : ℝ} (hx : 0 < x) : HasDerivAt kiA (-(kiC x) / x) x := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h1 := (hasDerivAt_besselK I (z := (x : ℂ)) (by simpa using hx)).comp_ofReal
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  refine h.congr_deriv ?_
  have h2 := besselK_rec I hxc
  have h3 : -(1 / 2 * (besselK (I - 1) x + besselK (I + 1) x)) = I * ((kiA x / x : ℝ) : ℂ) - besselK (I + 1) x := by
    have h4 : besselK (I - 1) x = besselK (I + 1) x - 2 * I / x * besselK I x := by linear_combination h2
    rw [h4, (ki_real hx).1]; push_cast; ring
  rw [reCLM_apply, h3, sub_re, I_mul_re, ofReal_im, kiC, re_ofReal_mul]
  field_simp; ring

theorem ki_sq {x : ℝ} (hx : 0 < x) :
    kiA x ^ 2 + kiC x ^ 2 = ‖(x : ℂ) * besselK (I * ((1 : ℝ) : ℂ) + 1) x‖ ^ 2 ∧
    klE 1 x = kiA x ^ 2 + kiC x ^ 2 - x ^ 2 * kiA x ^ 2 := by
  obtain ⟨h1, h2⟩ := ki_real hx
  have e : kiA x ^ 2 + kiC x ^ 2 = ‖(x : ℂ) * besselK (I * ((1 : ℝ) : ℂ) + 1) x‖ ^ 2 := by
    rw [ofReal_one, mul_one, ← normSq_eq_norm_sq, normSq_apply, h2, kiC]; ring
  refine ⟨e, ?_⟩
  rw [klE, ← e, ofReal_one, mul_one, h1, ← ofReal_mul, norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Near `0`, `a² + c²` lies between two positive constants. -/
theorem exists_ki_bounds : ∃ m B x₁ : ℝ, 0 < m ∧ 0 < B ∧ 0 < x₁ ∧ x₁ ≤ Real.exp (-Real.exp 1) ∧
    ∀ x : ℝ, 0 < x → x ≤ x₁ → m ≤ kiA x ^ 2 + kiC x ^ 2 ∧ kiA x ^ 2 + kiC x ^ 2 ≤ B := by
  set G := ‖Gamma (I * ((1 : ℝ) : ℂ) + 1)‖ ^ 2 with hG
  have hG0 : 0 < G := pow_pos (norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))) 2
  have h1 := (tendsto_klE 1).eventually (lt_mem_nhds (half_lt_self hG0))
  obtain ⟨u, hu, hu2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨G / 2, 2 * G, min (u / 2) (min (1 / 2) (Real.exp (-Real.exp 1))), by positivity, by positivity,
    by positivity, (min_le_right _ _).trans (min_le_right _ _), fun x hx hx1 => ?_⟩
  have a1 : x ≤ u / 2 := hx1.trans (min_le_left _ _)
  have a2 : x ≤ 1 / 2 := hx1.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨-, e⟩ := ki_sq hx
  have h2 : G / 2 < klE 1 x := hu2 ⟨hx, by linarith⟩
  have h3 := klE_le 1 hx
  rw [e] at h2 h3
  have h4 : x ^ 2 * kiA x ^ 2 ≤ 1 / 4 * kiA x ^ 2 := by gcongr; nlinarith
  constructor
  · nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (kiA x))]
  · rw [← hG] at h3; nlinarith [sq_nonneg (kiC x), sq_nonneg (kiA x)]

/-! ### The weight -/

/-- `ln(1/x)`. -/
noncomputable def kiL (x : ℝ) : ℝ := -Real.log x

theorem kiL_ge {x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (-Real.exp 1)) :
    Real.exp 1 ≤ kiL x ∧ 1 ≤ Real.log (kiL x) := by
  have h1 : Real.log x ≤ -Real.exp 1 := by
    have := Real.log_le_log hx h; rwa [Real.log_exp] at this
  have h2 : Real.exp 1 ≤ kiL x := by rw [kiL]; linarith
  refine ⟨h2, ?_⟩
  have := Real.log_le_log (Real.exp_pos 1) h2
  rwa [Real.log_exp] at this

theorem hasDerivAt_kiL {x : ℝ} (hx : 0 < x) : HasDerivAt kiL (-(1 / x)) x := by
  have := (Real.hasDerivAt_log hx.ne').neg
  rw [← one_div] at this; exact this

theorem hasDerivAt_log_kiL {x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (-Real.exp 1)) :
    HasDerivAt (fun x => Real.log (kiL x)) (-(1 / (x * kiL x))) x := by
  have h1 := (kiL_ge hx h).1
  have h2 : kiL x ≠ 0 := by have := Real.exp_pos 1; linarith [this] |> fun h : 0 < kiL x => h.ne'
  refine ((hasDerivAt_kiL hx).log h2).congr_deriv ?_
  field_simp

/-- `1/(L ln L)`. -/
noncomputable def kiW (x : ℝ) : ℝ := (kiL x * Real.log (kiL x))⁻¹

theorem kiW_mem {x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (-Real.exp 1)) : 0 < kiW x ∧ kiW x ≤ 1 := by
  obtain ⟨h1, h2⟩ := kiL_ge hx h
  have h3 : 1 ≤ kiL x := (Real.one_le_exp zero_le_one).trans h1
  have h4 : 1 ≤ kiL x * Real.log (kiL x) := by nlinarith
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h4⟩

theorem hasDerivAt_kiW {x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (-Real.exp 1)) :
    HasDerivAt kiW ((Real.log (kiL x) + 1) / (x * (kiL x * Real.log (kiL x)) ^ 2)) x := by
  obtain ⟨h1, h2⟩ := kiL_ge hx h
  have h3 : 0 < kiL x := (Real.exp_pos 1).trans_le h1
  have h4 : 0 < Real.log (kiL x) := by linarith
  refine (((hasDerivAt_kiL hx).mul (hasDerivAt_log_kiL hx h)).inv (mul_pos h3 h4).ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- `K_i(x)/(L ln L)`, `L = ln(1/x)`, with the weight frozen for `x ≥ e^{−e}`. -/
noncomputable def klBad (x : ℝ) : ℂ := besselK I x * (kiW (min x (Real.exp (-Real.exp 1))) : ℝ)

theorem klBad_eq {x : ℝ} (hx : 0 < x) :
    klBad x = (kiA x : ℂ) * (kiW (min x (Real.exp (-Real.exp 1))) : ℝ) := by rw [klBad, (ki_real hx).1]

theorem klBad_eq_of_le {x : ℝ} (hx : 0 < x) (h : x ≤ Real.exp (-Real.exp 1)) :
    klBad x = ((kiA x * kiW x : ℝ) : ℂ) := by rw [klBad_eq hx, min_eq_left h]; push_cast; rfl

theorem x0_lt_half : Real.exp (-Real.exp 1) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := Real.add_one_le_exp (Real.exp 1)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith

theorem continuousOn_kiA : ContinuousOn kiA (Ioi 0) := fun _ hx => (hasDerivAt_kiA hx).continuousAt.continuousWithinAt

theorem continuousOn_kiC : ContinuousOn kiC (Ioi 0) := fun _ hx => (hasDerivAt_kiC hx).continuousAt.continuousWithinAt

/-- A `C¹` function on `[α, β]` is bounded and Lipschitz. -/
theorem exists_klBd_of_deriv {α β : ℝ} {F F' : ℝ → ℂ} (hd : ∀ x ∈ Icc α β, HasDerivAt F (F' x) x)
    (hc : ContinuousOn F' (Icc α β)) : ∃ m L : ℝ, 0 ≤ m ∧ 0 ≤ L ∧ KlBd α β m L F := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt : ContinuousOn F (Icc α β))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max m 0, max L 0, le_max_right _ _, le_max_right _ _, fun x hx => (hm x hx).trans (le_max_left _ _),
    fun x hx y hy => ?_⟩
  have h := (convex_Icc α β).norm_image_sub_le_of_norm_hasDerivWithin_le (C := max L 0)
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => (hL t ht).trans (le_max_left _ _)) hy hx
  rwa [Real.norm_eq_abs] at h

theorem exists_lipschitz_klBad {α β : ℝ} (hα : 0 < α) : ∃ C : NNReal, LipschitzOnWith C klBad (Icc α β) := by
  set x₀ := Real.exp (-Real.exp 1) with hx₀
  have hx₀0 : 0 < x₀ := Real.exp_pos _
  have hpos : ∀ x ∈ Icc α β, 0 < x := fun x hx => hα.trans_le hx.1
  have hpos' : ∀ x ∈ Icc (min α x₀) x₀, 0 < x := fun x hx => (lt_min hα hx₀0).trans_le hx.1
  obtain ⟨m₁, L₁, hm₁, hL₁, h₁⟩ := exists_klBd_of_deriv (α := α) (β := β) (F := fun x => (kiA x : ℂ))
    (F' := fun x => ((-(kiC x) / x : ℝ) : ℂ)) (fun x hx => (hasDerivAt_kiA (hpos x hx)).ofReal_comp)
    (continuous_ofReal.comp_continuousOn (((continuousOn_kiC.mono hpos).neg).div continuousOn_id
      fun x hx => (hpos x hx).ne'))
  obtain ⟨m₂, L₂, hm₂, hL₂, h₂⟩ := exists_klBd_of_deriv (α := min α x₀) (β := x₀) (F := fun x => (kiW x : ℂ))
    (F' := fun x => (((Real.log (kiL x) + 1) / (x * (kiL x * Real.log (kiL x)) ^ 2) : ℝ) : ℂ))
    (fun x hx => (hasDerivAt_kiW (hpos' x hx) hx.2).ofReal_comp) (by
      have c1 : ContinuousOn kiL (Icc (min α x₀) x₀) := fun x hx =>
        (hasDerivAt_kiL (hpos' x hx)).continuousAt.continuousWithinAt
      have c2 : ContinuousOn (fun x => Real.log (kiL x)) (Icc (min α x₀) x₀) := fun x hx =>
        (hasDerivAt_log_kiL (hpos' x hx) hx.2).continuousAt.continuousWithinAt
      refine continuous_ofReal.comp_continuousOn ((c2.add continuousOn_const).div
        (continuousOn_id.mul ((c1.mul c2).pow 2)) fun x hx => ?_)
      obtain ⟨k1, k2⟩ := kiL_ge (hpos' x hx) hx.2
      have k3 : 0 < kiL x := (Real.exp_pos 1).trans_le k1
      have k4 : 0 < Real.log (kiL x) := by linarith
      have k5 := hpos' x hx
      exact (by positivity : (0 : ℝ) < x * (kiL x * Real.log (kiL x)) ^ 2).ne')
  have hmin : ∀ x ∈ Icc α β, min x x₀ ∈ Icc (min α x₀) x₀ := fun x hx =>
    ⟨min_le_min_right _ hx.1, min_le_right _ _⟩
  have h₃ : KlBd α β m₂ L₂ (fun x => ((kiW (min x x₀) : ℝ) : ℂ)) :=
    ⟨fun x hx => h₂.1 _ (hmin x hx), fun x hx y hy => (h₂.2 _ (hmin x hx) _ (hmin y hy)).trans (by
      have h4 := abs_min_sub_min_le_max x x₀ y x₀
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h4
      exact mul_le_mul_of_nonneg_left h4 hL₂)⟩
  have h := h₁.mul h₃ hm₁ hL₁
  refine ⟨Real.toNNReal (m₁ * L₂ + L₁ * m₂), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, klBad_eq (hpos x hx), klBad_eq (hpos y hy), Real.dist_eq,
    Real.coe_toNNReal _ (by positivity)]
  exact h.2 x hx y hy

theorem boundedVariationOn_klBad (α β : ℝ) (hα : 0 < α) : BoundedVariationOn klBad (Icc α β) := by
  rcases lt_or_ge β α with h | h
  · rw [Icc_eq_empty (not_le.2 h), BoundedVariationOn, eVariationOn.subsingleton _ subsingleton_empty]
    exact ENNReal.zero_ne_top
  obtain ⟨C, hC⟩ := exists_lipschitz_klBad (β := β) hα
  have h3 := hC.locallyBoundedVariationOn α β (left_mem_Icc.2 h) (right_mem_Icc.2 h)
  rwa [inter_self] at h3

theorem continuousOn_klBad : ContinuousOn klBad (Ioi 0) := fun x hx => by
  have hx0 : (0 : ℝ) < x := hx
  obtain ⟨C, hC⟩ := exists_lipschitz_klBad (α := x / 2) (β := 2 * x) (by positivity)
  exact (hC.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

theorem integrableOn_klBad_tail : IntegrableOn (fun x : ℝ => klBad x / (√x : ℝ)) (Ioi (1 / 2)) := by
  have h := (integral_besselK_mellin (s := 1 / 2) (ν := I) (by simp) one_pos).1
  have h2 : IntegrableOn (fun x : ℝ => ((kiW (Real.exp (-Real.exp 1)) : ℝ) : ℂ) *
      (besselK I ((1 : ℝ) * x) * (x : ℂ) ^ (1 / 2 - 1 : ℂ))) (Ioi (1 / 2)) :=
    (h.mono_set (Ioi_subset_Ioi (by norm_num))).const_mul _
  refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx1 : (1 / 2 : ℝ) < x := hx
  have hx0 : 0 < x := by linarith
  have e : (x : ℂ) ^ (1 / 2 - 1 : ℂ) = ((√x : ℝ) : ℂ)⁻¹ := by
    rw [show (1 / 2 - 1 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx0.le,
      Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, ofReal_inv]
  simp only
  rw [klBad, min_eq_right (by linarith [x0_lt_half]), e, ofReal_one, one_mul]
  ring

theorem tendsto_kiL : Tendsto kiL (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem tendsto_log_kiL : Tendsto (fun x => Real.log (kiL x)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_kiL

/-- The first integral of 10.43.32 converges (conditionally) for `klBad`. -/
theorem exists_tendsto_klBad : ∃ l : ℂ, Tendsto (fun ε : ℝ =>
    ∫ x in ε..(1 / 2), klBad x / x * (Real.log (1 / x) : ℝ)) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨m, B, x₁, hm, hB, hx₁, hx₁e, hb⟩ := exists_ki_bounds
  have hx₁h : x₁ < 1 / 2 := hx₁e.trans_lt x0_lt_half
  set N : ℝ → ℝ := fun x => (Real.log (kiL x))⁻¹ with hN
  set N' : ℝ → ℝ := fun x => 1 / (x * kiL x * Real.log (kiL x) ^ 2) with hN'
  have hLp : ∀ x ∈ Ioc 0 x₁, 0 < kiL x ∧ 1 ≤ Real.log (kiL x) := fun x hx => by
    obtain ⟨k1, k2⟩ := kiL_ge hx.1 (hx.2.trans hx₁e)
    exact ⟨(Real.exp_pos 1).trans_le k1, k2⟩
  have hNd : ∀ x ∈ Ioc 0 x₁, HasDerivAt N (N' x) x := fun x hx => by
    obtain ⟨k1, k2⟩ := hLp x hx
    have k3 : Real.log (kiL x) ≠ 0 := by linarith |> fun h : 0 < Real.log (kiL x) => h.ne'
    have hx0 := hx.1.ne'
    refine ((hasDerivAt_log_kiL hx.1 (hx.2.trans hx₁e)).inv k3).congr_deriv ?_
    simp only [hN']; field_simp
  have hNt : Tendsto N (𝓝[>] 0) (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_log_kiL
  have hN0 : N 0 = 0 := by simp [hN, kiL]
  have hNpos : ∀ x ∈ Ioc 0 x₁, 0 ≤ N' x := fun x hx => by
    obtain ⟨k1, k2⟩ := hLp x hx
    have := hx.1
    simp only [hN']; positivity
  have hNi : IntegrableOn N' (Ioc 0 x₁) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg (g := N) (fun x hx => ?_)
      (fun x hx => hNd x ⟨hx.1, hx.2.le⟩) (fun x hx => hNpos x ⟨hx.1, hx.2.le⟩)
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, ContinuousWithinAt, hN0]
      have h2 : Tendsto N (𝓝[≥] 0) (𝓝 0) := by
        rw [← insert_Ioi, nhdsWithin_insert, tendsto_sup]
        exact ⟨by rw [tendsto_pure_left]; intro s hs; rw [hN0]; exact mem_of_mem_nhds hs, hNt⟩
      exact h2.mono_left (nhdsWithin_mono _ fun t ht => ht.1)
    · exact (hNd x ⟨h, hx.2⟩).continuousAt.continuousWithinAt
  -- the integrable part
  set E : ℝ → ℝ := fun x => x * kiA x * N x - kiC x * N' x with hE
  have hsub : ∀ x ∈ Ioc 0 x₁, x ∈ Ioi (0 : ℝ) := fun x hx => hx.1
  have cN : ContinuousOn N (Ioc 0 x₁) := fun x hx => (hNd x hx).continuousAt.continuousWithinAt
  have cL : ContinuousOn kiL (Ioc 0 x₁) := fun x hx => (hasDerivAt_kiL hx.1).continuousAt.continuousWithinAt
  have cLL : ContinuousOn (fun x => Real.log (kiL x)) (Ioc 0 x₁) := fun x hx =>
    (hasDerivAt_log_kiL hx.1 (hx.2.trans hx₁e)).continuousAt.continuousWithinAt
  have cN' : ContinuousOn N' (Ioc 0 x₁) := by
    refine continuousOn_const.div ((continuousOn_id.mul cL).mul (cLL.pow 2)) fun x hx => ?_
    obtain ⟨k1, k2⟩ := hLp x hx
    have := hx.1
    exact (by positivity : (0 : ℝ) < x * kiL x * Real.log (kiL x) ^ 2).ne'
  have cE : ContinuousOn E (Ioc 0 x₁) :=
    ((continuousOn_id.mul (continuousOn_kiA.mono hsub)).mul cN).sub ((continuousOn_kiC.mono hsub).mul cN')
  have hab : ∀ x ∈ Ioc 0 x₁, |kiA x| ≤ 1 + B ∧ |kiC x| ≤ 1 + B := fun x hx => by
    have h := (hb x hx.1 hx.2).2
    constructor
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (kiA x - 1), sq_nonneg (kiA x + 1), sq_nonneg (kiC x)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (kiC x - 1), sq_nonneg (kiC x + 1), sq_nonneg (kiA x)]
  have iE : IntegrableOn E (Ioc 0 x₁) := by
    have hdom : IntegrableOn (fun x => (1 + B) + (1 + B) * N' x) (Ioc 0 x₁) :=
      (integrableOn_const (by simp)).add (hNi.const_mul _)
    refine Integrable.mono' hdom (cE.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨h1, h2⟩ := hab x hx
    obtain ⟨k1, k2⟩ := hLp x hx
    have h3 : |N x| ≤ 1 := by
      simp only [hN]; rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]; exact inv_le_one_of_one_le₀ k2
    have h4 := hNpos x hx
    have h5 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; linarith [hx.2]
    simp only [hE]
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h4]
    have : |x| * |kiA x| * |N x| ≤ 1 * (1 + B) * 1 := by gcongr
    have : |kiC x| * N' x ≤ (1 + B) * N' x := by gcongr
    linarith
  -- the antiderivative
  set J : ℝ → ℝ := fun x => kiC x * N x with hJ
  have hJd : ∀ x ∈ Ioc 0 x₁, HasDerivAt J (kiA x * kiW x / x * kiL x - E x) x := fun x hx => by
    obtain ⟨k1, k2⟩ := hLp x hx
    have k3 : Real.log (kiL x) ≠ 0 := by linarith |> fun h : 0 < Real.log (kiL x) => h.ne'
    have hx0 := hx.1.ne'
    have k4 := k1.ne'
    refine ((hasDerivAt_kiC hx.1).mul (hNd x hx)).congr_deriv ?_
    simp only [hE, hN, hN', kiW]
    field_simp; ring
  have hJt : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x => (1 + B) * N x) (𝓝[>] 0) (𝓝 0) := by simpa using hNt.const_mul (1 + B)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Ioc_mem_nhdsGT hx₁] with x hx
    obtain ⟨k1, k2⟩ := hLp x hx
    have : 0 ≤ N x := inv_nonneg.2 (by linarith)
    simp only [hJ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
    gcongr
    exact (hab x hx).2
  have iE' : IntervalIntegrable E volume 0 x₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx₁.le).2 iE
  have hprim : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..ε, E x) (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := x₁) (f := E) (μ := volume) (by
      rw [uIcc_of_le hx₁.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact iE)
    have h1 := hc 0 left_mem_uIcc
    rw [ContinuousWithinAt, intervalIntegral.integral_same, uIcc_of_le hx₁.le] at h1
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hx₁]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hGc : ContinuousOn (fun x : ℝ => klBad x / x * ((Real.log (1 / x) : ℝ) : ℂ)) (Ioi 0) := by
    refine (continuousOn_klBad.div continuous_ofReal.continuousOn fun x hx => ofReal_ne_zero.2 (ne_of_gt hx)).mul
      (continuous_ofReal.comp_continuousOn fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    exact (((continuousAt_const.div continuousAt_id hx0.ne').log (one_div_ne_zero hx0.ne')) :
      ContinuousAt (fun x : ℝ => Real.log (1 / x)) x).continuousWithinAt
  refine ⟨((J x₁ - 0 + ((∫ x in (0 : ℝ)..x₁, E x) - 0) : ℝ) : ℂ) +
    ∫ x in x₁..(1 / 2), klBad x / x * (Real.log (1 / x) : ℝ), ?_⟩
  have hlim : Tendsto (fun ε : ℝ => (((J x₁ - J ε) + ((∫ x in (0 : ℝ)..x₁, E x) - ∫ x in (0 : ℝ)..ε, E x) : ℝ) : ℂ) +
      ∫ x in x₁..(1 / 2), klBad x / x * (Real.log (1 / x) : ℝ)) (𝓝[>] 0) (𝓝 _) :=
    ((continuous_ofReal.tendsto _).comp ((tendsto_const_nhds.sub hJt).add
      (tendsto_const_nhds.sub hprim))).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hx₁] with ε hε
  have hsu : uIcc ε x₁ ⊆ Ioc 0 x₁ := by
    rw [uIcc_of_le hε.2]; exact fun t ht => ⟨hε.1.trans_le ht.1, ht.2⟩
  have iεE : IntervalIntegrable E volume ε x₁ := (cE.mono hsu).intervalIntegrable
  have cM : ContinuousOn (fun x => kiA x * kiW x / x * kiL x - E x) (uIcc ε x₁) := by
    refine ContinuousOn.sub (((((continuousOn_kiA.mono fun t ht => (hsu ht).1)).mul fun x hx => ?_).div
      continuousOn_id fun x hx => (hsu hx).1.ne').mul (cL.mono hsu)) (cE.mono hsu)
    exact (hasDerivAt_kiW (hsu hx).1 ((hsu hx).2.trans hx₁e)).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hJd x (hsu hx)) cM.intervalIntegrable
  have h2 : ∫ x in ε..x₁, kiA x * kiW x / x * kiL x = J x₁ - J ε + ∫ x in ε..x₁, E x := by
    rw [← h1, ← intervalIntegral.integral_add cM.intervalIntegrable iεE]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h3 : (∫ x in (0 : ℝ)..x₁, E x) - ∫ x in (0 : ℝ)..ε, E x = ∫ x in ε..x₁, E x := by
    have i0 : IntervalIntegrable E volume 0 ε := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le).2
      (iE.mono_set (Ioc_subset_Ioc_right hε.2))
    rw [← intervalIntegral.integral_add_adjacent_intervals i0 iεE]; ring
  have h4 : ∫ x in ε..x₁, klBad x / x * ((Real.log (1 / x) : ℝ) : ℂ) =
      ((∫ x in ε..x₁, kiA x * kiW x / x * kiL x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [klBad_eq_of_le (hsu hx).1 ((hsu hx).2.trans hx₁e), one_div, Real.log_inv, kiL]
    push_cast; ring
  rw [h3, ← h2, ← h4]
  refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
  · exact (hGc.mono fun t ht => (hsu ht).1).intervalIntegrable
  · refine (hGc.mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le hx₁h.le] at ht; exact hx₁.trans_le ht.1

/-- The integral 10.43.30 for `f(1)` diverges for `klBad`. -/
theorem tendsto_klBad_atTop : Tendsto (fun ε : ℝ =>
    ‖∫ x in ε..(1 / 2), klBad x / x * besselK (I * (1 : ℝ)) x‖) (𝓝[>] 0) atTop := by
  obtain ⟨m, B, x₁, hm, hB, hx₁, hx₁e, hb⟩ := exists_ki_bounds
  have hx₁h : x₁ < 1 / 2 := hx₁e.trans_lt x0_lt_half
  set x₀ := Real.exp (-Real.exp 1) with hx₀
  set R : ℝ → ℝ := fun x => kiA x ^ 2 * kiW (min x x₀) / x with hR
  set D : ℝ → ℝ := fun x => (Real.log (kiL x) + 1) / (x * (kiL x * Real.log (kiL x)) ^ 2) with hD
  set H : ℝ → ℝ := fun x => -m * Real.log (Real.log (kiL x)) + (kiA x * kiC x - B) * kiW x with hH
  set H' : ℝ → ℝ := fun x => m * kiW x / x +
    ((-(kiC x) / x * kiC x + kiA x * ((kiA x - x ^ 2 * kiA x) / x)) * kiW x + (kiA x * kiC x - B) * D x) with hH'
  have hLp : ∀ x ∈ Ioc 0 x₁, 0 < kiL x ∧ 1 ≤ Real.log (kiL x) := fun x hx => by
    obtain ⟨k1, k2⟩ := kiL_ge hx.1 (hx.2.trans hx₁e)
    exact ⟨(Real.exp_pos 1).trans_le k1, k2⟩
  have hHd : ∀ x ∈ Ioc 0 x₁, HasDerivAt H (H' x) x := fun x hx => by
    obtain ⟨k1, k2⟩ := hLp x hx
    have k3 : 0 < Real.log (kiL x) := by linarith
    have hx0 := hx.1.ne'
    have d1 := ((hasDerivAt_log_kiL hx.1 (hx.2.trans hx₁e)).log k3.ne').const_mul (-m)
    have d2 := (((hasDerivAt_kiA hx.1).mul (hasDerivAt_kiC hx.1)).sub_const B).mul
      (hasDerivAt_kiW hx.1 (hx.2.trans hx₁e))
    refine (d1.add d2).congr_deriv ?_
    have k4 := k1.ne'
    have k5 := k3.ne'
    have e : -m * (-(1 / (x * kiL x)) / Real.log (kiL x)) = m * kiW x / x := by
      rw [kiW]; field_simp
    rw [e]; rfl
  have hle : ∀ x ∈ Ioc 0 x₁, H' x ≤ 2 * R x := fun x hx => by
    obtain ⟨k1, k2⟩ := hLp x hx
    have hx0 := hx.1
    have hW := (kiW_mem hx.1 (hx.2.trans hx₁e)).1
    obtain ⟨b1, b2⟩ := hb x hx.1 hx.2
    have hD0 : 0 ≤ D x := by simp only [hD]; positivity
    have h1 : kiA x * kiC x - B ≤ 0 := by nlinarith [sq_nonneg (kiA x - kiC x), sq_nonneg (kiA x), sq_nonneg (kiC x)]
    have h2 : (kiA x * kiC x - B) * D x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hD0
    have e : 2 * R x - (m * kiW x / x + (-(kiC x) / x * kiC x + kiA x * ((kiA x - x ^ 2 * kiA x) / x)) * kiW x) =
        (kiA x ^ 2 + kiC x ^ 2 - m + x ^ 2 * kiA x ^ 2) * kiW x / x := by
      simp only [hR]; rw [min_eq_left (hx.2.trans hx₁e)]; field_simp; ring
    have h3 : 0 ≤ (kiA x ^ 2 + kiC x ^ 2 - m + x ^ 2 * kiA x ^ 2) * kiW x / x := by
      have : 0 ≤ kiA x ^ 2 + kiC x ^ 2 - m + x ^ 2 * kiA x ^ 2 := by nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (kiA x))]
      positivity
    simp only [hH']; linarith
  have hR0 : ∀ x : ℝ, 0 < x → 0 ≤ R x := fun x hx => by
    have := (kiW_mem (lt_min hx (Real.exp_pos (-Real.exp 1))) (min_le_right _ _)).1
    simp only [hR]; positivity
  have hval : ∀ x : ℝ, 0 < x → klBad x / x * besselK (I * (1 : ℝ)) x = (R x : ℂ) := fun x hx => by
    rw [ofReal_one, mul_one, klBad_eq hx, (ki_real hx).1]; simp only [hR]; push_cast; ring
  have hRc : ContinuousOn R (Ioi 0) := by
    have h1 : ContinuousOn (fun x : ℝ => klBad x / x * besselK (I * (1 : ℝ)) x) (Ioi 0) := by
      refine (continuousOn_klBad.div continuous_ofReal.continuousOn fun x hx => ofReal_ne_zero.2 (ne_of_gt hx)).mul ?_
      simpa using continuousOn_besselK_scaled (I * (1 : ℝ)) (z := 1) (by simp)
    refine (Complex.continuous_re.comp_continuousOn h1).congr fun x hx => ?_
    simp only [Function.comp_apply]
    rw [hval x hx, ofReal_re]
  -- `H → −∞`
  have hHt : Tendsto (fun ε => (H x₁ - H ε) / 2) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε => (H x₁ + m * Real.log (Real.log (kiL ε))) / 2) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_const_left _ _ ((Real.tendsto_log_atTop.comp tendsto_log_kiL).const_mul_atTop
        hm)).atTop_div_const two_pos
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [Ioc_mem_nhdsGT hx₁] with x hx
    have hW := (kiW_mem hx.1 (hx.2.trans hx₁e)).1
    obtain ⟨b1, b2⟩ := hb x hx.1 hx.2
    have h2 : kiA x * kiC x - B ≤ 0 := by nlinarith [sq_nonneg (kiA x - kiC x), sq_nonneg (kiA x), sq_nonneg (kiC x)]
    have h3 := mul_nonpos_of_nonpos_of_nonneg h2 hW.le
    simp only [hH]; linarith
  refine tendsto_atTop_mono' _ ?_ hHt
  filter_upwards [Ioc_mem_nhdsGT hx₁] with ε hε
  have hsu : uIcc ε x₁ ⊆ Ioc 0 x₁ := by
    rw [uIcc_of_le hε.2]; exact fun t ht => ⟨hε.1.trans_le ht.1, ht.2⟩
  have hε2 : ε ≤ 1 / 2 := by linarith [hε.2]
  have iR : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable R volume a b := fun a b ha hab => by
    refine (hRc.mono fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have cH' : ContinuousOn H' (uIcc ε x₁) := by
    have cA : ContinuousOn kiA (uIcc ε x₁) := continuousOn_kiA.mono fun t ht => (hsu ht).1
    have cC : ContinuousOn kiC (uIcc ε x₁) := continuousOn_kiC.mono fun t ht => (hsu ht).1
    have cW : ContinuousOn kiW (uIcc ε x₁) := fun x hx =>
      (hasDerivAt_kiW (hsu hx).1 ((hsu hx).2.trans hx₁e)).continuousAt.continuousWithinAt
    have cL : ContinuousOn kiL (uIcc ε x₁) := fun x hx =>
      (hasDerivAt_kiL (hsu hx).1).continuousAt.continuousWithinAt
    have cLL : ContinuousOn (fun x => Real.log (kiL x)) (uIcc ε x₁) := fun x hx =>
      (hasDerivAt_log_kiL (hsu hx).1 ((hsu hx).2.trans hx₁e)).continuousAt.continuousWithinAt
    have n0 : ∀ x ∈ uIcc ε x₁, x ≠ 0 := fun x hx => (hsu hx).1.ne'
    have cD : ContinuousOn D (uIcc ε x₁) := by
      refine (cLL.add continuousOn_const).div (continuousOn_id.mul ((cL.mul cLL).pow 2)) fun x hx => ?_
      obtain ⟨k1, k2⟩ := hLp x (hsu hx)
      have := (hsu hx).1
      exact (by positivity : (0 : ℝ) < x * (kiL x * Real.log (kiL x)) ^ 2).ne'
    exact ((continuousOn_const.mul cW).div continuousOn_id n0).add
      ((((cC.neg.div continuousOn_id n0).mul cC).add (cA.mul ((cA.sub ((continuousOn_id.pow 2).mul cA)).div
        continuousOn_id n0))).mul cW |>.add (((cA.mul cC).sub continuousOn_const).mul cD))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hHd x (hsu hx)) cH'.intervalIntegrable
  have h2 : H x₁ - H ε ≤ 2 * ∫ x in ε..x₁, R x := by
    rw [← h1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hε.2 cH'.intervalIntegrable ((iR ε x₁ hε.1 hε.2).const_mul 2)
      fun x hx => hle x ⟨hε.1.trans_le hx.1, hx.2⟩
  have h3 : ∫ x in ε..x₁, R x ≤ ∫ x in ε..(1 / 2), R x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iR ε x₁ hε.1 hε.2) (iR x₁ _ hx₁ hx₁h.le)]
    have := intervalIntegral.integral_nonneg (μ := volume) hx₁h.le (f := R) fun x hx => hR0 x (hx₁.trans_le hx.1)
    linarith
  have h4 : ∫ x in ε..(1 / 2), klBad x / x * besselK (I * (1 : ℝ)) x = ((∫ x in ε..(1 / 2), R x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hε2] at hx
    exact hval x (hε.1.trans_le hx.1)
  rw [h4, norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- **DLMF 10.43.31, condition (b), is not sufficient with conditional convergence** at `0` in 10.43.32: there is a
continuous `g` on `(0, ∞)`, of bounded variation on every compact interval, for which `∫₀^{1/2} (g(x)/x) ln(1/x)dx`
converges as an improper integral and `∫_{1/2}^∞ |g(x)|x^{−1/2}dx < ∞`, but the integral 10.43.30 defining `f(1)`
diverges at `0`. -/
theorem dlmf_10_43_32_conditional_false : ∃ g : ℝ → ℂ, ContinuousOn g (Ioi 0) ∧
    (∀ a b : ℝ, 0 < a → BoundedVariationOn g (Icc a b)) ∧
    (∃ l : ℂ, Tendsto (fun ε : ℝ => ∫ x in ε..(1 / 2), g x / x * (Real.log (1 / x) : ℝ)) (𝓝[>] 0) (𝓝 l)) ∧
    IntegrableOn (fun x : ℝ => g x / (√x : ℝ)) (Ioi (1 / 2)) ∧
    Tendsto (fun ε : ℝ => ‖∫ x in ε..(1 / 2), g x / x * besselK (I * (1 : ℝ)) x‖) (𝓝[>] 0) atTop :=
  ⟨klBad, continuousOn_klBad, boundedVariationOn_klBad, exists_tendsto_klBad, integrableOn_klBad_tail,
    tendsto_klBad_atTop⟩

end Azurite.DLMF
