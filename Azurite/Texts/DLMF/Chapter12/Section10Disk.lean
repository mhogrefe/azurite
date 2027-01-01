/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Extend

@[expose] public section

/-!
# DLMF §12.10(vii): the expansions of `𝒜`, `ℬ`, `𝒞`, `𝒟` in a disk around `t = 1`

`exists_annulus_bound`: in `ℑt ≥ 0`, `ρ₀ ≤ |t − 1| ≤ r` the hypotheses of `exists_pcfAe_bound` hold: `U` is used for `ph(t − 1) ≤ 5π/6`, `ΓV + iU` for `ph(t − 1) > 5π/6`.
`exists_disk_bound`: with `exists_coeff_extension`, the coefficients are holomorphic at `t = 1` and the expansions are uniform in a disk.
-/

open Complex Set Filter Topology
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The four expansions on an upper half annulus. -/
theorem exists_annulus_bound {r : ℝ} (hr : r ≤ 1 / 2) (hdisk : ∀ t : ℂ, ‖t - 1‖ ≤ r → 0 ≤ t.im → t ≠ 1 → LGAiry t (pcfζc t) (pcfφc t) ∧ arg (pcfζc t) = arg (t - 1) + arg (lgκf t) ∧
    |arg (lgκf t)| ≤ π / 12) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, 0 ≤ t.im → ρ₀ ≤ ‖t - 1‖ → ‖t - 1‖ ≤ r →
    ‖pcfAe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, pcfcoA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfBe μ t (pcfζc t) (pcfφc t) * (pcfφc t * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfCe μ t (pcfζc t) (pcfφc t) + (pcfφc t * lgρ 1 t) ^ 2 * ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ ‖pcfφc t * lgρ 1 t‖ ^ 2 * (C / (μ ^ 2) ^ (2 * n)) ∧
    ‖pcfDe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, pcfcoD s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  have hπ := Real.pi_pos
  rcases lt_or_ge r ρ₀ with hlt | hρr
  · exact ⟨0, 1, le_rfl, le_rfl, fun μ _ _ t _ h1 h2 => absurd (h1.trans h2) (not_le.2 hlt)⟩
  have hδ1 : ρ₀ / 2 ≤ 1 := by linarith
  have hδ0 : 0 < ρ₀ / 2 := by positivity
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfN0_bound hδ0 hδ1 (2 * n + 1)
  obtain ⟨C₂, u₂, hC₂, hu₂, h2⟩ := exists_pcfNm_bound hδ0 (2 * n + 1)
  obtain ⟨C₃, u₃, hC₃, hu₃, h3⟩ := exists_pcfNp_bound hδ0 hδ1 (2 * n + 1)
  set X := (ρ₀ ^ (3 / 2 : ℝ) * (2 / 3))⁻¹ with hX
  have hX0 : 0 < ρ₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hρ₀ _
  obtain ⟨C, hC, h4⟩ := exists_pcfAe_bound n (R := 1 + 3 / ρ₀) (X := X) (C₀ := C₁ + C₂ + C₃) (by positivity) (by positivity)
  refine ⟨C, max (max u₁ u₂) u₃, hC, hu₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun μ hμ hu t him hρt htr => ?_⟩
  have hu1 : u₁ ≤ μ ^ 2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hu
  have hu2 : u₂ ≤ μ ^ 2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hu
  have hu3 : u₃ ≤ μ ^ 2 := (le_max_right _ _).trans hu
  have hpos : 0 < ‖t - 1‖ := hρ₀.trans_le hρt
  have ht1 : t ≠ 1 := sub_ne_zero.1 (norm_pos_iff.1 hpos)
  have ht : ‖t - 1‖ < 1 := by linarith
  have hre := disk_re ht
  obtain ⟨hA, harg, hκ⟩ := hdisk t htr him ht1
  obtain ⟨hq0, -⟩ := disk_log_q ht ht1 him
  have hP : 0 ≤ ((μ ^ 2) ^ (2 * n + 1))⁻¹ := by positivity
  have w {a : ℝ} (ha : a ≤ C₁ + C₂ + C₃) : a / (μ ^ 2) ^ (2 * n + 1) ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right ha hP
  -- `p` is bounded
  have hp : ‖lgp 1 t‖ ≤ 1 + 3 / ρ₀ := by
    have e : lgp 1 t ^ 2 = t ^ 2 / lgq 1 t := by rw [lgp, div_pow, lgr_sq]
    have hq : ρ₀ ≤ ‖lgq 1 t‖ := by
      rw [show lgq 1 t = (t - 1) * (t + 1) by rw [lgq]; ring, norm_mul]
      have h5 : 1 ≤ ‖t + 1‖ := le_trans (by rw [add_re, one_re]; linarith) (re_le_norm (t + 1))
      calc ρ₀ = ρ₀ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul hρt h5 zero_le_one (norm_nonneg _)
    have ht3 : ‖t‖ ≤ 3 / 2 := by
      have := norm_add_le (t - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have h5 : ‖lgp 1 t‖ ^ 2 ≤ 3 / ρ₀ := by
      rw [← norm_pow, e, norm_div, norm_pow]
      exact div_le_div₀ (by norm_num) (by nlinarith [norm_nonneg t]) hρ₀ hq
    have h6 : 0 ≤ 3 / ρ₀ := by positivity
    nlinarith [norm_nonneg (lgp 1 t), sq_nonneg (‖lgp 1 t‖ - 1)]
  -- `1/ξ` is bounded
  have hξ : ‖lgξ 1 t‖⁻¹ ≤ X := by
    rw [hX]
    refine inv_anti₀ (by positivity) ?_
    rw [lgξ_eq_lgKf ht ht1 him, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    exact mul_le_mul (Real.rpow_le_rpow hρ₀.le hρt (by norm_num)) ((lgKf_re_ge ht).trans (re_le_norm _)) (by norm_num) (by positivity)
  obtain ⟨k1, k2⟩ := abs_le.1 hκ
  have a1 : 0 ≤ arg (t - 1) := arg_nonneg_iff.2 (by simpa using him)
  have a2 := arg_le_pi (t - 1)
  have ecos := norm_mul_cos_arg (t - 1)
  have esin := norm_mul_sin_arg (t - 1)
  rw [sub_re, one_re] at ecos
  rw [sub_im, one_im, sub_zero] at esin
  obtain ⟨p1, p2⟩ := h3 μ hμ hu3 t him (Or.inl ⟨hre, by linarith⟩)
  refine h4 μ t _ _ hμ (hu₁.trans hu1) hA hp hξ ?_ (p1.trans (w (by linarith))) (p2.trans (w (by linarith)))
  rcases le_or_gt (arg (t - 1)) (5 * π / 6) with ha | ha
  · -- `U`
    refine Or.inl ⟨by rw [harg]; linarith, ?_⟩
    have hreg : 1 + ρ₀ / 2 ≤ t.re ∨ 0 < t.re ∧ ρ₀ / 2 ≤ |t.im| := by
      rcases le_or_gt (arg (t - 1)) (π / 6) with hb | hb
      · left
        have h5 : 1 / 2 ≤ Real.cos (arg (t - 1)) := by
          rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi a1 (by linarith) (by linarith)
        nlinarith
      · right
        have h5 : 1 / 2 ≤ Real.sin (arg (t - 1)) := by
          rw [← Real.cos_pi_div_three, ← Real.cos_pi_div_two_sub, ← Real.cos_abs (π / 2 - _)]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
        refine ⟨hre, ?_⟩
        rw [abs_of_nonneg him, ← esin]; nlinarith
    obtain ⟨q1, q2⟩ := h1 μ hμ hu1 t hreg
    exact ⟨q1.trans (w (by linarith)), q2.trans (w (by linarith))⟩
  · -- `ΓV + iU`
    refine Or.inr ⟨by rw [harg]; linarith, ?_⟩
    have h5 : Real.cos (arg (t - 1)) ≤ -(1 / 2) := by
      have h6 := Real.cos_le_cos_of_nonneg_of_le_pi (x := π - arg (t - 1)) (y := π / 3) (by linarith) (by linarith) (by linarith)
      rw [Real.cos_pi_sub, Real.cos_pi_div_three] at h6; linarith
    have hx : t.re ≤ 1 - ρ₀ / 2 := by nlinarith
    have hup : LGUp t := by
      rcases him.lt_or_eq with h | h
      · exact lgUp_of_quadrant h hre
      · rw [show t = (t.re : ℂ) from Complex.ext (by simp) (by simp [← h])]
        exact lgUp_of_real (by rw [abs_of_pos hre]; linarith)
    obtain ⟨q1, q2⟩ := h2 μ hμ hu2 t hup (by rw [abs_of_pos hre]; exact hx)
    exact ⟨q1.trans (w (by linarith)), q2.trans (w (by linarith))⟩

/-! ### Holomorphy and reality -/

theorem airy_ofReal (x : ℝ) : airyAi x = (Airy.Ai x : ℝ) ∧ airyAiD x = (Airy.AiD x : ℝ) ∧ airyBi x = (Airy.Bi x : ℝ) ∧ airyBiD x = (Airy.BiD x : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [airyAi_ofReal, airyAiD_ofReal, airyBi_ofReal, airyBiD_ofReal]

theorem differentiable_pcfμ (μ : ℝ) : Differentiable ℂ (pcfUμ μ) ∧ Differentiable ℂ (pcfVμ μ) ∧ Differentiable ℂ (pcfUDμ μ) ∧ Differentiable ℂ (pcfVDμ μ) := by
  have hl : Differentiable ℂ fun t : ℂ => (μ : ℂ) * (√2 : ℝ) * t := by fun_prop
  have hU (a : ℂ) : Differentiable ℂ (pcfU a) ∧ Differentiable ℂ (pcfUD a) :=
    ⟨fun z => (isPCFOn_pcfU a z (mem_univ z)).1.differentiableAt, fun z => (isPCFOn_pcfU a z (mem_univ z)).2.differentiableAt⟩
  have hV (a : ℂ) : Differentiable ℂ (pcfV a) ∧ Differentiable ℂ (pcfVD a) :=
    ⟨fun z => (isPCFOn_pcfV a z (mem_univ z)).1.differentiableAt, fun z => (isPCFOn_pcfV a z (mem_univ z)).2.differentiableAt⟩
  exact ⟨(hU _).1.comp hl, ((hV _).1.comp hl).const_mul _, (hU _).2.comp hl, ((hV _).2.comp hl).const_mul _⟩

theorem differentiable_airy : Differentiable ℂ airyAi ∧ Differentiable ℂ airyAiD ∧ Differentiable ℂ airyBi ∧ Differentiable ℂ airyBiD :=
  ⟨fun z => (hasDerivAt_airyAi z).differentiableAt, fun z => (hasDerivAt_airyAiD z).differentiableAt, fun z => (hasDerivAt_airyBi z).differentiableAt,
    fun z => (hasDerivAt_airyBiD z).differentiableAt⟩

theorem differentiableAt_pcfAe {μ : ℝ} (hμ : 0 < μ) {t : ℂ} (ht : ‖t - 1‖ < 1) : DifferentiableAt ℂ (fun t => pcfAe μ t (pcfζc t) (pcfφc t)) t ∧
    DifferentiableAt ℂ (fun t => pcfBe μ t (pcfζc t) (pcfφc t)) t ∧ DifferentiableAt ℂ (fun t => pcfCe μ t (pcfζc t) (pcfφc t)) t ∧ DifferentiableAt ℂ (fun t => pcfDe μ t (pcfζc t) (pcfφc t)) t := by
  obtain ⟨u1, u2, u3, u4⟩ := differentiable_pcfμ μ
  obtain ⟨a1, a2, a3, a4⟩ := differentiable_airy
  have hζ : DifferentiableAt ℂ pcfζc t := (differentiableAt_id.sub_const 1).mul (lgκf_facts ht).2.2.2
  obtain ⟨hφ0, hφ, -, -⟩ := pcfφc_facts ht
  obtain ⟨hK, hK2⟩ := pcfK_ne hμ hφ0
  have hy : DifferentiableAt ℂ (fun t => pcfy μ (pcfζc t)) t := hζ.const_mul _
  have dK : DifferentiableAt ℂ (fun t => pcfK μ (pcfφc t)) t := hφ.const_mul _
  have dK2 : DifferentiableAt ℂ (fun t => pcfK₂ μ (pcfφc t)) t := (differentiableAt_const _).div hφ hφ0
  have c {f : ℂ → ℂ} (hf : Differentiable ℂ f) : DifferentiableAt ℂ (fun t => f (pcfy μ (pcfζc t))) t := (hf _).comp t hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((u1 t).mul (c a4)).sub ((u2 t).mul (c a2))).const_mul _).div dK hK
  · exact ((((((u2 t).mul (c a1)).sub ((u1 t).mul (c a3))).const_mul _).div dK hK)).const_mul _
  · exact ((((((u3 t).mul (c a4)).sub ((u4 t).mul (c a2))).const_mul _).div dK2 hK2)).const_mul _
  · exact ((((u4 t).mul (c a1)).sub ((u3 t).mul (c a3))).const_mul _).div dK2 hK2

/-- Real `ζ`, `φ` give real `𝒜`, `ℬ`, `𝒞`, `𝒟`. -/
theorem pcfAe_im (μ x z f : ℝ) : (pcfAe μ x z f).im = 0 ∧ (pcfBe μ x z f).im = 0 ∧ (pcfCe μ x z f).im = 0 ∧ (pcfDe μ x z f).im = 0 := by
  obtain ⟨u1, u2, u3, u4⟩ := pcfμ_real μ x
  have hy : pcfy μ z = ((μ ^ (4 / 3 : ℝ) * z : ℝ) : ℂ) := by rw [pcfy, ofReal_mul]
  obtain ⟨a1, a2, a3, a4⟩ := airy_ofReal (μ ^ (4 / 3 : ℝ) * z)
  simp only [pcfAe, pcfBe, pcfCe, pcfDe, pcfK, pcfK₂, u1, u2, u3, u4, hy, a1, a2, a3, a4]
  norm_cast

theorem pcfζc_real {x : ℝ} (hx : |x - 1| < 1) : ∃ k : ℝ, 0 < k ∧ lgκf x = k ∧ pcfζc x = (((x - 1) * k : ℝ) : ℂ) ∧ pcfφc x = (((k / (x + 1)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have hx' : ‖(x : ℂ) - 1‖ < 1 := by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]; exact hx
  have h2 := lgKf_ofReal hx
  have h3 := lgKf_re_ge hx'
  have h4 : 0 < 3 / 2 * (lgKf x).re := by linarith
  have h5 : 0 < x + 1 := by have := (abs_lt.1 hx).1; linarith
  have e : lgκf x = (((3 / 2 * (lgKf x).re) ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [lgκf]; nth_rw 1 [h2]
    rw [show (3 / 2 : ℂ) * ((lgKf x).re : ℝ) = ((3 / 2 * (lgKf x).re : ℝ) : ℂ) by push_cast; rfl, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h4.le]
  have hk := Real.rpow_pos_of_pos h4 (2 / 3)
  refine ⟨_, hk, e, by rw [pcfζc, e]; push_cast; ring, ?_⟩
  rw [pcfφc, e, ← ofReal_one, ← ofReal_add, ← ofReal_div, show (((1 : ℝ) : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity)]

/-! ### The disk -/

/-- The coefficients extended to `t = 1` and the expansions in a disk. -/
theorem exists_disk_bound : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ gA gB gC gD : ℕ → ℂ → ℂ,
    (∀ s, (DifferentiableOn ℂ (gA s) (Metric.ball 1 r) ∧ DifferentiableOn ℂ (gB s) (Metric.ball 1 r) ∧ DifferentiableOn ℂ (gC s) (Metric.ball 1 r) ∧ DifferentiableOn ℂ (gD s) (Metric.ball 1 r)) ∧
      ∀ t : ℂ, 0 ≤ t.im → t ≠ 1 → ‖t - 1‖ < r → LGAiry t (pcfζc t) (pcfφc t) ∧ gA s t = pcfcoA s t ∧ gB s t = -pcfcoB s t / (pcfφc t * lgρ 1 t) ^ 2 ∧
        gC s t = -(pcfφc t * lgρ 1 t) ^ 2 * pcfcoC s t ∧ gD s t = pcfcoD s t) ∧
    ∀ n : ℕ, ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, ‖t - 1‖ ≤ r / 2 →
      ‖pcfAe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gA s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
      ‖pcfBe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
      ‖pcfCe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
      ‖pcfDe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, gD s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  obtain ⟨r, hr0, hr, hdisk⟩ := exists_lgAiry_disk
  have hball {t : ℂ} (ht : t ∈ Metric.ball (1 : ℂ) r) : ‖t - 1‖ < 1 := by rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
  have hreal (μ x : ℝ) (hx : |x - 1| < r) : (pcfAe μ x (pcfζc x) (pcfφc x)).im = 0 ∧ (pcfBe μ x (pcfζc x) (pcfφc x)).im = 0 ∧ (pcfCe μ x (pcfζc x) (pcfφc x)).im = 0 ∧
      (pcfDe μ x (pcfζc x) (pcfφc x)).im = 0 := by
    obtain ⟨k, -, -, e1, e2⟩ := pcfζc_real (x := x) (by linarith)
    rw [e1, e2]; exact pcfAe_im μ x _ _
  -- `|φρ|⁴ = |ζ|`, `1 ≤ |κ| ≤ M`
  have hw {t : ℂ} (h : LGAiry t (pcfζc t) (pcfφc t)) : (‖pcfφc t * lgρ 1 t‖ ^ 2) ^ 2 = ‖t - 1‖ * ‖lgκf t‖ := by
    rw [h.rho, ← pow_mul, ← norm_pow, ← cpow_nat_mul, ← norm_mul]; norm_num [pcfζc]
  have hκ1 {t : ℂ} (ht : ‖t - 1‖ < 1) : 1 ≤ ‖lgκf t‖ := by
    have h1 := (lgκf_facts ht).2.2.1
    have h2 : ‖lgκf t‖ ^ (3 / 2 : ℝ) = ‖3 / 2 * lgKf t‖ := by rw [← h1, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    have h3 : 1 ≤ ‖3 / 2 * lgKf t‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; linarith [lgKf_re_ge ht]
    by_contra hlt
    have := Real.rpow_lt_one (norm_nonneg _) (not_le.1 hlt) (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t : ℂ, ‖t - 1‖ ≤ r → ‖lgκf t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (1 : ℂ) r).exists_bound_of_continuousOn (f := lgκf) fun s hs => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hs
      exact (lgκf_facts (by linarith)).2.2.2.continuousAt.continuousWithinAt
    exact ⟨M, fun t ht => hM t (by rwa [Metric.mem_closedBall, dist_eq_norm])⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by simp [hr0.le]))
  have hann (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (n : ℕ) := exists_annulus_bound hr hdisk hρ₀ n
  obtain ⟨gA, hA1, hA2⟩ := exists_coeff_extension (F := fun μ t => pcfAe μ t (pcfζc t) (pcfφc t)) (a := pcfcoA) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfAe hμ (hball ht)).1.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).1) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      exact ⟨C, u₀, hC, hu₀, fun μ hμ hu t him h1 h2 => (h μ hμ hu t him h1 h2.le).1⟩
  obtain ⟨gB, hB1, hB2⟩ := exists_coeff_extension (F := fun μ t => pcfBe μ t (pcfζc t) (pcfφc t)) (a := fun s t => -pcfcoB s t / (pcfφc t * lgρ 1 t) ^ 2) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfAe hμ (hball ht)).2.1.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).2.1) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      refine ⟨C / √ρ₀, u₀, by positivity, hu₀, fun μ hμ hu t him h1 h2 => ?_⟩
      have h3 := (h μ hμ hu t him h1 h2.le).2.1
      have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith
      have hL := (hdisk t h2.le him ht1).1
      have hw0 : pcfφc t * lgρ 1 t ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
      have h4 : √ρ₀ ≤ ‖pcfφc t * lgρ 1 t‖ ^ 2 := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [hw hL]
        calc ρ₀ = ρ₀ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul h1 (hκ1 (by linarith)) zero_le_one (norm_nonneg _)
      have e : pcfBe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, -pcfcoB s t / (pcfφc t * lgρ 1 t) ^ 2 / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
          (pcfBe μ t (pcfζc t) (pcfφc t) * (pcfφc t * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) / (pcfφc t * lgρ 1 t) ^ 2 := by
        rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0), Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e, norm_div, norm_pow (pcfφc t * lgρ 1 t), div_div, mul_comm (√ρ₀), ← div_div]
      exact div_le_div₀ (by positivity) h3 (Real.sqrt_pos.2 hρ₀) h4
  obtain ⟨gC, hC1, hC2⟩ := exists_coeff_extension (F := fun μ t => pcfCe μ t (pcfζc t) (pcfφc t)) (a := fun s t => -(pcfφc t * lgρ 1 t) ^ 2 * pcfcoC s t) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfAe hμ (hball ht)).2.2.1.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).2.2.1) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      refine ⟨√M * C, u₀, by positivity, hu₀, fun μ hμ hu t him h1 h2 => ?_⟩
      have h3 := (h μ hμ hu t him h1 h2.le).2.2.1
      have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith
      have hL := (hdisk t h2.le him ht1).1
      have h4 : ‖pcfφc t * lgρ 1 t‖ ^ 2 ≤ √M := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [hw hL]
        calc _ ≤ 1 * M := mul_le_mul (by linarith) (hM t h2.le) (norm_nonneg _) zero_le_one
          _ = M := one_mul _
      have e : pcfCe μ t (pcfζc t) (pcfφc t) - ∑ s ∈ Finset.range n, -(pcfφc t * lgρ 1 t) ^ 2 * pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
          pcfCe μ t (pcfζc t) (pcfφc t) + (pcfφc t * lgρ 1 t) ^ 2 * ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) := by
        rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e, mul_div_assoc]
      exact h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  obtain ⟨gD, hD1, hD2⟩ := exists_coeff_extension (F := fun μ t => pcfDe μ t (pcfζc t) (pcfφc t)) (a := pcfcoD) (r := r)
    (fun μ hμ t ht => (differentiableAt_pcfAe hμ (hball ht)).2.2.2.differentiableWithinAt) (fun μ x _ hx => (hreal μ x hx).2.2.2) fun ρ₀ hρ₀ n => by
      obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ₀ hρ₀ n
      exact ⟨C, u₀, hC, hu₀, fun μ hμ hu t him h1 h2 => (h μ hμ hu t him h1 h2.le).2.2.2⟩
  refine ⟨r, hr0, by linarith, gA, gB, gC, gD, fun s => ⟨⟨(hA1 s).1, (hB1 s).1, (hC1 s).1, (hD1 s).1⟩, fun t him ht1 ht => ⟨(hdisk t ht.le him ht1).1, (hA1 s).2.2 t him ht1 ht,
    (hB1 s).2.2 t him ht1 ht, (hC1 s).2.2 t him ht1 ht, (hD1 s).2.2 t him ht1 ht⟩⟩, fun n => ?_⟩
  have hr2 : r / 2 < r := by linarith
  obtain ⟨C₁, u₁, h11, h12, h1⟩ := hA2 (r / 2) (by positivity) hr2 n
  obtain ⟨C₂, u₂, h21, h22, h2⟩ := hB2 (r / 2) (by positivity) hr2 n
  obtain ⟨C₃, u₃, h31, h32, h3⟩ := hC2 (r / 2) (by positivity) hr2 n
  obtain ⟨C₄, u₄, h41, h42, h4⟩ := hD2 (r / 2) (by positivity) hr2 n
  refine ⟨C₁ + C₂ + C₃ + C₄, u₁ + u₂ + u₃ + u₄, by positivity, by linarith, fun μ hμ hu t ht => ?_⟩
  have hP : 0 ≤ ((μ ^ 2) ^ (2 * n))⁻¹ := by positivity
  have w {a : ℝ} (ha : a ≤ C₁ + C₂ + C₃ + C₄) : a / (μ ^ 2) ^ (2 * n) ≤ (C₁ + C₂ + C₃ + C₄) / (μ ^ 2) ^ (2 * n) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right ha hP
  exact ⟨(h1 μ hμ (by linarith) t ht).trans (w (by linarith)), (h2 μ hμ (by linarith) t ht).trans (w (by linarith)), (h3 μ hμ (by linarith) t ht).trans (w (by linarith)),
    (h4 μ hμ (by linarith) t ht).trans (w (by linarith))⟩

end Azurite.DLMF
