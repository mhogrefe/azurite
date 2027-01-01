/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10AiryCoeff

@[expose] public section

/-!
# DLMF 12.10.35–12.10.38: expansions in Airy functions, uniform for `t ≥ −1 + δ`

`pcfAs`, `pcfBs'`, `pcfCs`, `pcfDs` are the coefficients `Aₛ(ζ)`, `Bₛ(ζ)`, `Cₛ(ζ)`, `Dₛ(ζ)` as functions of `t > −1`: 12.10.42, 12.10.46 for `t ≠ 1`, and the limit at `t = 1`.
The expansions are stated in the strong form in which one pair of error terms serves both `U` and `V` (`dlmf_12_10_35_37`, `dlmf_12_10_36_38`): with the exact functions
`𝒜 = ∑_{s<n}Aₛ/μ^{4s} + ρ₁`, `ℬ = ∑_{s<n}Bₛ/μ^{4s} + ρ₂`, `|ρᵢ| ≤ Cμ^{−4n}` for all `t ≥ −1 + δ`; for `Cₛ`, which grows like `ζ^{½}`, the error is `C(1 + |ζ|^{½})μ^{−4n}`.
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-- The value at `t ≠ 1`, the limit at `t = 1`. -/
noncomputable def pcfAtOne (f : ℝ → ℝ) (t : ℝ) : ℝ := if t = 1 then limUnder (𝓝[≠] 1) f else f t
/-- **`Aₛ(ζ)`, `Bₛ(ζ)`, `Cₛ(ζ)`, `Dₛ(ζ)`** of DLMF 12.10.35–12.10.46, as functions of `t`. -/
noncomputable def pcfAs' (s : ℕ) : ℝ → ℝ := pcfAtOne (pcfAfm s)
noncomputable def pcfBs' (s : ℕ) : ℝ → ℝ := pcfAtOne (pcfBfm s)
noncomputable def pcfCs' (s : ℕ) : ℝ → ℝ := pcfAtOne (pcfCfm s)
noncomputable def pcfDs' (s : ℕ) : ℝ → ℝ := pcfAtOne (pcfDfm s)

theorem pcfAtOne_ne {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ 1) : pcfAtOne f t = f t := by rw [pcfAtOne]; exact ite_eq_right ht

/-- A holomorphic extension gives the value at `1`. -/
theorem pcfAtOne_eq {f : ℝ → ℝ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball 1 r)) (h : ∀ t : ℝ, t ≠ 1 → |t - 1| < r → g t = (f t : ℝ)) {t : ℝ} (ht : |t - 1| < r) :
    g t = (pcfAtOne f t : ℝ) := by
  rcases eq_or_ne t 1 with rfl | h1
  · have hc : ContinuousAt g 1 := (hg.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).continuousAt
    have hl : Tendsto (fun x : ℝ => (g x).re) (𝓝[≠] 1) (𝓝 (g 1).re) := by
      have h2 : ContinuousAt (fun x : ℝ => (g x).re) 1 := continuous_re.continuousAt.comp (ContinuousAt.comp (g := g) (by simpa using hc) continuous_ofReal.continuousAt)
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
    have him : Tendsto (fun x : ℝ => (g x).im) (𝓝[≠] 1) (𝓝 (g 1).im) := by
      have h2 : ContinuousAt (fun x : ℝ => (g x).im) 1 := continuous_im.continuousAt.comp (ContinuousAt.comp (g := g) (by simpa using hc) continuous_ofReal.continuousAt)
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] 1, g x = (f x : ℝ) := by
      have h3 : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), |x - 1| < r := nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hr))
      filter_upwards [h3, self_mem_nhdsWithin] with x hx hx1 using h x hx1 hx
    have e1 : limUnder (𝓝[≠] (1 : ℝ)) f = (g 1).re := (hl.congr' (hev.mono fun x hx => by rw [hx, ofReal_re])).limUnder_eq
    have e2 : (g 1).im = 0 := tendsto_nhds_unique him (tendsto_const_nhds.congr' (hev.mono fun x hx => by show (0 : ℝ) = (g x).im; rw [hx, ofReal_im]))
    rw [pcfAtOne, ite_eq_left rfl, e1, ofReal_one]
    exact Complex.ext (by simp) (by simp [e2])
  · rw [pcfAtOne_ne h1]; exact h t h1 ht

/-- The expansions away from `t = 1`. -/
theorem exists_far_bound {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, -1 + δ ≤ t → ρ ≤ |t - 1| →
    ‖pcfAe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfAfm s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfBe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfBfm s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfCe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfCfm s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C * √|pcfζ t| / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfDe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfDfm s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  have hπ := Real.pi_pos
  set m := min (min δ ρ) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min hδ hρ) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hmρ : m ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := exists_pcfN0_bound hm0 hm1 (2 * n + 1)
  obtain ⟨C₂, u₂, hC₂, hu₂, h2⟩ := exists_pcfNm_bound hm0 (2 * n + 1)
  obtain ⟨C₃, u₃, hC₃, hu₃, h3⟩ := exists_pcfNp_bound hm0 hm1 (2 * n + 1)
  -- `|ξ| ≥ ξ₀`
  set ξ₀ := min (pcfξ (1 + ρ)) (pcfη (1 - ρ)) with hξ₀
  have hξ0 : 0 < ξ₀ := lt_min (pcfξ_pos (by linarith)) (pcfη_pos (by linarith) (by linarith))
  obtain ⟨C, hC, h4⟩ := exists_pcfAe_bound n (R := 1 + 1 / m) (X := ξ₀⁻¹) (C₀ := C₁ + C₂ + C₃) (by positivity) (by positivity)
  set z₀ := (3 / 2 * ξ₀) ^ (2 / 3 : ℝ) with hz₀
  have hz0 : 0 < z₀ := by positivity
  refine ⟨C + C / √z₀, u₁ + u₂ + u₃, by positivity, by linarith, fun μ hμ hu t ht htρ => ?_⟩
  have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, abs_zero] at htρ; linarith
  have htm : -1 < t := by linarith
  obtain ⟨hL, harg1, harg2⟩ := lgAiry_real htm ht1
  have hP : 0 ≤ ((μ ^ 2) ^ (2 * n + 1))⁻¹ := by positivity
  have w {a : ℝ} (ha : a ≤ C₁ + C₂ + C₃) : a / (μ ^ 2) ^ (2 * n + 1) ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right ha hP
  -- the data on the two sides
  obtain ⟨hp, hξn, hN⟩ : ‖lgp 1 t‖ ≤ 1 + 1 / m ∧ ξ₀ ≤ ‖lgξ 1 t‖ ∧ (arg (pcfζ t : ℂ) ≤ 11 * π / 12 ∧ ‖pcfN0 μ t - lgS lgQ 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1) ∧
        ‖pcfN0D μ t - lgS (lgDer lgQ) 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1) ∨
      π / 2 ≤ arg (pcfζ t : ℂ) ∧ ‖pcfNm μ t - lgS lgQ 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1) ∧
        ‖pcfNmD μ t - lgS (lgDer lgQ) 1 (2 * n + 1) (μ ^ 2) (lgp 1 t)‖ ≤ (C₁ + C₂ + C₃) / (μ ^ 2) ^ (2 * n + 1)) := by
    have hm2 : 0 < 1 / m := by positivity
    have e : ‖lgp 1 (t : ℂ)‖ ^ 2 = t ^ 2 / |t ^ 2 - 1| := by
      rw [← norm_pow, lgp, div_pow, lgr_sq, lgq, ← ofReal_one, ← ofReal_pow, ← ofReal_sub, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    have hsq {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 1 + 1 / m) : x ≤ 1 + 1 / m := by nlinarith [sq_nonneg (x - 1)]
    rcases lt_or_gt_of_ne ht1 with h | h
    · have hx : t ≤ 1 - ρ := by rw [abs_of_neg (by linarith)] at htρ; linarith
      have habs : |t| ≤ 1 - m := abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨hsq (norm_nonneg _) ?_, ?_, Or.inr ⟨by rw [harg2 h]; linarith, ?_⟩⟩
      · have h5 : t ^ 2 ≤ (1 - m) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) habs 2
        have h6 : m ≤ |t ^ 2 - 1| := by rw [abs_of_neg (by nlinarith)]; nlinarith
        rw [e]
        exact (div_le_div₀ zero_le_one (by nlinarith) hm0 h6).trans (by linarith)
      · rw [(lg_real_lt (lt_of_le_of_lt habs (by linarith))).2.2, norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (pcfη_pos htm.le h).le]
        exact (min_le_right _ _).trans (pcfη_strictAnti.antitoneOn ⟨htm.le, h.le⟩ ⟨by linarith, by linarith⟩ hx)
      · obtain ⟨q1, q2⟩ := h2 μ hμ (by linarith) t (lgUp_of_real (lt_of_le_of_lt habs (by linarith))) (by rwa [ofReal_re])
        exact ⟨q1.trans (w (by linarith)), q2.trans (w (by linarith))⟩
    · have hx : 1 + ρ ≤ t := by rw [abs_of_pos (by linarith)] at htρ; linarith
      refine ⟨hsq (norm_nonneg _) ?_, ?_, Or.inl ⟨by rw [harg1 h]; positivity, ?_⟩⟩
      · have h6 : m ≤ t ^ 2 - 1 := by nlinarith
        rw [e, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
        have : 1 ≤ 1 / m * (t ^ 2 - 1) := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hm0]; linarith
        linarith
      · rw [(lg_real_gt h).2.2.1, Complex.norm_real, Real.norm_of_nonneg (pcfξ_pos h).le]
        exact (min_le_left _ _).trans (pcfξ_strictMono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 h.le) hx)
      · obtain ⟨q1, q2⟩ := h1 μ hμ (by linarith) t (Or.inl (by rw [ofReal_re]; linarith))
        exact ⟨q1.trans (w (by linarith)), q2.trans (w (by linarith))⟩
  obtain ⟨p1, p2⟩ := h3 μ hμ (by linarith) t (by simp) (by
    rcases lt_or_gt_of_ne ht1 with h | h
    · right
      have hx : t ≤ 1 - ρ := by rw [abs_of_neg (by linarith)] at htρ; linarith
      exact ⟨by simp, by rw [ofReal_re]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    · left; exact ⟨by rw [ofReal_re]; linarith, by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith⟩)
  obtain ⟨b1, b2, b3, b4⟩ := h4 μ t _ _ hμ (by linarith) hL hp (inv_anti₀ hξ0 hξn) hN (p1.trans (w (by linarith))) (p2.trans (w (by linarith)))
  have hc (s : ℕ) := pcf_coeff_eq htm ht1 s
  have hc1 (s : ℕ) : ((pcfAfm s t : ℝ) : ℂ) = pcfcoA s t := (hc s).1.symm
  have hc2 (s : ℕ) : ((pcfBfm s t : ℝ) : ℂ) = -pcfcoB s t / ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 := (hc s).2.1.symm
  have hc3 (s : ℕ) : ((pcfCfm s t : ℝ) : ℂ) = -((pcfφ t : ℂ) * lgρ 1 t) ^ 2 * pcfcoC s t := (hc s).2.2.1.symm
  have hc4 (s : ℕ) : ((pcfDfm s t : ℝ) : ℂ) = pcfcoD s t := (hc s).2.2.2.symm
  have hw0 : (pcfφ t : ℂ) * lgρ 1 t ≠ 0 := mul_ne_zero hL.φ_ne hL.ρ_ne
  have hw : ‖(pcfφ t : ℂ) * lgρ 1 t‖ ^ 2 = √|pcfζ t| := by
    refine (Real.sqrt_eq_iff_mul_self_eq (abs_nonneg _) (by positivity)).2 ?_ |>.symm
    rw [hL.rho, ← Real.norm_eq_abs, ← Complex.norm_real, ← sq, ← pow_mul, ← norm_pow, ← cpow_nat_mul]; norm_num
  have hzz : z₀ ≤ |pcfζ t| := by
    have h5 : ‖lgξ 1 (t : ℂ)‖ = 2 / 3 * |pcfζ t| ^ (3 / 2 : ℝ) := by
      rw [← hL.xi, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h5] at hξn
    have h6 : 3 / 2 * ξ₀ ≤ |pcfζ t| ^ (3 / 2 : ℝ) := by linarith
    have h7 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (abs_nonneg _), show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, Real.rpow_one] at h7
  have hQ : 0 ≤ ((μ ^ 2) ^ (2 * n))⁻¹ := by positivity
  have hCz : 0 ≤ C / √z₀ := by positivity
  have w' : C / (μ ^ 2) ^ (2 * n) ≤ (C + C / √z₀) / (μ ^ 2) ^ (2 * n) := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hc1]; exact b1.trans w'
  · simp only [hc2]
    have e : pcfBe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, -pcfcoB s t / ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
        (pcfBe μ t (pcfζ t) (pcfφ t) * ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 + ∑ s ∈ Finset.range n, pcfcoB s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) / ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 := by
      rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw0), Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, norm_div, norm_pow ((pcfφ t : ℂ) * lgρ 1 t), hw]
    have h5 : C / (μ ^ 2) ^ (2 * n) / √z₀ ≤ (C + C / √z₀) / (μ ^ 2) ^ (2 * n) := by
      rw [div_right_comm, div_eq_mul_inv _ ((μ ^ 2) ^ (2 * n)), div_eq_mul_inv _ ((μ ^ 2) ^ (2 * n))]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    exact (div_le_div₀ (by positivity) b2 (Real.sqrt_pos.2 hz0) (Real.sqrt_le_sqrt hzz)).trans h5
  · simp only [hc3]
    have e : pcfCe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, -((pcfφ t : ℂ) * lgρ 1 t) ^ 2 * pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) =
        pcfCe μ t (pcfζ t) (pcfφ t) + ((pcfφ t : ℂ) * lgρ 1 t) ^ 2 * ∑ s ∈ Finset.range n, pcfcoC s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) := by
      rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    rw [hw] at b3
    refine b3.trans ?_
    rw [mul_comm (C + _), mul_div_assoc]; exact mul_le_mul_of_nonneg_left w' (Real.sqrt_nonneg _)
  · simp only [hc4]; exact b4.trans w'

/-- The expansions of the exact coefficient functions for all `t ≥ −1 + δ`. -/
theorem exists_airy_coeff_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, -1 + δ ≤ t →
    ‖pcfAe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfAs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfBe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfBs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfCe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfCs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C * (1 + √|pcfζ t|) / (μ ^ 2) ^ (2 * n) ∧
    ‖pcfDe μ t (pcfζ t) (pcfφ t) - ∑ s ∈ Finset.range n, (pcfDs' s t : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  obtain ⟨r, hr0, hr1, gA, gB, gC, gD, hg, hb⟩ := exists_disk_bound
  obtain ⟨C₁, u₁, hC₁, hu₁, h1⟩ := hb n
  obtain ⟨C₂, u₂, hC₂, hu₂, h2⟩ := exists_far_bound hδ (ρ := r / 2) (by positivity) (by linarith) n
  refine ⟨C₁ + C₂, u₁ + u₂, by positivity, by linarith, fun μ hμ hu t ht => ?_⟩
  have hP : 0 ≤ ((μ ^ 2) ^ (2 * n))⁻¹ := by positivity
  have w {a b : ℝ} (hab : a ≤ b) : a / (μ ^ 2) ^ (2 * n) ≤ b / (μ ^ 2) ^ (2 * n) := by rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hab hP
  have hs := Real.sqrt_nonneg |pcfζ t|
  rcases le_or_gt |t - 1| (r / 2) with h | h
  · -- near `t = 1`
    have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmem {x : ℝ} (hx : |x - 1| < r) (hx1 : x ≠ 1) : pcfζc x = (pcfζ x : ℝ) ∧ pcfφc x = (pcfφ x : ℝ) := by
      have h3 : -1 < x := by have := (abs_lt.1 hx).1; linarith
      exact ((hg 0).2 x (by simp) (fun h0 => hx1 (by exact_mod_cast h0)) (by rwa [hnorm])).1.unique (lgAiry_real h3 hx1).1
    have hval (s : ℕ) {x : ℝ} (hx : |x - 1| < r) (hx1 : x ≠ 1) : gA s x = (pcfAfm s x : ℝ) ∧ gB s x = (pcfBfm s x : ℝ) ∧ gC s x = (pcfCfm s x : ℝ) ∧ gD s x = (pcfDfm s x : ℝ) := by
      have h3 : -1 < x := by have := (abs_lt.1 hx).1; linarith
      obtain ⟨-, a1, a2, a3, a4⟩ := (hg s).2 x (by simp) (fun h0 => hx1 (by exact_mod_cast h0)) (by rwa [hnorm])
      obtain ⟨c1, c2, c3, c4⟩ := pcf_coeff_eq h3 hx1 s
      rw [(hmem hx hx1).2] at a2 a3
      exact ⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4⟩
    have hx : |t - 1| < r := by linarith
    have hζφ : pcfζc t = (pcfζ t : ℝ) ∧ pcfφc t = (pcfφ t : ℝ) := by
      rcases eq_or_ne t 1 with rfl | h1
      · rw [ofReal_one]; exact pcfζc_one
      · exact hmem hx h1
    obtain ⟨k1, k2, k3, k4⟩ := h1 μ hμ (by linarith) t (by rw [hnorm]; exact h)
    rw [hζφ.1, hζφ.2] at k1 k2 k3 k4
    obtain ⟨d1, d2, d3, d4⟩ : (∀ s, gA s t = (pcfAs' s t : ℝ)) ∧ (∀ s, gB s t = (pcfBs' s t : ℝ)) ∧ (∀ s, gC s t = (pcfCs' s t : ℝ)) ∧ ∀ s, gD s t = (pcfDs' s t : ℝ) :=
      ⟨fun s => pcfAtOne_eq hr0 (hg s).1.1 (fun x h1 hx => (hval s hx h1).1) hx, fun s => pcfAtOne_eq hr0 (hg s).1.2.1 (fun x h1 hx => (hval s hx h1).2.1) hx,
        fun s => pcfAtOne_eq hr0 (hg s).1.2.2.1 (fun x h1 hx => (hval s hx h1).2.2.1) hx, fun s => pcfAtOne_eq hr0 (hg s).1.2.2.2 (fun x h1 hx => (hval s hx h1).2.2.2) hx⟩
    simp only [d1, d2, d3, d4] at k1 k2 k3 k4
    exact ⟨k1.trans (w (by linarith)), k2.trans (w (by linarith)), k3.trans (w (by nlinarith)), k4.trans (w (by linarith))⟩
  · have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, abs_zero] at h; linarith
    obtain ⟨k1, k2, k3, k4⟩ := h2 μ hμ (by linarith) t ht h.le
    simp only [pcfAs', pcfBs', pcfCs', pcfDs', pcfAtOne_ne ht1]
    exact ⟨k1.trans (w (by linarith)), k2.trans (w (by linarith)), k3.trans (w (by nlinarith)), k4.trans (w (by linarith))⟩

/-! ### The statements -/

theorem pcf_real_part {z : ℂ} {a : ℕ → ℝ} {n : ℕ} {μ ε : ℝ} (h0 : z.im = 0) (h : ‖z - ∑ s ∈ Finset.range n, (a s : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ ε) :
    ∃ ρ : ℝ, |ρ| ≤ ε ∧ z = ((∑ s ∈ Finset.range n, a s / μ ^ (4 * s) + ρ : ℝ) : ℂ) := by
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have hs : ∑ s ∈ Finset.range n, (a s : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s) = ((∑ s ∈ Finset.range n, a s / μ ^ (4 * s) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl fun s _ => by rw [← pow_mul]; congr 2; ring
  refine ⟨z.re - ∑ s ∈ Finset.range n, a s / μ ^ (4 * s), ?_, by rw [add_sub_cancel]; exact hz⟩
  rw [hs, hz, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simpa using h

/-- **DLMF 12.10.35, 12.10.37**, uniformly for `t ≥ −1 + δ`:
`U(−½μ², μt√2) = 2π^{½}μ^{⅓}g(μ)φ(ζ)(Ai(μ^{4/3}ζ)(∑_{s<n}Aₛ(ζ)/μ^{4s} + O(μ^{−4n})) + (Ai′(μ^{4/3}ζ)/μ^{8/3})(∑_{s<n}Bₛ(ζ)/μ^{4s} + O(μ^{−4n})))`,
and the same for `Γ(½ + ½μ²)V(−½μ², μt√2)` with `Bi` in place of `Ai` (and the same error terms). -/
theorem dlmf_12_10_35_37 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, -1 + δ ≤ t → ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * n) ∧ |ρ₂| ≤ C / μ ^ (4 * n) ∧
    pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = 2 * √π * μ ^ (1 / 3 : ℝ) * pcfg μ * pcfφ t *
      (Airy.Ai (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfAs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfBs' s t / μ ^ (4 * s) + ρ₂)) ∧
    pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = 2 * √π * μ ^ (1 / 3 : ℝ) * pcfg μ * pcfφ t / Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) *
      (Airy.Bi (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfAs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.BiD (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfBs' s t / μ ^ (4 * s) + ρ₂)) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_airy_coeff_bound hδ n
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  obtain ⟨k1, k2, -, -⟩ := h μ hμ hu t ht
  obtain ⟨i1, i2, -, -⟩ := pcfAe_im μ t (pcfζ t) (pcfφ t)
  obtain ⟨ρ₁, h1, e1⟩ := pcf_real_part i1 k1
  obtain ⟨ρ₂, h2, e2⟩ := pcf_real_part i2 k2
  rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring] at h1 h2
  have hΓ : 0 < Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨r1, r2, -, -⟩ := pcf_airy_repr hμ t (pcfζ t) (ofReal_ne_zero.2 (pcfφ_pos (by linarith : -1 < t)).ne')
  obtain ⟨u1, u2, -, -⟩ := pcfμ_real μ t
  have hy : pcfy μ (pcfζ t) = ((μ ^ (4 / 3 : ℝ) * pcfζ t : ℝ) : ℂ) := by rw [pcfy, ofReal_mul]
  obtain ⟨a1, a2, a3, a4⟩ := airy_ofReal (μ ^ (4 / 3 : ℝ) * pcfζ t)
  rw [u1, hy, a1, a2, e1, e2, pcfK] at r1
  rw [u2, hy, a3, a4, e1, e2, pcfK] at r2
  refine ⟨ρ₁, ρ₂, h1, h2, by exact_mod_cast r1, ?_⟩
  have r2' : Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = 2 * √π * μ ^ (1 / 3 : ℝ) * pcfg μ * pcfφ t *
      (Airy.Bi (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfAs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.BiD (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfBs' s t / μ ^ (4 * s) + ρ₂)) := by exact_mod_cast r2
  rw [div_mul_eq_mul_div (2 * √π * μ ^ (1 / 3 : ℝ) * pcfg μ * pcfφ t), eq_div_iff hΓ.ne', mul_comm, r2']

/-- **DLMF 12.10.36, 12.10.38**, uniformly for `t ≥ −1 + δ`:
`U′(−½μ², μt√2) = ((2π)^{½}μ^{⅔}g(μ)/φ(ζ))((Ai(μ^{4/3}ζ)/μ^{4/3})(∑_{s<n}Cₛ(ζ)/μ^{4s} + O((1 + |ζ|^{½})μ^{−4n})) + Ai′(μ^{4/3}ζ)(∑_{s<n}Dₛ(ζ)/μ^{4s} + O(μ^{−4n})))`,
and the same for `Γ(½ + ½μ²)V′(−½μ², μt√2)` with `Bi` in place of `Ai`. -/
theorem dlmf_12_10_36_38 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, -1 + δ ≤ t → ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C * (1 + √|pcfζ t|) / μ ^ (4 * n) ∧ |ρ₂| ≤ C / μ ^ (4 * n) ∧
    pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = √(2 * π) * μ ^ (2 / 3 : ℝ) * pcfg μ / pcfφ t *
      (Airy.Ai (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfCs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfDs' s t / μ ^ (4 * s) + ρ₂)) ∧
    pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = √(2 * π) * μ ^ (2 / 3 : ℝ) * pcfg μ / (pcfφ t * Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2)) *
      (Airy.Bi (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfCs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.BiD (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfDs' s t / μ ^ (4 * s) + ρ₂)) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_airy_coeff_bound hδ n
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  obtain ⟨-, -, k1, k2⟩ := h μ hμ hu t ht
  obtain ⟨-, -, i1, i2⟩ := pcfAe_im μ t (pcfζ t) (pcfφ t)
  obtain ⟨ρ₁, h1, e1⟩ := pcf_real_part i1 k1
  obtain ⟨ρ₂, h2, e2⟩ := pcf_real_part i2 k2
  rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring] at h1 h2
  have hΓ : 0 < Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨-, -, r1, r2⟩ := pcf_airy_repr hμ t (pcfζ t) (ofReal_ne_zero.2 (pcfφ_pos (by linarith : -1 < t)).ne')
  obtain ⟨-, -, u1, u2⟩ := pcfμ_real μ t
  have hy : pcfy μ (pcfζ t) = ((μ ^ (4 / 3 : ℝ) * pcfζ t : ℝ) : ℂ) := by rw [pcfy, ofReal_mul]
  obtain ⟨a1, a2, a3, a4⟩ := airy_ofReal (μ ^ (4 / 3 : ℝ) * pcfζ t)
  rw [u1, hy, a1, a2, e1, e2, pcfK₂] at r1
  rw [u2, hy, a3, a4, e1, e2, pcfK₂] at r2
  refine ⟨ρ₁, ρ₂, h1, h2, by exact_mod_cast r1, ?_⟩
  have r2' : Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = √(2 * π) * μ ^ (2 / 3 : ℝ) * pcfg μ / pcfφ t *
      (Airy.Bi (μ ^ (4 / 3 : ℝ) * pcfζ t) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range n, pcfCs' s t / μ ^ (4 * s) + ρ₁) +
        Airy.BiD (μ ^ (4 / 3 : ℝ) * pcfζ t) * (∑ s ∈ Finset.range n, pcfDs' s t / μ ^ (4 * s) + ρ₂)) := by exact_mod_cast r2
  rw [← div_div, div_mul_eq_mul_div (_ / pcfφ t), eq_div_iff hΓ.ne', mul_comm, r2']

end Azurite.DLMF
