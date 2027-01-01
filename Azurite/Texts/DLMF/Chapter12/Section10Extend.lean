/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Zeta

@[expose] public section

/-!
# DLMF §12.10(vii): the expansions near the turning point

`exists_coeff_extension`: if functions `F(μ, ·)`, holomorphic near `t = 1` and real on the real axis, have an expansion `∑aₛ(t)μ^{−4s}` uniformly on the upper halves of the
annuli `ρ₀ ≤ |t − 1| ≤ r`, then the `aₛ` extend holomorphically to `t = 1`, and by the maximum principle the expansion holds uniformly in a full neighbourhood of `t = 1`.
Applied to `𝒜`, `ℬ`, `𝒞`, `𝒟` (`exists_annulus_bound`), whose expansions away from `t = 1` come from those in elementary functions, this gives the expansions 12.10.35–12.10.38
through the turning point.
-/

open Complex Set Filter Topology
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Reflection, maximum principle, removable coefficients -/

/-- Holomorphic near `1`, real on the real axis: `F(t̄) = conj F(t)`. -/
theorem conj_of_real {F : ℂ → ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 1 r)) (hreal : ∀ x : ℝ, |x - 1| < r → (F x).im = 0) {t : ℂ} (ht : t ∈ Metric.ball (1 : ℂ) r) :
    F (conj t) = conj (F t) := by
  have hr : 0 < r := Metric.pos_of_mem_ball ht
  have hconj {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) r) : conj s ∈ Metric.ball (1 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
    rwa [← map_one (starRingEnd ℂ), ← map_sub, norm_conj]
  have hG : DifferentiableOn ℂ (fun s => conj (F (conj s))) (Metric.ball 1 r) := fun s hs => by
    have := ((hF _ (hconj hs)).differentiableAt (Metric.isOpen_ball.mem_nhds (hconj hs))).conj_conj
    rw [conj_conj] at this
    exact this.differentiableWithinAt
  have h1 := (hF.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) ?_
  · have := h1 (hconj ht)
    simpa using this
  · -- the points `1 + ε`
    have hl : Tendsto (fun ε : ℝ => (1 : ℂ) + ε) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => (1 : ℂ) + ε := by fun_prop
        have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      · filter_upwards [self_mem_nhdsWithin] with ε hε h0
        have : (ε : ℂ) = 0 := by simpa using h0
        exact (ne_of_gt hε) (ofReal_eq_zero.1 this)
    refine hl.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    have h2 := hreal (1 + ε) (by rw [add_sub_cancel_left, abs_of_pos hε.1]; exact hε.2)
    push_cast at h2
    have e : conj ((1 : ℂ) + ε) = 1 + ε := by simp
    show F (1 + ε) = conj (F (conj (1 + ε)))
    rw [e]; exact (conj_eq_iff_im.2 h2).symm

/-- A bound on the upper half of the circle holds in the disk. -/
theorem norm_le_of_upper_circle {F : ℂ → ℂ} {r ρ M : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hF : DifferentiableOn ℂ F (Metric.ball 1 r)) (hreal : ∀ x : ℝ, |x - 1| < r → (F x).im = 0)
    (h : ∀ t : ℂ, 0 ≤ t.im → ‖t - 1‖ = ρ → ‖F t‖ ≤ M) {t : ℂ} (ht : ‖t - 1‖ ≤ ρ) : ‖F t‖ ≤ M := by
  have hsub : Metric.closedBall (1 : ℂ) ρ ⊆ Metric.ball 1 r := Metric.closedBall_subset_ball hρr
  have hd : DiffContOnCl ℂ F (Metric.ball 1 ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hρ.ne']; exact hF.mono hsub
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (fun s hs => ?_) (by rw [closure_ball _ hρ.ne', Metric.mem_closedBall, dist_eq_norm]; exact ht)
  rw [frontier_ball _ hρ.ne', Metric.mem_sphere, dist_eq_norm] at hs
  rcases le_total 0 s.im with him | him
  · exact h s him hs
  · have hsb : s ∈ Metric.ball (1 : ℂ) r := by rw [Metric.mem_ball, dist_eq_norm, hs]; exact hρr
    have h1 := h (conj s) (by rw [conj_im]; linarith) (by rw [← map_one (starRingEnd ℂ), ← map_sub, norm_conj]; exact hs)
    rwa [conj_of_real hF hreal hsb, norm_conj] at h1

/-- Expansions in `μ^{−4}` on upper half annuli extend to the disk. -/
theorem exists_coeff_extension {F : ℝ → ℂ → ℂ} {a : ℕ → ℂ → ℂ} {r : ℝ} (hF : ∀ μ : ℝ, 0 < μ → DifferentiableOn ℂ (F μ) (Metric.ball 1 r)) (hreal : ∀ μ x : ℝ, 0 < μ → |x - 1| < r → (F μ x).im = 0)
    (hb : ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ n : ℕ, ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, 0 ≤ t.im → ρ₀ ≤ ‖t - 1‖ → ‖t - 1‖ < r →
      ‖F μ t - ∑ s ∈ Finset.range n, a s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n)) :
    ∃ g : ℕ → ℂ → ℂ, (∀ s, DifferentiableOn ℂ (g s) (Metric.ball 1 r) ∧ (∀ x : ℝ, |x - 1| < r → (g s x).im = 0) ∧ ∀ t : ℂ, 0 ≤ t.im → t ≠ 1 → ‖t - 1‖ < r → g s t = a s t) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ n : ℕ, ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, ‖t - 1‖ ≤ ρ →
        ‖F μ t - ∑ s ∈ Finset.range n, g s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)‖ ≤ C / (μ ^ 2) ^ (2 * n) := by
  -- the difference with holomorphic coefficients
  have D {g : ℕ → ℂ → ℂ} {n : ℕ} (hg : ∀ s < n, DifferentiableOn ℂ (g s) (Metric.ball 1 r) ∧ (∀ x : ℝ, |x - 1| < r → (g s x).im = 0) ∧ ∀ t : ℂ, 0 ≤ t.im → t ≠ 1 → ‖t - 1‖ < r → g s t = a s t)
      {μ : ℝ} (hμ : 0 < μ) : DifferentiableOn ℂ (fun t => F μ t - ∑ s ∈ Finset.range n, g s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) (Metric.ball 1 r) ∧
      ∀ x : ℝ, |x - 1| < r → (F μ x - ∑ s ∈ Finset.range n, g s x / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)).im = 0 := by
    refine ⟨(hF μ hμ).sub (DifferentiableOn.fun_sum fun s hs => (hg s (Finset.mem_range.1 hs)).1.div_const _), fun x hx => ?_⟩
    rw [sub_im, hreal μ x hμ hx, im_sum, Finset.sum_eq_zero fun s hs => ?_, sub_zero]
    rw [← ofReal_pow, div_ofReal_im, (hg s (Finset.mem_range.1 hs)).2.1 x hx, zero_div]
  have key : ∀ n : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 1 r) ∧ (∀ x : ℝ, |x - 1| < r → (g x).im = 0) ∧ ∀ t : ℂ, 0 ≤ t.im → t ≠ 1 → ‖t - 1‖ < r → g t = a n t := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases le_or_gt r 0 with hr | hr
      · refine ⟨0, by rw [Metric.ball_eq_empty.2 hr]; exact differentiableOn_empty, fun x hx => absurd (hx.trans_le hr) (not_lt.2 (abs_nonneg _)), fun t _ _ ht => absurd (ht.trans_le hr) (not_lt.2 (norm_nonneg _))⟩
      choose! g hg using ih
      -- `H(μ, t) = μ^{4n}(F − ∑_{s<n})`
      set H : ℝ → ℂ → ℂ := fun μ t => ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n) * (F μ t - ∑ s ∈ Finset.range n, g s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) with hH
      have hHd (μ : ℝ) (hμ : 0 < μ) : DifferentiableOn ℂ (H μ) (Metric.ball 1 r) := (D hg hμ).1.const_mul _
      have hHr (μ : ℝ) (hμ : 0 < μ) (x : ℝ) (hx : |x - 1| < r) : (H μ x).im = 0 := by
        simp only [hH]; rw [← ofReal_pow, im_ofReal_mul, (D hg hμ).2 x hx, mul_zero]
      have hann (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℂ, 0 ≤ t.im → ρ₀ ≤ ‖t - 1‖ → ‖t - 1‖ < r → ‖H μ t - a n t‖ ≤ C / μ ^ 2 := by
        obtain ⟨C, u₀, hC, hu₀, h⟩ := hb ρ₀ hρ₀ (n + 1)
        refine ⟨C, u₀, hC, hu₀, fun μ hμ hu t him h1 h2 => ?_⟩
        have h1u : 1 ≤ μ ^ 2 := hu₀.trans hu
        have hu0 : 0 < μ ^ 2 := by positivity
        have huc : ((μ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0.ne'
        have ht1 : t ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at h1; linarith
        have h3 := h μ hμ hu t him h1 h2
        have e : H μ t - a n t = ((μ ^ 2 : ℝ) : ℂ) ^ (2 * n) * (F μ t - ∑ s ∈ Finset.range (n + 1), a s t / ((μ ^ 2 : ℝ) : ℂ) ^ (2 * s)) := by
          simp only [hH]
          rw [Finset.sum_range_succ, Finset.sum_congr rfl fun s hs => by rw [(hg s (Finset.mem_range.1 hs)).2.2 t him ht1 h2]]
          field_simp; ring
        rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add, ← div_div, mul_div_assoc', mul_div_cancel₀ _ (by positivity : (μ ^ 2) ^ (2 * n) ≠ 0)]
        exact div_le_div_of_nonneg_left hC hu0 (by nlinarith)
      -- uniform Cauchy property
      have hcau (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ ν : ℝ, 0 < μ → 0 < ν → u₀ ≤ μ ^ 2 → μ ≤ ν → ∀ t : ℂ, ‖t - 1‖ ≤ ρ → ‖H ν t - H μ t‖ ≤ C / μ ^ 2 := by
        obtain ⟨C, u₀, hC, hu₀, h⟩ := hann ρ hρ
        refine ⟨2 * C, u₀, by positivity, hu₀, fun μ ν hμ hν hu hμν t ht => ?_⟩
        have hle : μ ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ hμ.le hμν 2
        refine norm_le_of_upper_circle (F := fun t => H ν t - H μ t) hρ hρr ((hHd ν hν).sub (hHd μ hμ)) (fun x hx => by rw [sub_im, hHr ν hν x hx, hHr μ hμ x hx, sub_zero]) (fun s him hs => ?_) ht
        have k1 := h ν hν (hu.trans hle) s him hs.ge (by rw [hs]; exact hρr)
        have k2 := h μ hμ hu s him hs.ge (by rw [hs]; exact hρr)
        have k3 : C / ν ^ 2 ≤ C / μ ^ 2 := div_le_div_of_nonneg_left hC (by positivity) hle
        have e : H ν s - H μ s = (H ν s - a n s) - (H μ s - a n s) := by ring
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have : 2 * C / μ ^ 2 = C / μ ^ 2 + C / μ ^ 2 := by ring
        linarith
      -- the limit
      have hlim (t : ℂ) (ht : ‖t - 1‖ < r) : ∃ z : ℂ, Tendsto (fun μ => H μ t) atTop (𝓝 z) := by
        obtain ⟨ρ, h1, h2⟩ := exists_between ht
        have hρ : 0 < ρ := (norm_nonneg _).trans_lt h1
        obtain ⟨C, u₀, hC, hu₀, h⟩ := hcau ρ hρ h2
        refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
        obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M : ℝ, 0 < M ∧ u₀ ≤ M ^ 2 ∧ 2 * (C / M ^ 2) < ε := by
          have h3 : Tendsto (fun M : ℝ => 2 * (C / M ^ 2)) atTop (𝓝 (2 * 0)) := (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).const_mul 2
          rw [mul_zero] at h3
          obtain ⟨M, a1, a2, a3⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop (α := ℝ) two_ne_zero).eventually_ge_atTop u₀).and (h3.eventually_lt_const hε))).exists
          exact ⟨M, a1, a2, a3⟩
        refine ⟨(fun μ => H μ t) '' Ici M, image_mem_map (Ici_mem_atTop M), ?_⟩
        rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩
        have k1 := h M μ hM1 (hM1.trans_le hμ) hM2 hμ t h1.le
        have k2 := h M ν hM1 (hM1.trans_le hν) hM2 hν t h1.le
        rw [dist_eq_norm, show H μ t - H ν t = (H μ t - H M t) - (H ν t - H M t) by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      choose! G hG using hlim
      have hGloc : TendstoLocallyUniformlyOn H G atTop (Metric.ball 1 r) := by
        rw [Metric.tendstoLocallyUniformlyOn_iff]
        intro ε hε t ht
        rw [Metric.mem_ball, dist_eq_norm] at ht
        obtain ⟨ρ, h1, h2⟩ := exists_between ht
        have hρ : 0 < ρ := (norm_nonneg _).trans_lt h1
        obtain ⟨C, u₀, hC, hu₀, h⟩ := hcau ρ hρ h2
        refine ⟨Metric.ball 1 ρ, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])), ?_⟩
        have h3 : Tendsto (fun M : ℝ => C / M ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
        filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop (α := ℝ) two_ne_zero).eventually_ge_atTop u₀, h3.eventually_lt_const hε] with μ a1 a2 a3 s hs
        rw [Metric.mem_ball, dist_eq_norm] at hs
        rw [dist_eq_norm]
        refine lt_of_le_of_lt (le_of_tendsto ((hG s (hs.trans h2)).sub_const (H μ s)).norm ?_) a3
        filter_upwards [eventually_ge_atTop μ] with ν hν
        exact h μ ν a1 (a1.trans_le hν) a2 hν s hs.le
      refine ⟨G, hGloc.differentiableOn ((eventually_gt_atTop 0).mono fun μ hμ => hHd μ hμ) Metric.isOpen_ball, fun x hx => ?_, fun t him ht1 ht => ?_⟩
      · have hx' : ‖(x : ℂ) - 1‖ < r := by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]; exact hx
        refine tendsto_nhds_unique ((continuous_im.tendsto _).comp (hG x hx')) (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with μ hμ using (hHr μ hμ x hx).symm
      · have hpos : 0 < ‖t - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 ht1)
        obtain ⟨C, u₀, hC, hu₀, h⟩ := hann _ hpos
        refine tendsto_nhds_unique (hG t ht) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) two_ne_zero) : Tendsto (fun μ : ℝ => C / μ ^ 2) atTop (𝓝 0))
        filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop (α := ℝ) two_ne_zero).eventually_ge_atTop u₀] with μ a1 a2
        exact h μ a1 a2 t him le_rfl ht
  choose g hg using key
  refine ⟨g, hg, fun ρ hρ hρr n => ?_⟩
  obtain ⟨C, u₀, hC, hu₀, h⟩ := hb ρ hρ n
  refine ⟨C, u₀, hC, hu₀, fun μ hμ hu t ht => ?_⟩
  obtain ⟨d1, d2⟩ := D (g := g) (n := n) (fun s _ => hg s) hμ
  refine norm_le_of_upper_circle hρ hρr d1 d2 (fun s him hs => ?_) ht
  have hs1 : s ≠ 1 := fun h0 => by rw [h0, sub_self, norm_zero] at hs; linarith
  have := h μ hμ hu s him hs.ge (by rw [hs]; exact hρr)
  rwa [Finset.sum_congr rfl fun j _ => by rw [← (hg j).2.2 s him hs1 (by rw [hs]; exact hρr)]] at this

end Azurite.DLMF
