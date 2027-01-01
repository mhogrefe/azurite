/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Large

@[expose] public section

/-!
# DLMF 12.11.4–12.11.8

`dlmf_12_11_4` (with 12.11.5, 12.11.6) and `dlmf_12_11_7` (with 12.11.8). `u_{a,s}`, `u′_{a,s}` are the `s`th real zeros of `U(a, x)`, `U′(a, x)` in descending order (`IsNthZeroDesc`), `a = −½μ²`.
-/

open Filter Topology Set
open scoped Real ContDiff

namespace Azurite.DLMF

/-- **DLMF 12.11.4–12.11.6**: there are functions `p_k(ζ)`, `C^∞` near `ζ = 0`, `p₀ = t(ζ)`, `p₁` as in 12.11.6, such that for every `s ≥ 1`, `n ≥ 1`
`u_{a,s} = √2μ(∑_{k<n}p_k(α)/μ^{4k} + O(μ^{−4n}))`, `α = μ^{−4/3}a_s`, `μ → ∞`. -/
theorem dlmf_12_11_4 : ∃ p : ℕ → ℝ → ℝ, (∀ k, ContDiffAt ℝ ∞ (p k) 0) ∧ p 0 =ᶠ[𝓝 0] pcft ∧ (∀ᶠ z in 𝓝[≠] (0 : ℝ), p 1 z = pczP1 z) ∧ ∀ s, 1 ≤ s →
    (∀ᶠ μ : ℝ in atTop, ∃! u, IsNthZeroDesc (pcfUr (-(1 / 2 * μ ^ 2))) s u) ∧ ∀ n, 1 ≤ n → ∃ C : ℝ, ∀ᶠ μ : ℝ in atTop, ∀ u, IsNthZeroDesc (pcfUr (-(1 / 2 * μ ^ 2))) s u →
      |u / (√2 * μ) - ∑ k ∈ Finset.range n, p k (airyZeroA s / μ ^ (4 / 3 : ℝ)) / μ ^ (4 * k)| ≤ C / μ ^ (4 * n) := by
  obtain ⟨hts, hti⟩ := contDiffAt_pcft
  have hcomp {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 1) : ContDiffAt ℝ ∞ (fun z => f (pcft z)) 0 := by
    have : ContDiffAt ℝ ∞ f (pcft 0) := by rw [pcft_zero]; exact hf
    exact this.comp (0 : ℝ) hts
  obtain ⟨P, hP, hP0, hP1, hPn⟩ := zero_revert 0 1 (a := fun s z => pcfAs' s (pcft z)) (b := fun s z => pcfBs' s (pcft z)) (z := fun _ => 1) (o := fun _ => 1) (G := pcft)
    (fun s => hcomp (contDiffAt_pcf_coeff s).1) (fun s => hcomp (contDiffAt_pcf_coeff s).2.1) hts (pcf_coeff_zero _).1 contDiff_const contDiff_const (fun x _ => by simp)
  have hθ₀ : pcfBs' 0 (pcft 0) = pcfBs' 0 1 := by rw [pcft_zero]
  refine ⟨P, hP, hP0, ?_, fun s hs => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hP1, nhdsWithin_le_nhds deriv_pcft, nhdsWithin_le_nhds hti, self_mem_nhdsWithin] with z h1 h2 h3 hz
    have ht : pcft z ≠ 1 := fun h => hz (by show z = 0; rw [← h3.1, h, pcfζ_one])
    rw [h1, h2 hz, (pcf_coeff_zero _).1, pcfBs', pcfAtOne_ne ht]
    have := pczP1_eq (by linarith [h3.2] : -1 < pcft z) ht
    rw [h3.1] at this; rw [← this]; ring
  obtain ⟨w, hw, hwe⟩ := pcfU_zero_window hs
  refine ⟨hwe.mono fun μ h => ⟨pczX μ (w μ), (h.2.2.2.2.2 _).2 rfl, fun u hu => (h.2.2.2.2.2 u).1 hu⟩, fun n hn => ?_⟩
  set a := airyZeroA s with ha
  obtain ⟨hR0, r₀, hr₀, hR⟩ := airy_ratio_A hs
  have h00 : Airy.Ai a = 0 := (airyA_facts hs).1
  set δ : ℝ → ℝ := fun μ => w μ - a with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by have := hw.sub_const a; rwa [sub_self] at this
  have m0 : Tendsto (fun μ : ℝ => (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 0) := (tendsto_rpow_atTop (by norm_num)).inv_tendsto_atTop
  have m4 (j : ℕ) (hj : 1 ≤ j) : Tendsto (fun μ : ℝ => (μ ^ (4 * j))⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop (by omega)).inv_tendsto_atTop
  -- the zero equation
  have heq (N : ℕ) : ∃ C : ℝ, ∀ᶠ μ in atTop, ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * N) ∧ |ρ₂| ≤ C / μ ^ (4 * N) ∧
      Airy.Ai (a + δ μ) * (∑ s ∈ Finset.range N, pcfAs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (a + δ μ) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range N, pcfBs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0 := by
    obtain ⟨C, u₀, h⟩ := dlmf_12_10_35_37 (δ := 1) one_pos N
    refine ⟨C, ?_⟩
    filter_upwards [hwe, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop u₀] with μ ⟨hμ, _, h2, h3, h4, _⟩ hu
    obtain ⟨ρ₁, ρ₂, b1, b2, b3, -⟩ := h μ hμ hu (pcft (w μ / μ ^ (4 / 3 : ℝ))) (by linarith)
    refine ⟨ρ₁, ρ₂, b1, b2, ?_⟩
    rw [pczX, b3, h2, mul_div_cancel₀ _ (mu_pow hμ).1.ne'] at h4
    have hφ := pcfφ_pos (by linarith : -1 < pcft (w μ / μ ^ (4 / 3 : ℝ)))
    have hg := pcfg_pos hμ
    rw [show a + δ μ = w μ by simp only [hδ]; ring]
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  -- `θ = δμ^{8/3} → −B₀(0)`
  have hζ0 : Tendsto (fun μ : ℝ => pcft (w μ / μ ^ (4 / 3 : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun μ : ℝ => w μ / μ ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hw.mul m0
    have h2 := hts.continuousAt.tendsto.comp h1
    rwa [pcft_zero] at h2
  have hAiDne : ∀ᶠ μ in atTop, |δ μ| < r₀ := hδ0.abs.eventually (gt_mem_nhds (by simpa using hr₀))
  have hθ : Tendsto (fun μ => δ μ / ((μ ^ (4 / 3 : ℝ)) ^ 2)⁻¹) atTop (𝓝 (-pcfBs' 0 1)) := by
    obtain ⟨C, hC⟩ := heq 1
    have hex (μ : ℝ) : ∃ ρ₁ ρ₂ : ℝ, (∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
      Airy.Ai (a + δ μ) * (∑ s ∈ Finset.range 1, pcfAs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (a + δ μ) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfBs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0) → |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
      Airy.Ai (a + δ μ) * (∑ s ∈ Finset.range 1, pcfAs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (a + δ μ) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfBs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0 := by
      by_cases h : ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
        Airy.Ai (a + δ μ) * (∑ s ∈ Finset.range 1, pcfAs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (a + δ μ) / μ ^ (8 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfBs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0
      · obtain ⟨ρ₁, ρ₂, h⟩ := h; exact ⟨ρ₁, ρ₂, fun _ => h⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose ρ₁ ρ₂ hρ using hex
    have hρe := hC.mono fun μ h => hρ μ h
    have hC0 : Tendsto (fun μ : ℝ => C / μ ^ (4 * 1)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using (m4 1 le_rfl).const_mul C
    have l1 : Tendsto ρ₁ atTop (𝓝 0) := squeeze_zero_norm' (hρe.mono fun μ h => h.1) hC0
    have l2 : Tendsto ρ₂ atTop (𝓝 0) := squeeze_zero_norm' (hρe.mono fun μ h => h.2.1) hC0
    have lA := l1.const_add 1
    have lB := (((contDiffAt_pcf_coeff 0).2.1.continuousAt.tendsto.comp hζ0).add l2).neg
    rw [add_zero] at lA lB
    have lV := lB.div lA one_ne_zero
    have := tendsto_div_of_small (e := fun μ => ((μ ^ (4 / 3 : ℝ)) ^ 2)⁻¹) one_ne_zero hR0 (by rw [add_zero, (airyA_facts hs).1, zero_div]) hδ0 lV
      ((eventually_gt_atTop 0).mono fun μ hμ => (by have := (mu_pow hμ).1; positivity)) (by
        filter_upwards [hρe, hAiDne, lA.eventually_ne one_ne_zero, eventually_gt_atTop 0] with μ h1 h2 h3 hμ
        obtain ⟨g1, g2, -⟩ := mu_pow hμ
        have h4 := h1.2.2
        rw [Finset.sum_range_one, Finset.sum_range_one, mul_zero, pow_zero, div_one, div_one, (pcf_coeff_zero _).1, g2] at h4
        have h5 := (hR (δ μ) h2).1
        simp only [Pi.div_apply, Function.comp_apply]
        rw [div_eq_iff h5]
        field_simp
        field_simp at h4
        linear_combination h4)
    simpa using this
  -- the expansion
  obtain ⟨C₁, h1⟩ := heq n
  set M := 2 * (|pcfBs' 0 1| + 1) + |C₁| with hM
  obtain ⟨C, hC⟩ := hPn n hn M (by rw [hM]; have := abs_nonneg (pcfBs' 0 1); have := abs_nonneg C₁; linarith)
  refine ⟨C, ?_⟩
  have lim : Tendsto (fun μ : ℝ => ((a * (μ ^ (4 / 3 : ℝ))⁻¹, (μ ^ (4 * 1))⁻¹), δ μ / ((μ ^ (4 / 3 : ℝ)) ^ 2)⁻¹)) atTop (𝓝 ((0, 0), -pcfBs' 0 (pcft 0))) := by
    rw [hθ₀]
    have := m0.const_mul a
    rw [mul_zero] at this
    exact (this.prodMk_nhds (m4 1 le_rfl)).prodMk_nhds hθ
  filter_upwards [lim.eventually hC, h1, hwe, hAiDne, hθ.abs.eventually (gt_mem_nhds (by rw [abs_neg]; linarith : |(-pcfBs' 0 1)| < |pcfBs' 0 1| + 1))] with μ k1 k2 k3 k4 k5 u hu
  obtain ⟨hμ, -, k6, k7, -, k8⟩ := k3
  obtain ⟨g1, g2, g3⟩ := mu_pow hμ
  obtain ⟨ρ₁, ρ₂, b1, b2, b3⟩ := k2
  set m := μ ^ (4 / 3 : ℝ) with hm
  set θ := δ μ / (m ^ 2)⁻¹ with hθd
  have hW : (μ ^ (4 * 1))⁻¹ = (m⁻¹) ^ 3 := by rw [g3, inv_pow]
  have hWn (j : ℕ) : |(μ ^ (4 * 1))⁻¹| ^ j = 1 / μ ^ (4 * j) := by rw [abs_of_pos (by positivity), inv_pow, one_div, ← pow_mul, mul_one]
  have hδθ : δ μ = (m⁻¹) ^ 2 * θ := by rw [hθd]; field_simp
  have hZ : a * m⁻¹ + (μ ^ (4 * 1))⁻¹ * 1 * θ = w μ / m := by
    rw [hW, show w μ = a + δ μ by simp only [hδ]; ring, hδθ]; ring
  have hθM : 2 * |θ| ≤ M := by rw [hM]; have := abs_nonneg C₁; linarith
  have hC₁M : |C₁| ≤ M := by rw [hM]; have := abs_nonneg (pcfBs' 0 1); linarith
  have hsub {τ : ℝ} (hτ : τ ∈ uIcc 0 θ) : |τ| ≤ |θ| ∧ |(m⁻¹) ^ 2 * τ| < r₀ := by
    have h2 : |τ| ≤ |θ| := by simpa using abs_sub_left_of_mem_uIcc hτ
    refine ⟨h2, lt_of_le_of_lt ?_ k4⟩
    rw [hδθ, abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have key := k1 (fun τ => m ^ 2 * (Airy.Ai (a + (m⁻¹) ^ 2 * τ) / Airy.AiD (a + (m⁻¹) ^ 2 * τ))) (∑ s ∈ Finset.range n, pcfAs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₁)
    (∑ s ∈ Finset.range n, pcfBs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₂) (by simp [h00]) (fun τ hτ => ?_) ?_ ?_ ?_
  · have hu' := (k8 u).1 hu
    have e : u / (√2 * μ) = pcft (w μ / m) := by rw [hu', pczX, ← hm]; field_simp
    simp only [hZ] at key
    rw [hWn] at key
    rw [e]
    have hsum : ∑ j ∈ Finset.range n, P j (a * m⁻¹) * ((μ ^ (4 * 1))⁻¹) ^ j = ∑ k ∈ Finset.range n, P k (a / m) / μ ^ (4 * k) :=
      Finset.sum_congr rfl fun j _ => by rw [← div_eq_mul_inv a m, inv_pow, ← pow_mul, mul_one, ← div_eq_mul_inv]
    rw [hsum] at key
    exact key.trans_eq (by ring)
  · obtain ⟨c1, c2⟩ := hsub hτ
    obtain ⟨d1, d2, d3⟩ := hR _ c2
    constructor
    · rw [abs_mul, abs_of_pos (by positivity : 0 < m ^ 2)]
      calc _ ≤ m ^ 2 * (2 * |(m⁻¹) ^ 2 * τ|) := mul_le_mul_of_nonneg_left d2 (by positivity)
        _ = 2 * |τ| := by rw [abs_mul, abs_of_pos (by positivity : 0 < (m⁻¹) ^ 2)]; field_simp
        _ ≤ M := by linarith
    · have h3 := (HasDerivAt.comp (h₂ := fun d => Airy.Ai (a + d) / Airy.AiD (a + d)) τ d3 ((hasDerivAt_id τ).const_mul ((m⁻¹) ^ 2))).const_mul (m ^ 2)
      refine h3.congr_deriv ?_
      simp only [hW]
      generalize Airy.Ai (a + (m⁻¹) ^ 2 * τ) / Airy.AiD (a + (m⁻¹) ^ 2 * τ) = q
      field_simp; ring
  · simp only [hZ]
    rw [hWn]
    have e : ∑ s ∈ Finset.range n, pcfAs' s (pcft (w μ / m)) * ((μ ^ (4 * 1))⁻¹ * 1) ^ s = ∑ s ∈ Finset.range n, pcfAs' s (pcft (w μ / m)) / μ ^ (4 * s) :=
      Finset.sum_congr rfl fun j _ => by rw [mul_one, inv_pow, ← pow_mul, mul_one, ← div_eq_mul_inv]
    rw [e, add_sub_cancel_left]
    refine b1.trans ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_right ((le_abs_self _).trans hC₁M) (by positivity)
  · simp only [hZ]
    rw [hWn]
    have e : ∑ s ∈ Finset.range n, pcfBs' s (pcft (w μ / m)) * ((μ ^ (4 * 1))⁻¹ * 1) ^ s = ∑ s ∈ Finset.range n, pcfBs' s (pcft (w μ / m)) / μ ^ (4 * s) :=
      Finset.sum_congr rfl fun j _ => by rw [mul_one, inv_pow, ← pow_mul, mul_one, ← div_eq_mul_inv]
    rw [e, add_sub_cancel_left]
    refine b2.trans ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_right ((le_abs_self _).trans hC₁M) (by positivity)
  · rw [← hδθ]
    have h5 := (hR (δ μ) k4).1
    rw [g2] at b3
    generalize ∑ s ∈ Finset.range n, pcfAs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₁ = A at b3 ⊢
    generalize ∑ s ∈ Finset.range n, pcfBs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₂ = B at b3 ⊢
    generalize Airy.Ai (a + δ μ) = X at b3 ⊢
    generalize Airy.AiD (a + δ μ) = Y at b3 h5 ⊢
    field_simp at b3 ⊢
    linear_combination b3

/-- **DLMF 12.11.7, 12.11.8**: there are functions `q_k(ζ)` with `ζ^{2k}q_k(ζ)` `C^∞` near `ζ = 0`, `q₀ = t(ζ)`, such that for every `s ≥ 1`, `n ≥ 1`
`u′_{a,s} = √2μ(∑_{k<n}q_k(β)/μ^{4k} + O(μ^{−4n/3}))`, `β = μ^{−4/3}a′_s`, `μ → ∞`. Since `β → 0` and `q_k` may have a pole of order `2k` at `0`, the terms are of the order `μ^{−4k/3}`.
In addition `q₁ = −φ²C₀/ζ`. -/
theorem dlmf_12_11_7 : ∃ q : ℕ → ℝ → ℝ, (∀ k, ∃ Q : ℝ → ℝ, ContDiffAt ℝ ∞ Q 0 ∧ ∀ z, z ≠ 0 → q k z = Q z / z ^ (2 * k)) ∧ q 0 =ᶠ[𝓝[≠] 0] pcft ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℝ), q 1 z = -(pcfφ (pcft z) ^ 2 * pcfCs' 0 (pcft z) / z)) ∧ ∀ s, 1 ≤ s →
    (∀ᶠ μ : ℝ in atTop, ∃! u, IsNthZeroDesc (pcfUDr (-(1 / 2 * μ ^ 2))) s u) ∧ ∀ n, 1 ≤ n → ∃ C : ℝ, ∀ᶠ μ : ℝ in atTop, ∀ u, IsNthZeroDesc (pcfUDr (-(1 / 2 * μ ^ 2))) s u →
      |u / (√2 * μ) - ∑ k ∈ Finset.range n, q k (airyZeroAD s / μ ^ (4 / 3 : ℝ)) / μ ^ (4 * k)| ≤ C / (μ ^ (4 / 3 : ℝ)) ^ n := by
  obtain ⟨hts, hti⟩ := contDiffAt_pcft
  have hcomp {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 1) : ContDiffAt ℝ ∞ (fun z => f (pcft z)) 0 := by
    have : ContDiffAt ℝ ∞ f (pcft 0) := by rw [pcft_zero]; exact hf
    exact this.comp (0 : ℝ) hts
  obtain ⟨P, hP, hP0, hP1, hPn⟩ := zero_revert 1 0 (a := fun s z => pcfDs' s (pcft z)) (b := fun s z => pcfCs' s (pcft z)) (z := fun x => x) (o := fun x => x ^ 2) (G := pcft)
    (fun s => hcomp (contDiffAt_pcf_coeff s).2.2.2) (fun s => hcomp (contDiffAt_pcf_coeff s).2.2.1) hts (pcf_coeff_zero _).2 contDiff_id (contDiff_id.pow 2)
    (fun x hx => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx)
  have hθ₀ : pcfCs' 0 (pcft 0) = pcfCs' 0 1 := by rw [pcft_zero]
  refine ⟨fun k z => P k z / z ^ (2 * k), fun k => ⟨P k, hP k, fun z _ => rfl⟩, ?_, ?_, fun s hs => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hP0] with z h1; simpa using h1
  · filter_upwards [nhdsWithin_le_nhds hP1, nhdsWithin_le_nhds deriv_pcft, self_mem_nhdsWithin] with z h1 h2 hz
    have hz0 : z ≠ 0 := hz
    rw [h1, h2 hz0, (pcf_coeff_zero _).2]; field_simp; ring
  obtain ⟨w, hw, hwe⟩ := pcfUD_zero_window hs
  refine ⟨hwe.mono fun μ h => ⟨pczX μ (w μ), (h.2.2.2.2.2 _).2 rfl, fun u hu => (h.2.2.2.2.2 u).1 hu⟩, fun n hn => ?_⟩
  obtain ⟨h00, hbneg, hAine⟩ := airyAD_facts hs
  obtain ⟨hR0, r₀, hr₀, hR⟩ := airy_ratio_AD hs
  set b := airyZeroAD s with hb
  have hb0 : b ≠ 0 := hbneg.ne
  set δ : ℝ → ℝ := fun μ => w μ - b with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by have := hw.sub_const b; rwa [sub_self] at this
  have m0 : Tendsto (fun μ : ℝ => (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 0) := (tendsto_rpow_atTop (by norm_num)).inv_tendsto_atTop
  have m4 (j : ℕ) (hj : 1 ≤ j) : Tendsto (fun μ : ℝ => (μ ^ (4 * j))⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop (by omega)).inv_tendsto_atTop
  have hz0 : Tendsto (fun μ : ℝ => w μ / μ ^ (4 / 3 : ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hw.mul m0
  -- the zero equation
  have heq (N : ℕ) : ∃ C : ℝ, ∀ᶠ μ in atTop, ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * N) ∧ |ρ₂| ≤ C / μ ^ (4 * N) ∧
      Airy.Ai (b + δ μ) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range N, pcfCs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (b + δ μ) * (∑ s ∈ Finset.range N, pcfDs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0 := by
    obtain ⟨C, u₀, h⟩ := dlmf_12_10_36_38 (δ := 1) one_pos N
    refine ⟨|C| * 2, ?_⟩
    filter_upwards [hwe, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop u₀, hz0.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))] with μ ⟨hμ, _, h2, h3, h4, _⟩ hu h5
    obtain ⟨ρ₁, ρ₂, b1, b2, b3, -⟩ := h μ hμ hu (pcft (w μ / μ ^ (4 / 3 : ℝ))) (by linarith)
    rw [h2] at b1
    have h6 : √(abs (w μ / μ ^ (4 / 3 : ℝ))) ≤ 1 := by rw [Real.sqrt_le_one]; exact h5.le
    refine ⟨ρ₁, ρ₂, b1.trans (div_le_div_of_nonneg_right ?_ (by positivity)), b2.trans (div_le_div_of_nonneg_right (by linarith [le_abs_self C, abs_nonneg C]) (by positivity)), ?_⟩
    · exact mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
    rw [pczX, b3, h2, mul_div_cancel₀ _ (mu_pow hμ).1.ne'] at h4
    have hφ := pcfφ_pos (by linarith : -1 < pcft (w μ / μ ^ (4 / 3 : ℝ)))
    have hg := pcfg_pos hμ
    rw [show b + δ μ = w μ by simp only [hδ]; ring]
    exact (mul_eq_zero.1 h4).resolve_left (by positivity)
  -- `θ = bδμ^{4/3} → −C₀(0)`
  have hζ0 : Tendsto (fun μ : ℝ => pcft (w μ / μ ^ (4 / 3 : ℝ))) atTop (𝓝 1) := by
    have h2 := hts.continuousAt.tendsto.comp hz0
    rwa [pcft_zero] at h2
  have hAine' : ∀ᶠ μ in atTop, |δ μ| < r₀ := hδ0.abs.eventually (gt_mem_nhds (by simpa using hr₀))
  have hθ : Tendsto (fun μ => b * (δ μ / (μ ^ (4 / 3 : ℝ))⁻¹)) atTop (𝓝 (-pcfCs' 0 1)) := by
    obtain ⟨C, hC⟩ := heq 1
    have hex (μ : ℝ) : ∃ ρ₁ ρ₂ : ℝ, (∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
      Airy.Ai (b + δ μ) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfCs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (b + δ μ) * (∑ s ∈ Finset.range 1, pcfDs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0) → |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
      Airy.Ai (b + δ μ) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfCs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (b + δ μ) * (∑ s ∈ Finset.range 1, pcfDs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0 := by
      by_cases h : ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * 1) ∧ |ρ₂| ≤ C / μ ^ (4 * 1) ∧
        Airy.Ai (b + δ μ) / μ ^ (4 / 3 : ℝ) * (∑ s ∈ Finset.range 1, pcfCs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₁) +
        Airy.AiD (b + δ μ) * (∑ s ∈ Finset.range 1, pcfDs' s (pcft (w μ / μ ^ (4 / 3 : ℝ))) / μ ^ (4 * s) + ρ₂) = 0
      · obtain ⟨ρ₁, ρ₂, h⟩ := h; exact ⟨ρ₁, ρ₂, fun _ => h⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose ρ₁ ρ₂ hρ using hex
    have hρe := hC.mono fun μ h => hρ μ h
    have hC0 : Tendsto (fun μ : ℝ => C / μ ^ (4 * 1)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using (m4 1 le_rfl).const_mul C
    have l1 : Tendsto ρ₁ atTop (𝓝 0) := squeeze_zero_norm' (hρe.mono fun μ h => h.1) hC0
    have l2 : Tendsto ρ₂ atTop (𝓝 0) := squeeze_zero_norm' (hρe.mono fun μ h => h.2.1) hC0
    have lA := l2.const_add 1
    have lB := (((contDiffAt_pcf_coeff 0).2.2.1.continuousAt.tendsto.comp hζ0).add l1).neg
    rw [add_zero] at lA lB
    have lV := lB.div lA one_ne_zero
    have := (tendsto_div_of_small (e := fun μ => (μ ^ (4 / 3 : ℝ))⁻¹) hb0 hR0 (by rw [add_zero, h00, zero_div]) hδ0 lV
      ((eventually_gt_atTop 0).mono fun μ hμ => (by have := (mu_pow hμ).1; positivity)) (by
        filter_upwards [hρe, hAine', lA.eventually_ne one_ne_zero, eventually_gt_atTop 0] with μ h1 h2 h3 hμ
        obtain ⟨g1, g2, -⟩ := mu_pow hμ
        have h4 := h1.2.2
        rw [Finset.sum_range_one, Finset.sum_range_one, mul_zero, pow_zero, div_one, div_one, (pcf_coeff_zero _).2] at h4
        have h5 := (hR (δ μ) h2).1
        simp only [Pi.div_apply, Function.comp_apply]
        rw [div_eq_iff h5]
        field_simp
        field_simp at h4
        linear_combination h4)).const_mul b
    rwa [div_one, mul_div_cancel₀ _ hb0] at this
  -- the expansion
  obtain ⟨C₁, h1⟩ := heq n
  have hb2n : 0 < (b ^ 2) ^ n := by positivity
  set M := 2 * (|pcfCs' 0 1| + 1) + |C₁| * (b ^ 2) ^ n with hM
  have hM1 : 0 ≤ |C₁| * (b ^ 2) ^ n := by positivity
  obtain ⟨C, hC⟩ := hPn n hn M (by rw [hM]; have := abs_nonneg (pcfCs' 0 1); linarith)
  refine ⟨C / (b ^ 2) ^ n, ?_⟩
  have lim : Tendsto (fun μ : ℝ => ((b * (μ ^ (4 / 3 : ℝ))⁻¹, (b ^ 2)⁻¹ * (μ ^ (4 / 3 : ℝ))⁻¹), b * (δ μ / (μ ^ (4 / 3 : ℝ))⁻¹))) atTop (𝓝 ((0, 0), -pcfCs' 0 (pcft 0))) := by
    rw [hθ₀]
    have e1 := m0.const_mul b
    have e2 := m0.const_mul (b ^ 2)⁻¹
    rw [mul_zero] at e1 e2
    exact (e1.prodMk_nhds e2).prodMk_nhds hθ
  filter_upwards [lim.eventually hC, h1, hwe, hAine', hθ.abs.eventually (gt_mem_nhds (by rw [abs_neg]; linarith : |(-pcfCs' 0 1)| < |pcfCs' 0 1| + 1)), eventually_ge_atTop 1] with μ k1 k2 k3 k4 k5 hμ1 u hu
  obtain ⟨hμ, -, k6, k7, -, k8⟩ := k3
  obtain ⟨g1, g2, g3⟩ := mu_pow hμ
  have hm1 : 1 ≤ μ ^ (4 / 3 : ℝ) := Real.one_le_rpow hμ1 (by norm_num)
  obtain ⟨ρ₁, ρ₂, b1, b2, b3⟩ := k2
  set m := μ ^ (4 / 3 : ℝ) with hm
  set θ := b * (δ μ / m⁻¹) with hθd
  have hWn (j : ℕ) : |(b ^ 2)⁻¹ * m⁻¹| ^ j = 1 / ((b ^ 2) ^ j * m ^ j) := by rw [abs_of_pos (by positivity), mul_pow, inv_pow, inv_pow, one_div, mul_inv]
  have hδθ : δ μ = m⁻¹ / b * θ := by rw [hθd]; field_simp
  have hZ : b * m⁻¹ + (b ^ 2)⁻¹ * m⁻¹ * (b * m⁻¹) * θ = w μ / m := by
    rw [show w μ = b + δ μ by simp only [hδ]; ring, hδθ]; field_simp
  have hω (j : ℕ) : ((b ^ 2)⁻¹ * m⁻¹ * (b * m⁻¹) ^ 2) ^ j = 1 / μ ^ (4 * j) := by
    rw [g3, show (b ^ 2)⁻¹ * m⁻¹ * (b * m⁻¹) ^ 2 = (m⁻¹) ^ 3 by field_simp, ← pow_mul, inv_pow, one_div]
  have hθM : 2 * |θ| ≤ M := by rw [hM]; linarith
  have hC₁M : |C₁| / μ ^ (4 * n) ≤ M * (1 / ((b ^ 2) ^ n * m ^ n)) := by
    have h2 : m ^ n ≤ μ ^ (4 * n) := by rw [g3]; exact pow_le_pow_right₀ hm1 (by omega)
    have h3 : |C₁| / μ ^ (4 * n) ≤ |C₁| / m ^ n := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2
    refine h3.trans ?_
    rw [show |C₁| / m ^ n = |C₁| * (b ^ 2) ^ n * (1 / ((b ^ 2) ^ n * m ^ n)) by field_simp]
    exact mul_le_mul_of_nonneg_right (by rw [hM]; have := abs_nonneg (pcfCs' 0 1); linarith) (by positivity)
  have hsub {τ : ℝ} (hτ : τ ∈ uIcc 0 θ) : |τ| ≤ |θ| ∧ |m⁻¹ / b * τ| < r₀ := by
    have h2 : |τ| ≤ |θ| := by simpa using abs_sub_left_of_mem_uIcc hτ
    refine ⟨h2, lt_of_le_of_lt ?_ k4⟩
    rw [hδθ, abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have key := k1 (fun τ => m * (Airy.AiD (b + m⁻¹ / b * τ) / Airy.Ai (b + m⁻¹ / b * τ))) (∑ s ∈ Finset.range n, pcfDs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₂)
    (∑ s ∈ Finset.range n, pcfCs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₁) (by simp [h00]) (fun τ hτ => ?_) ?_ ?_ ?_
  · have hu' := (k8 u).1 hu
    have e : u / (√2 * μ) = pcft (w μ / m) := by rw [hu', pczX, ← hm]; field_simp
    simp only [hZ] at key
    rw [hWn] at key
    rw [e]
    have hsum : ∑ j ∈ Finset.range n, P j (b * m⁻¹) * ((b ^ 2)⁻¹ * m⁻¹) ^ j = ∑ k ∈ Finset.range n, P k (b / m) / (b / m) ^ (2 * k) / μ ^ (4 * k) :=
      Finset.sum_congr rfl fun j _ => by
        rw [← div_eq_mul_inv b m, g3, div_div, div_eq_mul_inv (P j (b / m))]
        have h : (b ^ 2)⁻¹ * m⁻¹ = ((b / m) ^ 2 * m ^ 3)⁻¹ := by field_simp
        rw [h, inv_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [hsum] at key
    exact key.trans_eq (by field_simp)
  · obtain ⟨c1, c2⟩ := hsub hτ
    obtain ⟨d1, d2, d3⟩ := hR _ c2
    constructor
    · rw [abs_mul, abs_of_pos g1]
      calc _ ≤ m * (2 * |b| * |m⁻¹ / b * τ|) := mul_le_mul_of_nonneg_left d2 g1.le
        _ = 2 * |τ| := by rw [abs_mul, abs_div, abs_of_pos (inv_pos.2 g1)]; have := abs_pos.2 hb0; field_simp
        _ ≤ M := by linarith
    · have h3 := (HasDerivAt.comp (h₂ := fun d => Airy.AiD (b + d) / Airy.Ai (b + d)) τ d3 ((hasDerivAt_id τ).const_mul (m⁻¹ / b))).const_mul m
      refine h3.congr_deriv ?_
      generalize Airy.AiD (b + m⁻¹ / b * τ) / Airy.Ai (b + m⁻¹ / b * τ) = q
      field_simp; ring
  · simp only [hZ, hω, mul_one_div]
    rw [hWn, add_sub_cancel_left]
    exact b2.trans ((div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans hC₁M)
  · simp only [hZ, hω, mul_one_div]
    rw [hWn, add_sub_cancel_left]
    exact b1.trans ((div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans hC₁M)
  · rw [← hδθ]
    have h5 := (hR (δ μ) k4).1
    generalize ∑ s ∈ Finset.range n, pcfDs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₂ = A at b3 ⊢
    generalize ∑ s ∈ Finset.range n, pcfCs' s (pcft (w μ / m)) / μ ^ (4 * s) + ρ₁ = B at b3 ⊢
    generalize Airy.AiD (b + δ μ) = X at b3 ⊢
    generalize Airy.Ai (b + δ μ) = Y at b3 h5 ⊢
    field_simp at b3 ⊢
    linear_combination b3

end Azurite.DLMF
