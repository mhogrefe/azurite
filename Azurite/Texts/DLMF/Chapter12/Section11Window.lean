/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11ZetaInv
public import Azurite.Texts.DLMF.Chapter12.Section11Count
public import Azurite.Texts.DLMF.Chapter12.Section11
public import Azurite.Texts.DLMF.Chapter9.Section9Real

@[expose] public section

/-!
# DLMF §12.11(iii): the `s`th zeros of `U(−½μ², x)`, `U′(−½μ², x)` and the `s`th zeros of `Ai`, `Ai′`

In the variable `y = μ^{4/3}ζ(t)`, `x = μt√2 = pczX μ y`, `U` and `U′` are positive multiples of functions that tend to `Ai(y)`, `Ai′(y)` uniformly on compact sets (`airy_window`).
Hence (`pcfU_zero_window`, `pcfUD_zero_window`) for large `μ` the `s`th zero in descending order is `pczX μ y` with `y → a_s` (`a′_s`).
-/

open Filter Topology Set
open scoped Real ContDiff

namespace Azurite.DLMF

/-- `x = μ√2t(μ^{−4/3}y)`. -/
noncomputable def pczX (μ y : ℝ) : ℝ := μ * pcft (y / μ ^ (4 / 3 : ℝ)) * √2

/-- Positive multiples of `U`, `U′` close to `Ai`, `Ai′`. -/
theorem airy_window {M η : ℝ} (hη : 0 < η) : ∀ᶠ μ : ℝ in atTop, 0 < μ ∧ (∀ y ∈ Icc M 0, pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))) = y / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (y / μ ^ (4 / 3 : ℝ)) ∧ pcft (y / μ ^ (4 / 3 : ℝ)) ≤ 1 ∧
      ContinuousAt pcft (y / μ ^ (4 / 3 : ℝ))) ∧
    ∃ f D : ℝ → ℝ, (∀ y ∈ Icc M 0, (∃ κ, 0 < κ ∧ pcfUr (-(1 / 2 * μ ^ 2)) (pczX μ y) = κ * f y) ∧ (∃ κ, 0 < κ ∧ pcfUDr (-(1 / 2 * μ ^ 2)) (pczX μ y) = κ * D y)) ∧
      ∀ y ∈ Icc M 0, |f y - Airy.Ai y| < η ∧ |D y - Airy.AiD y| < η := by
  have cAi : Continuous Airy.Ai := continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt
  have cAiD : Continuous Airy.AiD := continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_AiD x).continuousAt
  obtain ⟨A₁, hA₁⟩ := (isCompact_Icc (a := M) (b := 0)).exists_bound_of_continuousOn cAi.continuousOn
  obtain ⟨A₂, hA₂⟩ := (isCompact_Icc (a := M) (b := 0)).exists_bound_of_continuousOn cAiD.continuousOn
  obtain ⟨hts, hti⟩ := contDiffAt_pcft
  have hcont : ∀ᶠ z in 𝓝 (0 : ℝ), ContinuousAt pcft z := ((hts.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ h => h.continuousAt
  obtain ⟨-, hB, hC, -⟩ := contDiffAt_pcf_coeff 0
  have bd {f : ℝ → ℝ} (hf : ContinuousAt f 1) : ∀ᶠ z in 𝓝 (0 : ℝ), |f (pcft z)| ≤ |f 1| + 1 := by
    have h1 : Tendsto (fun z => f (pcft z)) (𝓝 0) (𝓝 (f 1)) := by
      have h2 : Tendsto pcft (𝓝 0) (𝓝 1) := by have := hts.continuousAt.tendsto; rwa [pcft_zero] at this
      exact hf.tendsto.comp h2
    exact (h1.abs.eventually (gt_mem_nhds (by linarith))).mono fun _ h => h.le
  have hζc : ContinuousAt (fun t => √(abs (pcfζ t))) 1 := (contDiffAt_pcfζ.1.continuousAt.abs).sqrt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hti.and hcont).and ((bd hB.continuousAt).and ((bd hC.continuousAt).and (bd hζc))))
  obtain ⟨C₁, u₁, h1⟩ := dlmf_12_10_35_37 (δ := 1) one_pos 1
  obtain ⟨C₂, u₂, h2⟩ := dlmf_12_10_36_38 (δ := 1) one_pos 1
  set B₀ := |pcfBs' 0 1| + 1 with hB₀
  set C₀ := |pcfCs' 0 1| + 1 with hC₀
  set Z₀ := abs (√(abs (pcfζ 1))) + 1 with hZ₀
  -- limits
  have p43 : Tendsto (fun μ : ℝ => (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 0) := (tendsto_rpow_atTop (by norm_num)).inv_tendsto_atTop
  have p83 : Tendsto (fun μ : ℝ => (μ ^ (8 / 3 : ℝ))⁻¹) atTop (𝓝 0) := (tendsto_rpow_atTop (by norm_num)).inv_tendsto_atTop
  have p4 : Tendsto (fun μ : ℝ => (μ ^ (4 * 1))⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop (by norm_num)).inv_tendsto_atTop
  have l1 : Tendsto (fun μ : ℝ => |A₁| * (|C₁| * (μ ^ (4 * 1))⁻¹) + |A₂| * (μ ^ (8 / 3 : ℝ))⁻¹ * (B₀ + |C₁| * (μ ^ (4 * 1))⁻¹)) atTop (𝓝 0) := by
    have := ((p4.const_mul |C₁|).const_mul |A₁|).add ((p83.const_mul |A₂|).mul ((p4.const_mul |C₁|).const_add B₀))
    simpa using this
  have l2 : Tendsto (fun μ : ℝ => |A₁| * (μ ^ (4 / 3 : ℝ))⁻¹ * (C₀ + |C₂| * (1 + Z₀) * (μ ^ (4 * 1))⁻¹) + |A₂| * (|C₂| * (μ ^ (4 * 1))⁻¹)) atTop (𝓝 0) := by
    have := ((p43.const_mul |A₁|).mul ((p4.const_mul (|C₂| * (1 + Z₀))).const_add C₀)).add ((p4.const_mul |C₂|).const_mul |A₂|)
    simpa using this
  have l3 : Tendsto (fun μ : ℝ => |M| * (μ ^ (4 / 3 : ℝ))⁻¹) atTop (𝓝 0) := by simpa using p43.const_mul |M|
  filter_upwards [eventually_gt_atTop 0, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop u₁, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop u₂, l1.eventually (gt_mem_nhds hη), l2.eventually (gt_mem_nhds hη),
    l3.eventually (gt_mem_nhds hr)] with μ hμ k1 k2 k3 k4 k5
  have hm : 0 < μ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  have hm8 : 0 < μ ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  have hz (y : ℝ) (hy : y ∈ Icc M 0) : dist (y / μ ^ (4 / 3 : ℝ)) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_lt k5
    rw [abs_of_nonpos hy.2, abs_of_nonpos (hy.1.trans hy.2)]; linarith [hy.1]
  have hle (y : ℝ) (hy : y ∈ Icc M 0) : pcft (y / μ ^ (4 / 3 : ℝ)) ≤ 1 := by
    obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hball (hz y hy)
    by_contra h0
    have := (pcfζ_gt (not_le.1 h0)).2
    rw [a1] at this
    have h3 : y / μ ^ (4 / 3 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.2 hm.le
    linarith
  refine ⟨hμ, fun y hy => ?_, ?_⟩
  · obtain ⟨⟨⟨a1, a2⟩, a3⟩, -⟩ := hball (hz y hy)
    exact ⟨a1, a2, hle y hy, a3⟩
  have hex1 (y : ℝ) : ∃ ρ₁ ρ₂ : ℝ, y ∈ Icc M 0 → |ρ₁| ≤ C₁ / μ ^ (4 * 1) ∧ |ρ₂| ≤ C₁ / μ ^ (4 * 1) ∧ pcfUr (-(1 / 2 * μ ^ 2)) (pczX μ y) = 2 * √π * μ ^ (1 / 3 : ℝ) * pcfg μ * pcfφ (pcft (y / μ ^ (4 / 3 : ℝ))) *
      (Airy.Ai y * (1 + ρ₁) + Airy.AiD y / μ ^ (8 / 3 : ℝ) * (pcfBs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + ρ₂)) := by
    by_cases hy : y ∈ Icc M 0
    · obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hball (hz y hy)
      obtain ⟨ρ₁, ρ₂, b1, b2, b3, -⟩ := h1 μ hμ k1 (pcft (y / μ ^ (4 / 3 : ℝ))) (by linarith)
      refine ⟨ρ₁, ρ₂, fun _ => ⟨b1, b2, ?_⟩⟩
      rw [pczX, b3, a1, mul_div_cancel₀ _ hm.ne']
      simp [(pcf_coeff_zero _).1]
    · exact ⟨0, 0, fun h => absurd h hy⟩
  have hex2 (y : ℝ) : ∃ ρ₁ ρ₂ : ℝ, y ∈ Icc M 0 → |ρ₁| ≤ C₂ * (1 + √|pcfζ (pcft (y / μ ^ (4 / 3 : ℝ)))|) / μ ^ (4 * 1) ∧ |ρ₂| ≤ C₂ / μ ^ (4 * 1) ∧
      pcfUDr (-(1 / 2 * μ ^ 2)) (pczX μ y) = √(2 * π) * μ ^ (2 / 3 : ℝ) * pcfg μ / pcfφ (pcft (y / μ ^ (4 / 3 : ℝ))) *
      (Airy.Ai y / μ ^ (4 / 3 : ℝ) * (pcfCs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + ρ₁) + Airy.AiD y * (1 + ρ₂)) := by
    by_cases hy : y ∈ Icc M 0
    · obtain ⟨⟨⟨a1, a2⟩, -⟩, -⟩ := hball (hz y hy)
      obtain ⟨ρ₁, ρ₂, b1, b2, b3, -⟩ := h2 μ hμ k2 (pcft (y / μ ^ (4 / 3 : ℝ))) (by linarith)
      refine ⟨ρ₁, ρ₂, fun _ => ⟨b1, b2, ?_⟩⟩
      rw [pczX, b3, a1, mul_div_cancel₀ _ hm.ne']
      simp [(pcf_coeff_zero _).2]
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose ρ₁ ρ₂ e1 using hex1
  choose σ₁ σ₂ e2 using hex2
  have hg := pcfg_pos hμ
  have hw : 0 < μ ^ (4 * 1) := by positivity
  have hle1 (C : ℝ) : C / μ ^ (4 * 1) ≤ |C| * (μ ^ (4 * 1))⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  refine ⟨fun y => Airy.Ai y * (1 + ρ₁ y) + Airy.AiD y / μ ^ (8 / 3 : ℝ) * (pcfBs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + ρ₂ y),
    fun y => Airy.Ai y / μ ^ (4 / 3 : ℝ) * (pcfCs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + σ₁ y) + Airy.AiD y * (1 + σ₂ y), fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨⟨⟨-, a2⟩, -⟩, -⟩ := hball (hz y hy)
    have hφ := pcfφ_pos (by linarith : -1 < pcft (y / μ ^ (4 / 3 : ℝ)))
    exact ⟨⟨_, by positivity, (e1 y hy).2.2⟩, ⟨_, by positivity, (e2 y hy).2.2⟩⟩
  · obtain ⟨-, b1, b2, b3⟩ := hball (hz y hy)
    obtain ⟨c1, c2, -⟩ := e1 y hy
    obtain ⟨c3, c4, -⟩ := e2 y hy
    have n1 : |Airy.Ai y| ≤ |A₁| := (hA₁ y hy).trans (le_abs_self _)
    have n2 : |Airy.AiD y| ≤ |A₂| := (hA₂ y hy).trans (le_abs_self _)
    have c1' := c1.trans (hle1 C₁)
    have c2' := c2.trans (hle1 C₁)
    have c4' := c4.trans (hle1 C₂)
    have c3' : |σ₁ y| ≤ |C₂| * (1 + Z₀) * (μ ^ (4 * 1))⁻¹ := by
      refine c3.trans ((hle1 _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + √|pcfζ (pcft (y / μ ^ (4 / 3 : ℝ)))|)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (√(abs (pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))))))]) (abs_nonneg _)
    constructor
    · refine lt_of_le_of_lt ?_ k3
      rw [show Airy.Ai y * (1 + ρ₁ y) + Airy.AiD y / μ ^ (8 / 3 : ℝ) * (pcfBs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + ρ₂ y) - Airy.Ai y =
        Airy.Ai y * ρ₁ y + Airy.AiD y * (μ ^ (8 / 3 : ℝ))⁻¹ * (pcfBs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + ρ₂ y) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul n1 c1' (abs_nonneg _) (abs_nonneg _)
      · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hm8)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right n2 (by positivity)) ((abs_add_le _ _).trans (add_le_add b1 c2')) (abs_nonneg _) (by positivity)
    · refine lt_of_le_of_lt ?_ k4
      rw [show Airy.Ai y / μ ^ (4 / 3 : ℝ) * (pcfCs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + σ₁ y) + Airy.AiD y * (1 + σ₂ y) - Airy.AiD y =
        Airy.Ai y * (μ ^ (4 / 3 : ℝ))⁻¹ * (pcfCs' 0 (pcft (y / μ ^ (4 / 3 : ℝ))) + σ₁ y) + Airy.AiD y * σ₂ y by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hm)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right n1 (by positivity)) ((abs_add_le _ _).trans (add_le_add b2 c3')) (abs_nonneg _) (by positivity)
      · rw [abs_mul]; exact mul_le_mul n2 c4' (abs_nonneg _) (abs_nonneg _)

/-! ### The zeros -/

/-- `y ↦ x` is an increasing bijection from `[M, 0]` onto `[pczX μ M, 2√(−a)]`. -/
theorem pczX_facts {M μ : ℝ} (hM : M ≤ 0) (hμ : 0 < μ) (h : ∀ y ∈ Icc M 0, pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))) = y / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (y / μ ^ (4 / 3 : ℝ)) ∧ pcft (y / μ ^ (4 / 3 : ℝ)) ≤ 1 ∧
      ContinuousAt pcft (y / μ ^ (4 / 3 : ℝ))) :
    StrictMonoOn (pczX μ) (Icc M 0) ∧ ContinuousOn (pczX μ) (Icc M 0) ∧ pczX μ 0 = μ * √2 ∧ ∀ x, pczX μ M ≤ x → x ≤ μ * √2 → ∃ y ∈ Icc M 0, x = pczX μ y := by
  have hm : 0 < μ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  have hc : ContinuousOn (pczX μ) (Icc M 0) := fun y hy => by
    have h1 : ContinuousAt (fun y => pcft (y / μ ^ (4 / 3 : ℝ))) y := ContinuousAt.comp (f := fun y => y / μ ^ (4 / 3 : ℝ)) (g := pcft) (h y hy).2.2.2 (by fun_prop)
    unfold pczX; exact ((h1.const_mul μ).mul_const _).continuousWithinAt
  have h0 : pczX μ 0 = μ * √2 := by rw [pczX, zero_div, pcft_zero, mul_one]
  refine ⟨fun y hy y' hy' hyy => ?_, hc, h0, fun x h1 h2 => ?_⟩
  · have h1 : pcft (y / μ ^ (4 / 3 : ℝ)) < pcft (y' / μ ^ (4 / 3 : ℝ)) := by
      refine (pcfζ_strictMonoOn.lt_iff_lt (show -1 < _ by linarith [(h y hy).2.1]) (show -1 < _ by linarith [(h y' hy').2.1])).1 ?_
      rw [(h y hy).1, (h y' hy').1]; exact div_lt_div_of_pos_right hyy hm
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hμ) (by positivity)
  · obtain ⟨y, hy, e⟩ := intermediate_value_Icc hM hc ⟨h1, h0 ▸ h2⟩
    exact ⟨y, hy, e.symm⟩

/-- Zeros of `U` and `U′` for `x ≥ 2√(−a)`: none. -/
theorem no_zero_above {μ x : ℝ} (hμ : 0 < μ) (hx : μ * √2 ≤ x) : pcfUr (-(1 / 2 * μ ^ 2)) x ≠ 0 ∧ pcfUDr (-(1 / 2 * μ ^ 2)) x ≠ 0 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow, Real.sq_sqrt two_pos.le] at h
  obtain ⟨h1, h2⟩ := pcfUr_pos_of_ge (a := -(1 / 2 * μ ^ 2)) hx0 (by linarith)
  exact ⟨h1.ne', h2.ne⟩

/-- Generic transfer to the variable `x`. -/
theorem nth_zero_of_window {g : ℝ → ℝ → ℝ} {h h₁ : ℝ → ℝ} {z : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hc : Continuous h) (hc₁ : Continuous h₁) (hz : ∀ y, h y = 0 ↔ ∃ k, 1 ≤ k ∧ y = z k)
    (hanti : ∀ k, 1 ≤ k → z (k + 1) < z k) (hneg : ∀ k, 1 ≤ k → z k < 0) (hd : ∀ k, 1 ≤ k → ∃ c, c ≠ 0 ∧ HasDerivAt h c (z k)) (hne : ∀ k, 1 ≤ k → h₁ (z k) ≠ 0) (hgc : ∀ μ, Continuous (g μ))
    (habove : ∀ μ, 0 < μ → ∀ x, μ * √2 ≤ x → g μ x ≠ 0)
    (hw : ∀ M η : ℝ, 0 < η → ∀ᶠ μ : ℝ in atTop, 0 < μ ∧ (∀ y ∈ Icc M 0, pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))) = y / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (y / μ ^ (4 / 3 : ℝ)) ∧ pcft (y / μ ^ (4 / 3 : ℝ)) ≤ 1 ∧
      ContinuousAt pcft (y / μ ^ (4 / 3 : ℝ))) ∧
      ∃ f D : ℝ → ℝ, (∀ y ∈ Icc M 0, ∃ κ, 0 < κ ∧ g μ (pczX μ y) = κ * f y) ∧ (∀ y ∈ Icc M 0, |f y - h y| < η ∧ |D y - h₁ y| < η) ∧
        ∀ y ∈ Icc M 0, ∀ y' ∈ Icc M 0, y < y' → g μ (pczX μ y) = 0 → g μ (pczX μ y') = 0 → ∃ y'' ∈ Ioo y y', D y'' = 0) :
    ∃ w : ℝ → ℝ, Tendsto w atTop (𝓝 (z s)) ∧ ∀ᶠ μ in atTop, 0 < μ ∧ w μ < 0 ∧ pcfζ (pcft (w μ / μ ^ (4 / 3 : ℝ))) = w μ / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (w μ / μ ^ (4 / 3 : ℝ)) ∧ g μ (pczX μ (w μ)) = 0 ∧
      ∀ u, IsNthZeroDesc (g μ) s u ↔ u = pczX μ (w μ) := by
  have hsm : s ∈ Finset.Icc 1 s := Finset.mem_Icc.2 ⟨hs, le_rfl⟩
  have hanti' (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : z j < z i := by
    induction j, hij using Nat.le_induction with
    | base => exact hanti i hi
    | succ j hj ih => exact (hanti j (by omega)).trans ih
  have hle' (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : z j ≤ z i := by
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hanti' i j hi h).le
  set M := (z s + z (s + 1)) / 2 with hM
  have hM1 : z (s + 1) < M ∧ M < z s := by have := hanti s hs; constructor <;> (rw [hM]; linarith)
  have hM0 : M ≤ 0 := by linarith [hneg s hs]
  have main (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ μ in atTop, 0 < μ ∧ ∃ y ∈ Icc M 0, |y - z s| < δ ∧ y < 0 ∧ pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))) = y / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (y / μ ^ (4 / 3 : ℝ)) ∧
      g μ (pczX μ y) = 0 ∧ (∀ u, IsNthZeroDesc (g μ) s u ↔ u = pczX μ y) ∧ InjOn (pczX μ) (Icc M 0) := by
    obtain ⟨η, hη, H⟩ := zeros_near (h := h) (h₁ := h₁) (M := M) (s := s) (z := z) hc.continuousOn hc₁.continuousOn (fun y hy h0 => by
        obtain ⟨k, hk, rfl⟩ := (hz y).1 h0
        refine ⟨k, Finset.mem_Icc.2 ⟨hk, ?_⟩, rfl⟩
        by_contra h3
        have := hle' (s + 1) k (by omega) (by omega)
        linarith [hy.1, hM1.1])
      (fun i hi => by
        have hi' := Finset.mem_Icc.1 hi
        exact ⟨⟨hM1.2.trans_le (hle' i s hi'.1 hi'.2), hneg i hi'.1⟩, (hz _).2 ⟨i, hi'.1, rfl⟩⟩)
      (fun i hi j _ hij => hanti' i j (Finset.mem_Icc.1 hi).1 hij) (fun i hi => hd i (Finset.mem_Icc.1 hi).1) (fun i hi => hne i (Finset.mem_Icc.1 hi).1) hδ
    filter_upwards [hw M η hη] with μ ⟨hμ, h1, f, D, h2, h3, h4⟩
    obtain ⟨X1, X2, X3, X4⟩ := pczX_facts hM0 hμ h1
    obtain ⟨w, w1, w2, w3⟩ := H (fun y => g μ (pczX μ y)) f D ((hgc μ).comp_continuousOn X2) h2 h3 h4
    have wI (i : ℕ) (hi : i ∈ Finset.Icc 1 s) : w i ∈ Icc M 0 := Ioo_subset_Icc_self (w1 i hi).1
    refine ⟨hμ, w s, wI s hsm, (w1 s hsm).2.1, (w1 s hsm).1.2, (h1 _ (wI s hsm)).1, (h1 _ (wI s hsm)).2.1, (w1 s hsm).2.2, ?_, X1.injOn⟩
    refine isNthZeroDesc_iff hs (x₀ := pczX μ M) (v := fun i => pczX μ (w i)) (fun i hi => ⟨X1.monotoneOn (left_mem_Icc.2 hM0) (wI i hi) (wI i hi).1, (w1 i hi).2.2⟩)
      (fun i hi j hj hij => X1 (wI j hj) (wI i hi) (w2 i hi j hj hij)) fun x hx h0 => ?_
    have hx2 : x ≤ μ * √2 := by by_contra h5; exact habove μ hμ x (not_le.1 h5).le h0
    obtain ⟨y, hy, rfl⟩ := X4 x hx hx2
    obtain ⟨i, hi, rfl⟩ := w3 y hy h0
    exact ⟨i, hi, rfl⟩
  classical
  set Q : ℝ → ℝ → Prop := fun μ y => y ∈ Icc M 0 ∧ y < 0 ∧ pcfζ (pcft (y / μ ^ (4 / 3 : ℝ))) = y / μ ^ (4 / 3 : ℝ) ∧ 0 < pcft (y / μ ^ (4 / 3 : ℝ)) ∧
      g μ (pczX μ y) = 0 ∧ (∀ u, IsNthZeroDesc (g μ) s u ↔ u = pczX μ y) with hQ
  have hsel (μ : ℝ) : ∃ y, (∃ y', Q μ y') → Q μ y := by
    by_cases hq : ∃ y', Q μ y'
    · obtain ⟨y, hy⟩ := hq; exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose w hwQ using hsel
  refine ⟨w, Metric.tendsto_nhds.2 fun δ hδ => ?_, ?_⟩
  · filter_upwards [main δ hδ] with μ ⟨hμ, y, hy, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨q1, -, -, -, -, q6⟩ := hwQ μ ⟨y, hy, h2, h3, h4, h5, h6⟩
    have : w μ = y := h7 q1 hy (((h6 _).1 ((q6 _).2 rfl)))
    rw [this, Real.dist_eq]; exact h1
  · filter_upwards [main 1 one_pos] with μ ⟨hμ, y, hy, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hwQ μ ⟨y, hy, h2, h3, h4, h5, h6⟩
    exact ⟨hμ, q2, q3, q4, q5, q6⟩

end Azurite.DLMF
