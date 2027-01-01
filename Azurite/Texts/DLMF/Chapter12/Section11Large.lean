/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Window
public import Azurite.Texts.DLMF.Chapter12.Section11Riccati

@[expose] public section

/-!
# DLMF 12.11.4–12.11.8: the zeros `u_{a,s}`, `u′_{a,s}` for `a = −½μ²`, `μ → ∞`

With `ε = μ^{−4/3}` and `y = μ^{4/3}ζ = a_s + δ` the zero equation is `Ai(y)𝒜 + ε²Ai′(y)ℬ = 0`; `δ = ε²θ`, `θ` bounded. The expansions follow from `zero_revert` (`dlmf_12_11_4`, `dlmf_12_11_7`).
The coefficients `p_k(ζ)` do not depend on `s` and are `C^∞` at `ζ = 0`; for `U′` the functions `ζ^{2k}q_k(ζ)` are.
-/

open Filter Topology Set Polynomial
open scoped Real ContDiff

namespace Azurite.DLMF

theorem airyA_facts {k : ℕ} (hk : 1 ≤ k) : Airy.Ai (airyZeroA k) = 0 ∧ airyZeroA k < 0 ∧ Airy.AiD (airyZeroA k) ≠ 0 := by
  have h0 := (airyAi_eq_zero_iff _).2 ⟨k, hk, rfl⟩
  refine ⟨h0, (airyZeroA_spec hk).1, fun h1 => ?_⟩
  have := Airy.wronskian_Ai_Bi (airyZeroA k)
  rw [h0, h1] at this
  have hπ : (0 : ℝ) < 1 / π := by positivity
  linarith

theorem airyAD_facts {k : ℕ} (hk : 1 ≤ k) : Airy.AiD (airyZeroAD k) = 0 ∧ airyZeroAD k < 0 ∧ Airy.Ai (airyZeroAD k) ≠ 0 := by
  have h0 := (airyAiD_eq_zero_iff _).2 ⟨k, hk, rfl⟩
  refine ⟨h0, (airyZeroAD_spec hk).1, fun h1 => ?_⟩
  have := Airy.wronskian_Ai_Bi (airyZeroAD k)
  rw [h0, h1] at this
  have hπ : (0 : ℝ) < 1 / π := by positivity
  linarith

theorem continuous_airy_real : Continuous Airy.Ai ∧ Continuous Airy.AiD :=
  ⟨continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_Ai x).continuousAt, continuous_iff_continuousAt.2 fun x => (Airy.hasDerivAt_AiD x).continuousAt⟩

/-- The `s`th zero of `U(−½μ², x)` corresponds to `y → a_s`. -/
theorem pcfU_zero_window {s : ℕ} (hs : 1 ≤ s) : ∃ w : ℝ → ℝ, Tendsto w atTop (𝓝 (airyZeroA s)) ∧ ∀ᶠ μ in atTop, 0 < μ ∧ w μ < 0 ∧ pcfζ (pcft (w μ / μ ^ (4 / 3 : ℝ))) = w μ / μ ^ (4 / 3 : ℝ) ∧
    0 < pcft (w μ / μ ^ (4 / 3 : ℝ)) ∧ pcfUr (-(1 / 2 * μ ^ 2)) (pczX μ (w μ)) = 0 ∧ ∀ u, IsNthZeroDesc (pcfUr (-(1 / 2 * μ ^ 2))) s u ↔ u = pczX μ (w μ) := by
  refine nth_zero_of_window (g := fun μ => pcfUr (-(1 / 2 * μ ^ 2))) (h := Airy.Ai) (h₁ := Airy.AiD) (z := airyZeroA) hs continuous_airy_real.1 continuous_airy_real.2 airyAi_eq_zero_iff
    (fun k hk => airyZeroA_lt_succ hk) (fun k hk => (airyA_facts hk).2.1) (fun k hk => ⟨_, (airyA_facts hk).2.2, Airy.hasDerivAt_Ai _⟩) (fun k hk => (airyA_facts hk).2.2)
    (fun μ => continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real _ x).1.1.continuousAt) (fun μ hμ x hx => (no_zero_above hμ hx).1) fun M η hη => ?_
  filter_upwards [airy_window (M := M) hη] with μ ⟨hμ, h1, f, D, h2, h3⟩
  refine ⟨hμ, h1, f, D, fun y hy => (h2 y hy).1, h3, fun y hy y' hy' hyy g0 g1 => ?_⟩
  have hM : M ≤ 0 := hy.1.trans hy.2
  obtain ⟨X1, X2, X3, X4⟩ := pczX_facts hM hμ h1
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero (X1 hy hy' hyy) (fun x _ => (hasDerivAt_pcf_real (-(1 / 2 * μ ^ 2)) x).1.1.continuousAt.continuousWithinAt) (g0.trans g1.symm)
    (fun x _ => (hasDerivAt_pcf_real (-(1 / 2 * μ ^ 2)) x).1.1)
  obtain ⟨y'', hy'', rfl⟩ := X4 x ((X1.monotoneOn (left_mem_Icc.2 hM) hy hy.1).trans hx.1.le) (hx.2.le.trans (X3 ▸ X1.monotoneOn hy' (right_mem_Icc.2 hM) hy'.2))
  refine ⟨y'', ⟨(X1.lt_iff_lt hy hy'').1 hx.1, (X1.lt_iff_lt hy'' hy').1 hx.2⟩, ?_⟩
  obtain ⟨κ, k1, k2⟩ := (h2 y'' hy'').2
  rw [hx0] at k2; exact (mul_eq_zero.1 k2.symm).resolve_left k1.ne'

/-- The `s`th zero of `U′(−½μ², x)` corresponds to `y → a′_s`. -/
theorem pcfUD_zero_window {s : ℕ} (hs : 1 ≤ s) : ∃ w : ℝ → ℝ, Tendsto w atTop (𝓝 (airyZeroAD s)) ∧ ∀ᶠ μ in atTop, 0 < μ ∧ w μ < 0 ∧ pcfζ (pcft (w μ / μ ^ (4 / 3 : ℝ))) = w μ / μ ^ (4 / 3 : ℝ) ∧
    0 < pcft (w μ / μ ^ (4 / 3 : ℝ)) ∧ pcfUDr (-(1 / 2 * μ ^ 2)) (pczX μ (w μ)) = 0 ∧ ∀ u, IsNthZeroDesc (pcfUDr (-(1 / 2 * μ ^ 2))) s u ↔ u = pczX μ (w μ) := by
  refine nth_zero_of_window (g := fun μ => pcfUDr (-(1 / 2 * μ ^ 2))) (h := Airy.AiD) (h₁ := Airy.Ai) (z := airyZeroAD) hs continuous_airy_real.2 continuous_airy_real.1 airyAiD_eq_zero_iff
    (fun k hk => airyZeroAD_lt_succ hk) (fun k hk => (airyAD_facts hk).2.1) (fun k hk => ⟨_, mul_ne_zero (airyAD_facts hk).2.1.ne (airyAD_facts hk).2.2, Airy.hasDerivAt_AiD _⟩) (fun k hk => (airyAD_facts hk).2.2)
    (fun μ => continuous_iff_continuousAt.2 fun x => (hasDerivAt_pcf_real _ x).1.2.continuousAt) (fun μ hμ x hx => (no_zero_above hμ hx).2) fun M η hη => ?_
  filter_upwards [airy_window (M := M) hη] with μ ⟨hμ, h1, f, D, h2, h3⟩
  refine ⟨hμ, h1, D, f, fun y hy => (h2 y hy).2, fun y hy => (h3 y hy).symm, fun y hy y' hy' hyy g0 g1 => ?_⟩
  have hM : M ≤ 0 := hy.1.trans hy.2
  obtain ⟨X1, X2, X3, X4⟩ := pczX_facts hM hμ h1
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero (X1 hy hy' hyy) (fun x _ => (hasDerivAt_pcf_real (-(1 / 2 * μ ^ 2)) x).1.2.continuousAt.continuousWithinAt) (g0.trans g1.symm)
    (fun x _ => (hasDerivAt_pcf_real (-(1 / 2 * μ ^ 2)) x).1.2)
  have hx2 : x < μ * √2 := hx.2.trans_le (X3 ▸ X1.monotoneOn hy' (right_mem_Icc.2 hM) hy'.2)
  obtain ⟨y'', hy'', rfl⟩ := X4 x ((X1.monotoneOn (left_mem_Icc.2 hM) hy hy.1).trans hx.1.le) hx2.le
  refine ⟨y'', ⟨(X1.lt_iff_lt hy hy'').1 hx.1, (X1.lt_iff_lt hy'' hy').1 hx.2⟩, ?_⟩
  have hx0' : 0 < pczX μ y'' := by have := (h1 y'' hy'').2.1; unfold pczX; positivity
  have hq : 1 / 4 * pczX μ y'' ^ 2 + -(1 / 2 * μ ^ 2) ≠ 0 := by
    have := pow_lt_pow_left₀ hx2 hx0'.le two_ne_zero
    rw [mul_pow, Real.sq_sqrt two_pos.le] at this
    exact ne_of_lt (by linarith)
  obtain ⟨κ, k1, k2⟩ := (h2 y'' hy'').1
  rw [(mul_eq_zero.1 hx0).resolve_left hq] at k2; exact (mul_eq_zero.1 k2.symm).resolve_left k1.ne'

/-- If `R(0) = 0`, `R′(0) = c ≠ 0`, `δ → 0` and `R(δ) = ev`, `v → v₀`, then `δ/e → v₀/c`. -/
theorem tendsto_div_of_small {R δ e v : ℝ → ℝ} {c v₀ : ℝ} (hc : c ≠ 0) (hR : HasDerivAt R c 0) (h0 : R 0 = 0) (hδ : Tendsto δ atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 v₀)) (he : ∀ᶠ μ in atTop, e μ ≠ 0)
    (h : ∀ᶠ μ in atTop, R (δ μ) = e μ * v μ) : Tendsto (fun μ => δ μ / e μ) atTop (𝓝 (v₀ / c)) := by
  have h1 : ContinuousAt (dslope R 0) 0 := continuousAt_dslope_same.2 hR.differentiableAt
  have h2 : Tendsto (fun μ => dslope R 0 (δ μ)) atTop (𝓝 c) := by
    have := h1.tendsto.comp hδ
    rwa [dslope_same, hR.deriv] at this
  refine (hv.div h2 hc).congr' ?_
  filter_upwards [h, he, h2.eventually_ne hc] with μ k1 k2 k3
  have k4 : δ μ * dslope R 0 (δ μ) = R (δ μ) := by have := sub_smul_dslope R 0 (δ μ); rwa [sub_zero, h0, sub_zero, smul_eq_mul] at this
  rw [Pi.div_apply, div_eq_div_iff k3 k2, ← k1.symm.trans k4.symm]
  linarith

/-- `Ai/Ai′` near a zero of `Ai`. -/
theorem airy_ratio_A {k : ℕ} (hk : 1 ≤ k) : HasDerivAt (fun d => Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) 1 0 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → Airy.AiD (airyZeroA k + d) ≠ 0 ∧ |Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)| ≤ 2 * |d| ∧
      HasDerivAt (fun d => Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) (1 - (airyZeroA k + d) * (Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) ^ 2) d := by
  obtain ⟨h0, -, h1⟩ := airyA_facts hk
  have hd {d : ℝ} (hd0 : Airy.AiD (airyZeroA k + d) ≠ 0) : HasDerivAt (fun d => Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) (1 - (airyZeroA k + d) * (Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) ^ 2) d := by
    refine (((Airy.hasDerivAt_Ai _).comp_const_add _ _).div ((Airy.hasDerivAt_AiD _).comp_const_add _ _) hd0).congr_deriv ?_
    field_simp
  have hD : HasDerivAt (fun d => Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) 1 0 := (hd (by rwa [add_zero])).congr_deriv (by rw [add_zero, h0]; simp)
  refine ⟨hD, ?_⟩
  have e1 := hD.isLittleO.bound (c := 1) one_pos
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), Airy.AiD (airyZeroA k + d) ≠ 0 :=
    have hc : Continuous fun d => Airy.AiD (airyZeroA k + d) := continuous_airy_real.2.comp (continuous_const.add continuous_id)
    hc.continuousAt.eventually_ne (by rwa [add_zero])
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨r, hr, fun d hdr => ?_⟩
  obtain ⟨a1, a2⟩ := h (by rwa [Real.dist_eq, sub_zero])
  refine ⟨a2, ?_, hd a2⟩
  simp only [add_zero, h0, zero_div, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs, one_mul] at a1
  have := abs_sub_abs_le_abs_sub (Airy.Ai (airyZeroA k + d) / Airy.AiD (airyZeroA k + d)) d
  linarith

/-- `Ai′/Ai` near a zero of `Ai′`. -/
theorem airy_ratio_AD {k : ℕ} (hk : 1 ≤ k) : HasDerivAt (fun d => Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) (airyZeroAD k) 0 ∧
    ∃ r : ℝ, 0 < r ∧ ∀ d, |d| < r → Airy.Ai (airyZeroAD k + d) ≠ 0 ∧ |Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)| ≤ 2 * |airyZeroAD k| * |d| ∧
      HasDerivAt (fun d => Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) ((airyZeroAD k + d) - (Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) ^ 2) d := by
  obtain ⟨h0, hneg, h1⟩ := airyAD_facts hk
  have hd {d : ℝ} (hd0 : Airy.Ai (airyZeroAD k + d) ≠ 0) : HasDerivAt (fun d => Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) ((airyZeroAD k + d) - (Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) ^ 2) d := by
    refine (((Airy.hasDerivAt_AiD _).comp_const_add _ _).div ((Airy.hasDerivAt_Ai _).comp_const_add _ _) hd0).congr_deriv ?_
    field_simp
  have hD : HasDerivAt (fun d => Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) (airyZeroAD k) 0 := (hd (by rwa [add_zero])).congr_deriv (by rw [add_zero, h0]; simp)
  refine ⟨hD, ?_⟩
  have e1 := hD.isLittleO.bound (c := |airyZeroAD k|) (abs_pos.2 hneg.ne)
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), Airy.Ai (airyZeroAD k + d) ≠ 0 :=
    have hc : Continuous fun d => Airy.Ai (airyZeroAD k + d) := continuous_airy_real.1.comp (continuous_const.add continuous_id)
    hc.continuousAt.eventually_ne (by rwa [add_zero])
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨r, hr, fun d hdr => ?_⟩
  obtain ⟨a1, a2⟩ := h (by rwa [Real.dist_eq, sub_zero])
  refine ⟨a2, ?_, hd a2⟩
  simp only [add_zero, h0, zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs] at a1
  have := abs_sub_abs_le_abs_sub (Airy.AiD (airyZeroAD k + d) / Airy.Ai (airyZeroAD k + d)) (d * airyZeroAD k)
  rw [abs_mul] at this
  linarith

/-- Powers of `m = μ^{4/3}`. -/
theorem mu_pow {μ : ℝ} (hμ : 0 < μ) : 0 < μ ^ (4 / 3 : ℝ) ∧ μ ^ (8 / 3 : ℝ) = (μ ^ (4 / 3 : ℝ)) ^ 2 ∧ ∀ n : ℕ, μ ^ (4 * n) = (μ ^ (4 / 3 : ℝ)) ^ (3 * n) := by
  refine ⟨Real.rpow_pos_of_pos hμ _, ?_, fun n => ?_⟩
  · rw [← Real.rpow_mul_natCast hμ.le]; norm_num
  · rw [← Real.rpow_mul_natCast hμ.le, ← Real.rpow_natCast]; congr 1; push_cast; ring

/-- `p₁(ζ)` of **DLMF 12.11.6**. -/
noncomputable def pczP1 (ζ : ℝ) : ℝ := (pcft ζ ^ 3 - 6 * pcft ζ) / (24 * (pcft ζ ^ 2 - 1) ^ 2) + 5 / (48 * √((pcft ζ ^ 2 - 1) * ζ ^ 3))

/-- `−φ²B₀ = p₁`. -/
theorem pczP1_eq {t : ℝ} (h1 : -1 < t) (ht : t ≠ 1) : -(pcfφ t ^ 2 * pcfBfm 0 t) = pczP1 (pcfζ t) := by
  have hpos := pcfζ_div_pos h1 ht
  have h4 := pcfφ_pow_four h1 ht
  have hφ := pcfφ_pos h1
  have hq : t ^ 2 - 1 ≠ 0 := fun h => by rw [h, div_zero] at hpos; exact lt_irrefl _ hpos
  have hz : pcfζ t ≠ 0 := fun h => by rw [h, zero_div] at hpos; exact lt_irrefl _ hpos
  have hs : √((t ^ 2 - 1) * pcfζ t ^ 3) = pcfζ t ^ 2 / pcfφ t ^ 2 := by
    refine (Real.sqrt_eq_iff_mul_self_eq ?_ (by positivity)).2 ?_
    · have : (t ^ 2 - 1) * pcfζ t ^ 3 = pcfζ t / (t ^ 2 - 1) * ((t ^ 2 - 1) * pcfζ t) ^ 2 := by field_simp
      rw [this]; positivity
    · have h5 : pcfφ t ^ 4 * (t ^ 2 - 1) = pcfζ t := by rw [h4]; field_simp
      rw [← h5]; field_simp
  rw [pczP1, pcft_pcfζ h1, hs]
  have hB : pcfBfm 0 t = -(pcfζ t ^ 2)⁻¹ * (pcfφ t ^ 6 * (t * (t ^ 2 - 6) / 24) + 5 / 48) := by
    have hu : aeval t (pcfuP 1) = t * (t ^ 2 - 6) / 24 := by
      rw [dlmf_12_10_9.2.1]; simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]; push_cast; ring
    have hα : pcfα 1 = 5 / 48 := by simp [pcfα, Finset.prod_range_succ]; norm_num
    rw [pcfBfm, pcfSfm, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [mul_zero, zero_add, Nat.sub_zero, Nat.sub_self, mul_one, pow_zero, hu, hα, dlmf_12_10_9.1, map_one]
    rw [show pcfα 0 = 1 by simp [pcfα], one_mul]
  have h8 : pcfφ t ^ 8 = pcfζ t ^ 2 / (t ^ 2 - 1) ^ 2 := by rw [← div_pow, ← h4]; ring
  rw [hB, show -(pcfφ t ^ 2 * (-(pcfζ t ^ 2)⁻¹ * (pcfφ t ^ 6 * (t * (t ^ 2 - 6) / 24) + 5 / 48))) = (pcfζ t ^ 2)⁻¹ * (pcfφ t ^ 8 * (t * (t ^ 2 - 6) / 24)) + 5 / 48 * (pcfφ t ^ 2 * (pcfζ t ^ 2)⁻¹) by ring, h8]
  field_simp

end Azurite.DLMF
