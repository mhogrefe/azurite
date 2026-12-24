/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Sonine
public import Azurite.Texts.DLMF.Chapter10.Section22TrigY

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.21

For `μ ∉ ℤ`, `Y_μ = (J_μ cos μπ − J_{−μ})/sin μπ` (10.2.3) reduces 10.22.21 to 10.22.20 and its
`J_{−μ}` companion. At `μ = n ∈ ℕ` both sides are continuous in `μ`: the right side by 10.2.2 and
10.2.3, the left side by dominated convergence, using `‖Y_μ(zt)‖ ≤ K t^{−n−1/8}` for
`‖μ − n‖ ≤ ⅛`, `0 < t ≤ 1` (10.2.3 on the circle, maximum modulus inside).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `t^a ≤ t^ρ + t^{−ρ}` for `t > 0`, `|a| ≤ ρ`. -/
theorem rpow_le_rpow_add_rpow_neg {t a ρ : ℝ} (ht : 0 < t) (ha : |a| ≤ ρ) :
    t ^ a ≤ t ^ ρ + t ^ (-ρ) := by
  rw [abs_le] at ha
  have h1 := Real.rpow_nonneg ht.le ρ
  have h2 := Real.rpow_nonneg ht.le (-ρ)
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h ha.1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha.2
    linarith

/-- `‖1/Γ(μ + k + 1)‖ ≤ B` uniformly on a closed ball and in `k`. -/
theorem exists_norm_inv_Gamma_le_ball (c : ℂ) (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ μ ∈ closedBall c R, ∀ k : ℕ, ‖(Gamma (μ + k + 1))⁻¹‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := exists_norm_inv_Gamma_le (‖c‖ + R)
  have hk : ∀ k : ℕ, ∃ B : ℝ, ∀ μ ∈ closedBall c R, ‖(Gamma (μ + k + 1))⁻¹‖ ≤ B := fun k =>
    (isCompact_closedBall c R).exists_bound_of_continuousOn
      ((Complex.differentiable_one_div_Gamma.continuous.comp
        (continuous_id.add (continuous_const : Continuous fun _ : ℂ => ((k : ℂ) + 1)))).continuousOn.congr
          fun μ _ => by simp [add_assoc])
  choose Bf hBf using hk
  set N := ⌈‖c‖ + R⌉₊
  refine ⟨|B₁| + ∑ k ∈ Finset.range N, |Bf k|, by positivity, fun μ hμ k => ?_⟩
  have hS : 0 ≤ ∑ k ∈ Finset.range N, |Bf k| := by positivity
  rcases lt_or_ge k N with h | h
  · calc ‖(Gamma (μ + k + 1))⁻¹‖ ≤ Bf k := hBf k μ hμ
      _ ≤ |Bf k| := le_abs_self _
      _ ≤ ∑ k ∈ Finset.range N, |Bf k| :=
          Finset.single_le_sum (f := fun k => |Bf k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)
      _ ≤ _ := by linarith [abs_nonneg B₁]
  · calc ‖(Gamma (μ + k + 1))⁻¹‖ ≤ B₁ := hB₁ μ (norm_le_of_mem_closedBall hμ) k h
      _ ≤ |B₁| := le_abs_self _
      _ ≤ _ := by linarith

/-- `‖J_l(zt)‖ ≤ A t^{ℜl}` uniformly for `‖l‖ ≤ ρ`, `0 < t ≤ 1`. -/
theorem exists_besselJ_mul_ofReal_bound {z : ℂ} (hz : z ≠ 0) {ρ : ℝ} (_hρ : 0 ≤ ρ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l : ℂ, ‖l‖ ≤ ρ → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖besselJ l (z * t)‖ ≤ A * t ^ l.re := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le_ball 0 ρ
  set w := ‖(1 / 2 : ℂ) * z‖
  have hw : 0 < w := norm_pos_iff.2 (mul_ne_zero (by norm_num) hz)
  set A := (w ^ ρ + w ^ (-ρ)) * Real.exp (π * ρ) * (B * Real.exp (‖z‖ ^ 2 / 4))
  refine ⟨A, by positivity, fun l hl t ht ht1 => ?_⟩
  have hlb : l ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.2 hl
  rw [besselJ_eq_mul_besselE, show 1 / 2 * (z * (t : ℂ)) = (t : ℂ) * (1 / 2 * z) by ring,
    ofReal_pos_mul_cpow ht, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  have hE := norm_besselE_le (hB l hlb) (z * t)
  have hn : ‖z * (t : ℂ)‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have : ‖z‖ * t ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    have : 0 ≤ ‖z‖ * t := by positivity
    gcongr
  have hE2 : ‖besselE l (z * t)‖ ≤ B * Real.exp (‖z‖ ^ 2 / 4) :=
    hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hn) hB0)
  have hre : |l.re| ≤ ρ := (abs_re_le_norm l).trans hl
  have him : |l.im| ≤ ρ := (abs_im_le_norm l).trans hl
  have hzs : ‖(1 / 2 * z) ^ l‖ ≤ (w ^ ρ + w ^ (-ρ)) * Real.exp (π * ρ) := by
    refine (norm_cpow_le_exp_pi _ l).trans ?_
    gcongr
    exact rpow_le_rpow_add_rpow_neg hw hre
  have := Real.rpow_nonneg ht.le l.re
  calc t ^ l.re * ‖(1 / 2 * z) ^ l‖ * ‖besselE l (z * t)‖ ≤
      t ^ l.re * ((w ^ ρ + w ^ (-ρ)) * Real.exp (π * ρ)) * (B * Real.exp (‖z‖ ^ 2 / 4)) := by
        gcongr
    _ = _ := by simp only [A]; ring

theorem ne_int_of_norm_sub_nat {μ : ℂ} {n : ℕ} (h : ‖μ - n‖ = 1 / 8) (m : ℤ) : μ ≠ m := by
  intro hm
  rw [hm, show (m : ℂ) - n = ((m - n : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast] at h
  have h2 : ((8 * |m - n| : ℤ) : ℝ) = 1 := by push_cast at h ⊢; rw [h]; norm_num
  have h3 : 8 * |m - n| = 1 := by exact_mod_cast h2
  rcases abs_choice (m - n) with h | h <;> rw [h] at h3 <;> omega

/-- `‖Y_μ(zt)‖ ≤ K t^{−n−1/8}` uniformly for `‖μ − n‖ ≤ ⅛`, `0 < t ≤ 1`. -/
theorem exists_besselY_near_nat_bound {z : ℂ} (hz : z ≠ 0) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℂ,
    ‖μ - n‖ ≤ 1 / 8 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖besselY μ (z * t)‖ ≤ K * t ^ (-(n : ℝ) - 1 / 8) := by
  set ρ : ℝ := n + 1
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound hz (ρ := ρ) (by positivity)
  obtain ⟨μ₀, hμ₀, hmin⟩ := (isCompact_sphere (n : ℂ) (1 / 8)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 (by norm_num)) (f := fun μ => ‖sin (μ * π)‖) (by fun_prop)
  have hsin : ∀ μ : ℂ, ‖μ - n‖ = 1 / 8 → sin (μ * π) ≠ 0 := fun μ hμ =>
    (sin_mul_pi_ne_zero_iff μ).2 (ne_int_of_norm_sub_nat hμ)
  have hμ₀' : ‖μ₀ - n‖ = 1 / 8 := by simpa [dist_eq_norm] using hμ₀
  set m := ‖sin (μ₀ * π)‖
  have hm : 0 < m := norm_pos_iff.2 (hsin μ₀ hμ₀')
  set K := (Real.exp (ρ * π) + 1) * A / m
  refine ⟨K, by positivity, fun μ hμ t ht ht1 => ?_⟩
  have hw : z * (t : ℂ) ≠ 0 := mul_ne_zero hz (ofReal_ne_zero.2 ht.ne')
  have htp := Real.rpow_nonneg ht.le (-(n : ℝ) - 1 / 8)
  have hcirc : ∀ μ ∈ frontier (ball (n : ℂ) (1 / 8)),
      ‖besselY μ (z * t)‖ ≤ K * t ^ (-(n : ℝ) - 1 / 8) := by
    intro μ hμ
    rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm] at hμ
    have hs := hsin μ hμ
    have hmle : m ≤ ‖sin (μ * π)‖ := hmin (by simpa [dist_eq_norm] using hμ)
    have hre : |μ.re - n| ≤ 1 / 8 := by
      have := abs_re_le_norm (μ - n); simpa [hμ] using this
    rw [abs_le] at hre
    have hnorm : ‖μ‖ ≤ ρ := by
      calc ‖μ‖ = ‖(μ - n) + n‖ := by ring_nf
        _ ≤ ‖μ - n‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ ≤ ρ := by rw [hμ, Complex.norm_natCast]; simp only [ρ]; linarith
    rw [dlmf_10_2_3 (ne_int_of_norm_sub_nat hμ), norm_div]
    have h1 := hA μ hnorm t ht ht1
    have h2 := hA (-μ) (by rwa [norm_neg]) t ht ht1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : t ^ μ.re ≤ t ^ (-(n : ℝ) - 1 / 8) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    have e2 : t ^ (-μ).re ≤ t ^ (-(n : ℝ) - 1 / 8) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by simp; linarith)
    have h3 : ‖cos (μ * π)‖ ≤ Real.exp (ρ * π) := by
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      gcongr
    rw [div_le_iff₀ (norm_pos_iff.2 hs)]
    calc ‖besselJ μ (z * t) * cos (μ * π) - besselJ (-μ) (z * t)‖ ≤
        A * t ^ (-(n : ℝ) - 1 / 8) * Real.exp (ρ * π) + A * t ^ (-(n : ℝ) - 1 / 8) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
      _ = K * t ^ (-(n : ℝ) - 1 / 8) * m := by simp only [K]; field_simp
      _ ≤ K * t ^ (-(n : ℝ) - 1 / 8) * ‖sin (μ * π)‖ := by gcongr
  have hd : Differentiable ℂ fun μ : ℂ => besselY μ (z * t) := dlmf_10_2_3_entire_nu hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hcirc
    (by rw [closure_ball _ (by norm_num)]; simpa [dist_eq_norm] using hμ)

theorem measurable_besselJ_mul_sin (l z : ℂ) :
    Measurable fun θ : ℝ => besselJ l (z * Real.sin θ) := by
  have : (fun θ : ℝ => besselJ l (z * Real.sin θ)) = fun θ =>
      (1 / 2 * (z * (Real.sin θ : ℂ))) ^ l * besselE l (z * Real.sin θ) :=
    funext fun θ => by rw [besselJ_eq_mul_besselE]
  rw [this]
  have hE := (continuous_besselE l).measurable
  fun_prop

theorem measurable_besselY_mul_sin {μ : ℂ} (hμ : ∀ n : ℤ, μ ≠ n) (z : ℂ) :
    Measurable fun θ : ℝ => besselY μ (z * Real.sin θ) := by
  rw [besselY_eq_of_not_int hμ]
  exact ((measurable_besselJ_mul_sin μ z).const_mul _).add
    ((measurable_besselJ_mul_sin (-μ) z).const_mul _)

/-- `θ ↦ J_l(z sin θ) sin^pθ cos^{2b−1}θ` is integrable on `[0, ½π]` (`l + p = 2a − 1`,
`ℜa, ℜb > 0`). -/
theorem intervalIntegrable_besselJ_sin_cos {l p a b : ℂ} (hp : l + p = 2 * a - 1) (ha : 0 < a.re)
    (hb : 0 < b.re) {z : ℂ} (hz : z ≠ 0) :
    IntervalIntegrable (fun θ : ℝ => besselJ l (z * Real.sin θ) * (Real.sin θ : ℂ) ^ p *
      (Real.cos θ : ℂ) ^ (2 * b - 1)) volume 0 (π / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound hz (ρ := ‖l‖) (norm_nonneg l)
  have hF0 := intervalIntegrable_sin_cos_cpow ha hb
  refine (hF0.norm.const_mul A).mono_fun ?_ ?_
  · exact (((measurable_besselJ_mul_sin l z).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
  · rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (π / 2))]
      with θ hθ hne
    have hθ2 : θ ∈ Ioo (0 : ℝ) (π / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ2.1 (by linarith [hθ2.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
    have h1 := hA l le_rfl (Real.sin θ) hs (Real.sin_le_one θ)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos hs p, norm_cpow_eq_rpow_re_of_pos hs (2 * a - 1)]
    have e : Real.sin θ ^ l.re * Real.sin θ ^ p.re = Real.sin θ ^ (2 * a - 1).re := by
      rw [← Real.rpow_add hs]; congr 1
      have := congrArg Complex.re hp; simpa using this
    calc ‖besselJ l (z * Real.sin θ)‖ * Real.sin θ ^ p.re * ‖(Real.cos θ : ℂ) ^ (2 * b - 1)‖ ≤
        A * Real.sin θ ^ l.re * Real.sin θ ^ p.re * ‖(Real.cos θ : ℂ) ^ (2 * b - 1)‖ := by gcongr
      _ = A * (Real.sin θ ^ (2 * a - 1).re * ‖(Real.cos θ : ℂ) ^ (2 * b - 1)‖) := by rw [← e]; ring

/-- 10.22.21 for `μ ∉ ℤ`. -/
theorem dlmf_10_22_21_of_not_int {μ : ℂ} (hμ : -1 / 2 < μ.re) (hμi : ∀ n : ℤ, μ ≠ n) {z : ℂ}
    (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselY μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ *
      (Real.cos θ : ℂ) ^ (2 * μ) =
      (Real.sqrt π : ℂ) * 2 ^ (μ - 1) * z ^ (-μ) * Gamma (μ + 1 / 2) *
        (besselJ μ (z / 2) * besselY μ (z / 2)) := by
  have hb : 0 < (μ + 1 / 2).re := by simp; linarith
  have hI1 := intervalIntegrable_besselJ_sin_cos (l := μ) (p := μ) (a := μ + 1 / 2) (by ring) hb hb hz
  have hI2 := intervalIntegrable_besselJ_sin_cos (l := -μ) (p := μ) (a := 1 / 2) (by ring)
    (by norm_num) hb hz
  rw [show 2 * (μ + 1 / 2) - 1 = 2 * μ by ring] at hI1 hI2
  rw [besselY_eq_of_not_int hμi]
  rw [intervalIntegral.integral_congr (g := fun θ : ℝ =>
    cos (μ * π) / sin (μ * π) * (besselJ μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ *
      (Real.cos θ : ℂ) ^ (2 * μ)) + (-1 / sin (μ * π)) * (besselJ (-μ) (z * Real.sin θ) *
        (Real.sin θ : ℂ) ^ μ * (Real.cos θ : ℂ) ^ (2 * μ))) (fun θ _ => by simp only; ring),
    intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    dlmf_10_22_20 hμ hz, integral_besselJ_neg_sonine hμ hz]
  ring

/-- **DLMF 10.22.21**: for `ℜμ > −½` (`z ≠ 0`),
`∫_0^{π/2} Y_μ(z sin θ) sin^μθ cos^{2μ}θ dθ = π^{1/2} 2^{μ−1} z^{−μ} Γ(μ + ½) J_μ(½z) Y_μ(½z)`. -/
theorem dlmf_10_22_21 {μ : ℂ} (hμ : -1 / 2 < μ.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselY μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ *
      (Real.cos θ : ℂ) ^ (2 * μ) =
      (Real.sqrt π : ℂ) * 2 ^ (μ - 1) * z ^ (-μ) * Gamma (μ + 1 / 2) *
        (besselJ μ (z / 2) * besselY μ (z / 2)) := by
  by_cases hμi : ∀ n : ℤ, μ ≠ n
  · exact dlmf_10_22_21_of_not_int hμ hμi hz
  push Not at hμi
  obtain ⟨m, rfl⟩ := hμi
  -- `m = n ≥ 0`
  have hm0 : 0 ≤ m := by
    have : (-1 / 2 : ℝ) < m := by simpa using hμ
    have : (-1 : ℝ) < m := by linarith
    exact_mod_cast (Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < m by simpa using this))
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  simp only [Int.cast_natCast]
  have hπ := Real.pi_pos
  set G : ℂ → ℂ := fun μ => ∫ θ in (0 : ℝ)..(π / 2), besselY μ (z * Real.sin θ) *
    (Real.sin θ : ℂ) ^ μ * (Real.cos θ : ℂ) ^ (2 * μ)
  set H : ℂ → ℂ := fun μ => (Real.sqrt π : ℂ) * 2 ^ (μ - 1) * z ^ (-μ) * Gamma (μ + 1 / 2) *
    (besselJ μ (z / 2) * besselY μ (z / 2))
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  -- continuity of `H`
  have hH : ContinuousAt H n := by
    have hΓ : ContinuousAt (fun μ : ℂ => Gamma (μ + 1 / 2)) n :=
      ((Complex.differentiableAt_Gamma _ fun k h => by
        have := congrArg Complex.re h
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]).continuousAt).comp
        (continuous_id.add continuous_const).continuousAt
    have h2 : Continuous fun μ : ℂ => (2 : ℂ) ^ (μ - 1) :=
      (continuous_id.sub continuous_const).const_cpow (Or.inl two_ne_zero)
    have hzc : Continuous fun μ : ℂ => z ^ (-μ) := continuous_id.neg.const_cpow (Or.inl hz)
    exact (((continuous_const.mul h2).mul hzc).continuousAt.mul hΓ).mul
      ((dlmf_10_2_2_entire_nu hz2).continuous.mul (dlmf_10_2_3_entire_nu hz2).continuous).continuousAt
  -- continuity of `G`
  obtain ⟨K, hK0, hK⟩ := exists_besselY_near_nat_bound hz n
  have hF0 := intervalIntegrable_sin_cos_cpow (a := 3 / 8) (b := n + 3 / 8) (by norm_num)
    (by simp; positivity)
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → θ ∈ Ioo (0 : ℝ) (π / 2) := by
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hsc : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.sin θ ∧ 0 < Real.cos θ := fun θ hθ =>
    ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hcontμ : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), Continuous fun μ : ℂ =>
      besselY μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ * (Real.cos θ : ℂ) ^ (2 * μ) := by
    intro θ hθ
    obtain ⟨hs, hc⟩ := hsc θ hθ
    have hw : z * (Real.sin θ : ℂ) ≠ 0 := mul_ne_zero hz (ofReal_ne_zero.2 hs.ne')
    exact ((dlmf_10_2_3_entire_nu hw).continuous.mul
      (continuous_id.const_cpow (Or.inl (ofReal_ne_zero.2 hs.ne')))).mul
      ((continuous_id.const_mul 2).const_cpow (Or.inl (ofReal_ne_zero.2 hc.ne')))
  have hmeasn : AEStronglyMeasurable (fun θ : ℝ => besselY n (z * Real.sin θ) *
      (Real.sin θ : ℂ) ^ (n : ℂ) * (Real.cos θ : ℂ) ^ (2 * (n : ℂ))) (volume.restrict (Ι 0 (π / 2))) := by
    set μk : ℕ → ℂ := fun k => (n : ℂ) + ((1 / ((k : ℝ) + 1) / 8 : ℝ) : ℂ)
    have hμk : Tendsto μk atTop (𝓝 n) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).div_const 8)
      have := ((Complex.continuous_ofReal.tendsto _).comp this).const_add (n : ℂ)
      rw [zero_div, ofReal_zero, add_zero] at this
      exact this
    have hint : ∀ k, ∀ j : ℤ, μk k ≠ j := by
      intro k j h
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hre : (μk k).re = (j : ℝ) := by rw [h]; simp
      have hv : (μk k).re = n + 1 / ((k : ℝ) + 1) / 8 := by
        rw [show μk k = (((n : ℝ) + 1 / ((k : ℝ) + 1) / 8 : ℝ) : ℂ) by simp only [μk]; push_cast; ring,
          ofReal_re]
      rw [hv] at hre
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have h3 : (n : ℝ) < j := by linarith
      have h4 : (j : ℝ) < n + 1 := by linarith
      have h3' : (n : ℤ) < j := by exact_mod_cast h3
      have h4' : j < (n : ℤ) + 1 := by exact_mod_cast h4
      omega
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k θ =>
      besselY (μk k) (z * Real.sin θ) * (Real.sin θ : ℂ) ^ (μk k) *
        (Real.cos θ : ℂ) ^ (2 * μk k)) (fun k => ?_) ?_
    · exact (((measurable_besselY_mul_sin (hint k) z).mul (by fun_prop)).mul
        (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae] with θ hθ hθ'
      exact ((hcontμ θ (hθ hθ')).tendsto _).comp hμk
  have hball_int : ∀ μ ∈ ball (n : ℂ) (1 / 8), μ ≠ n → ∀ j : ℤ, μ ≠ j := by
    intro μ hμ hne j hj
    subst hj
    rw [mem_ball, dist_eq_norm, show (j : ℂ) - n = ((j - n : ℤ) : ℂ) by push_cast; ring,
      Complex.norm_intCast] at hμ
    have : |j - (n : ℤ)| < 1 := by
      have : ((|j - (n : ℤ)| : ℤ) : ℝ) < 1 := by push_cast at hμ ⊢; linarith
      exact_mod_cast this
    have := abs_lt.1 this
    exact hne (by congr 1; omega)
  have hG : ContinuousAt G n := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun θ => K * ‖(Real.sin θ : ℂ) ^ (2 * (3 / 8 : ℂ) - 1) *
        (Real.cos θ : ℂ) ^ (2 * ((n : ℂ) + 3 / 8) - 1)‖) ?_ ?_ ?_ ?_
    · filter_upwards [ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with μ hμ
      by_cases h0 : μ = n
      · subst h0; exact hmeasn
      · exact (((measurable_besselY_mul_sin (hball_int μ hμ h0) z).mul (by fun_prop)).mul
          (by fun_prop)).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with μ hμ
      filter_upwards [hae] with θ hθ hθ'
      obtain ⟨hs, hc⟩ := hsc θ (hθ hθ')
      have hμ' : ‖μ - n‖ ≤ 1 / 8 := by simpa [dist_eq_norm] using hμ
      have hre : |μ.re - n| ≤ 1 / 8 := by
        have := abs_re_le_norm (μ - n); simp at this; linarith
      rw [abs_le] at hre
      have h1 := hK μ hμ' (Real.sin θ) hs (Real.sin_le_one θ)
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs,
        norm_cpow_eq_rpow_re_of_pos hc, norm_cpow_eq_rpow_re_of_pos hs,
        norm_cpow_eq_rpow_re_of_pos hc]
      have e1 : (2 * (3 / 8 : ℂ) - 1).re = -1 / 4 := by norm_num
      have e2 : (2 * ((n : ℂ) + 3 / 8) - 1).re = 2 * n - 1 / 4 := by simp; ring
      have e3 : (2 * μ).re = 2 * μ.re := by simp
      rw [e1, e2, e3]
      have hs1 := Real.sin_le_one θ
      have hc1 := Real.cos_le_one θ
      have f1 : Real.sin θ ^ (-(n : ℝ) - 1 / 8) * Real.sin θ ^ μ.re ≤ Real.sin θ ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hs]
        exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
      have f2 : Real.cos θ ^ (2 * μ.re) ≤ Real.cos θ ^ (2 * (n : ℝ) - 1 / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
      have := Real.rpow_nonneg hs.le μ.re
      have := Real.rpow_nonneg hc.le (2 * μ.re)
      have := Real.rpow_nonneg hs.le (-(n : ℝ) - 1 / 8)
      calc ‖besselY μ (z * Real.sin θ)‖ * Real.sin θ ^ μ.re * Real.cos θ ^ (2 * μ.re) ≤
          K * Real.sin θ ^ (-(n : ℝ) - 1 / 8) * Real.sin θ ^ μ.re * Real.cos θ ^ (2 * μ.re) := by
            gcongr
        _ = K * (Real.sin θ ^ (-(n : ℝ) - 1 / 8) * Real.sin θ ^ μ.re) * Real.cos θ ^ (2 * μ.re) := by
            ring
        _ ≤ K * Real.sin θ ^ (-1 / 4 : ℝ) * Real.cos θ ^ (2 * (n : ℝ) - 1 / 4) := by gcongr
        _ = _ := by ring
    · exact hF0.norm.const_mul K
    · filter_upwards [hae] with θ hθ hθ'
      exact (hcontμ θ (hθ hθ')).continuousAt
  -- `G = H` off `n`
  have hGH : G =ᶠ[𝓝[≠] (n : ℂ)] H := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (n : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 8))] with μ hne hb
    have hre : -1 / 2 < μ.re := by
      rw [mem_ball, dist_eq_norm] at hb
      have := abs_re_le_norm (μ - n)
      simp at this
      have := abs_le.1 (this.trans hb.le)
      linarith [this.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact dlmf_10_22_21_of_not_int hre (hball_int μ hb hne) hz
  have hlim := tendsto_nhds_unique (hG.tendsto.mono_left nhdsWithin_le_nhds)
    ((hH.tendsto.mono_left nhdsWithin_le_nhds).congr' hGH.symm)
  exact hlim

end Azurite.DLMF
