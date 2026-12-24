/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Trig

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.19 (Sonine's first finite integral)

The series of `J_μ(z sin θ) sin^{μ+1}θ` is integrated termwise against `cos^{2ν+1}θ` with 5.12.2;
the Beta factors `B(μ + m + 1, ν + 1)` turn `c_m(μ)` into `Γ(ν + 1) c_m(μ + ν + 1)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `θ ↦ sin^{2a−1}θ cos^{2b−1}θ` is integrable on `[0, ½π]` for `ℜa, ℜb > 0`: its integral
`½B(a, b)` (5.12.2) is not zero. -/
theorem intervalIntegrable_sin_cos_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1))
      volume 0 (π / 2) := by
  refine intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_
  rw [dlmf_5_12_2 ha hb]
  have hab : 0 < (a + b).re := by simp; linarith
  unfold dlmfBeta
  have := Complex.Gamma_ne_zero_of_re_pos ha
  have := Complex.Gamma_ne_zero_of_re_pos hb
  have := Complex.Gamma_ne_zero_of_re_pos hab
  simp_all

/-- `s^l s^{2m} s^p = s^{2(a+m)−1}` for `s > 0`, `l + p = 2a − 1`. -/
theorem ofReal_cpow_sonine {s : ℝ} (hs : 0 < s) {l p a : ℂ} (hp : l + p = 2 * a - 1) (m : ℕ) :
    (s : ℂ) ^ l * (s : ℂ) ^ (2 * m) * (s : ℂ) ^ p = (s : ℂ) ^ (2 * (a + m) - 1) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [← cpow_natCast, ← cpow_add _ _ hs0, ← cpow_add _ _ hs0]
  congr 1; push_cast; linear_combination hp

/-- `2^ν z^{−ν−1} (½z)^{μ+ν+1} = ½(½z)^μ` (`z ≠ 0`). -/
theorem sonine_scalar (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (2 : ℂ) ^ ν * z ^ (-ν - 1) * (1 / 2 * z) ^ (μ + ν + 1) = 1 / 2 * (1 / 2 * z) ^ μ := by
  have hz2 : (1 / 2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  rw [show μ + ν + 1 = μ + (ν + 1) by ring, cpow_add _ _ hz2]
  have h3 : (1 / 2 * z) ^ (ν + 1) = ((1 / 2 : ℝ) : ℂ) ^ ν * (1 / 2) * z ^ (ν + 1) := by
    rw [show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by norm_num,
      ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), cpow_add _ _ (by norm_num), cpow_one]
    push_cast; ring
  have h1 : z ^ (-ν - 1) * z ^ (ν + 1) = 1 := by
    rw [← cpow_add _ _ hz]; simp
  have h2 : (2 : ℂ) ^ ν * ((1 / 2 : ℝ) : ℂ) ^ ν = 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
    norm_num
  rw [h3]
  linear_combination (1 / 2 * (1 / 2 * z) ^ μ * (z ^ (-ν - 1) * z ^ (ν + 1))) * h2 +
    (1 / 2 * (1 / 2 * z) ^ μ) * h1

/-- Termwise integration of `J_l(z sin θ) sin^pθ cos^{2b−1}θ` over `[0, ½π]` (`l + p = 2a − 1`,
`ℜa, ℜb > 0`): the `m`-th term is `(½z)^l c_m(l)(¼z²)^m · ½B(a + m, b)` (5.12.2). -/
theorem hasSum_integral_besselJ_sin_cos {l p a b : ℂ} (hp : l + p = 2 * a - 1) (ha : 0 < a.re)
    (hb : 0 < b.re) (z : ℂ) :
    HasSum (fun m : ℕ => (1 / 2 * z) ^ l * (besselC l m * (1 / 4 * z ^ 2) ^ m) *
      (1 / 2 * dlmfBeta (a + m) b))
      (∫ θ in (0 : ℝ)..(π / 2), besselJ l (z * Real.sin θ) * (Real.sin θ : ℂ) ^ p *
        (Real.cos θ : ℂ) ^ (2 * b - 1)) := by
  have hπ := Real.pi_pos
  set u : ℂ := 1 / 4 * z ^ 2
  set F : ℕ → ℝ → ℂ := fun m θ => (1 / 2 * z) ^ l * (besselC l m * u ^ m) *
    ((Real.sin θ : ℂ) ^ (2 * (a + m) - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1))
  set F0 : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1)
  have hF0 : IntervalIntegrable F0 volume 0 (π / 2) := intervalIntegrable_sin_cos_cpow ha hb
  set K := ‖(1 / 2 * z) ^ l‖
  set bound : ℕ → ℝ → ℝ := fun m θ => K * (‖besselC l m‖ * ‖u‖ ^ m) * ‖F0 θ‖
  have hS : Summable fun m => ‖besselC l m‖ * ‖u‖ ^ m := besselC_entire l _ (norm_nonneg _)
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → θ ∈ Ioo (0 : ℝ) (π / 2) := by
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hsc : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.sin θ ∧ 0 < Real.cos θ := fun θ hθ =>
    ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π / 2) (F := F)
    (f := fun θ => besselJ l (z * Real.sin θ) * (Real.sin θ : ℂ) ^ p *
      (Real.cos θ : ℂ) ^ (2 * b - 1)) bound
    (fun m => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [F]
      fun_prop)
    (fun m => by
      filter_upwards [hae] with θ hθ hθ'
      obtain ⟨hs, hc⟩ := hsc θ (hθ hθ')
      have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
      simp only [F, bound, F0, K]
      simp only [norm_mul, norm_pow]
      rw [norm_cpow_eq_rpow_re_of_pos hs, norm_cpow_eq_rpow_re_of_pos hs]
      have h1 : Real.sin θ ^ (2 * (a + m) - 1).re ≤ Real.sin θ ^ (2 * a - 1).re :=
        Real.rpow_le_rpow_of_exponent_ge hs hs1 (by simp)
      gcongr)
    (Eventually.of_forall fun θ _ => (hS.mul_left K).mul_right _)
    (by
      simp only [bound]
      have : (fun θ : ℝ => ∑' m : ℕ, K * (‖besselC l m‖ * ‖u‖ ^ m) * ‖F0 θ‖) =
          fun θ => (K * ∑' m : ℕ, ‖besselC l m‖ * ‖u‖ ^ m) * ‖F0 θ‖ :=
        funext fun θ => by rw [tsum_mul_right, tsum_mul_left]
      rw [this]
      exact hF0.norm.const_mul _)
    (by
      filter_upwards [hae] with θ hθ hθ'
      obtain ⟨hs, hc⟩ := hsc θ (hθ hθ')
      have hE := (((besselC_entire l).summable (1 / 4 * (z * Real.sin θ) ^ 2)).hasSum.mul_left
        ((1 / 2 * (z * Real.sin θ)) ^ l)).mul_right
          ((Real.sin θ : ℂ) ^ p * (Real.cos θ : ℂ) ^ (2 * b - 1))
      have hJ : besselJ l (z * Real.sin θ) * (Real.sin θ : ℂ) ^ p *
          (Real.cos θ : ℂ) ^ (2 * b - 1) = (1 / 2 * (z * Real.sin θ)) ^ l *
            (∑' k, besselC l k * (1 / 4 * (z * Real.sin θ) ^ 2) ^ k) *
              ((Real.sin θ : ℂ) ^ p * (Real.cos θ : ℂ) ^ (2 * b - 1)) := by
        rw [besselJ_eq_mul_besselE]; unfold besselE; ring
      rw [hJ]
      refine hE.congr_fun fun m => ?_
      simp only [F]
      rw [show 1 / 2 * (z * (Real.sin θ : ℂ)) = (Real.sin θ : ℂ) * (1 / 2 * z) by ring,
        ofReal_pos_mul_cpow hs,
        show 1 / 4 * (z * (Real.sin θ : ℂ)) ^ 2 = u * (Real.sin θ : ℂ) ^ 2 by simp only [u]; ring,
        mul_pow, ← pow_mul, ← ofReal_cpow_sonine hs hp m]
      ring)
  -- the termwise integrals (5.12.2)
  have hmom : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(π / 2), F m θ =
      (1 / 2 * z) ^ l * (besselC l m * u ^ m) * (1 / 2 * dlmfBeta (a + m) b) := by
    intro m
    simp only [F]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact dlmf_5_12_2 (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hb
  exact hsum.congr_fun fun m => (hmom m).symm

/-- **DLMF 10.22.19**: for `ℜμ, ℜν > −1` (`z ≠ 0`),
`∫_0^{π/2} J_μ(z sin θ) sin^{μ+1}θ cos^{2ν+1}θ dθ = 2^ν Γ(ν + 1) z^{−ν−1} J_{μ+ν+1}(z)`. -/
theorem dlmf_10_22_19 {μ ν : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ (μ + 1) *
      (Real.cos θ : ℂ) ^ (2 * ν + 1) =
      (2 : ℂ) ^ ν * Gamma (ν + 1) * z ^ (-ν - 1) * besselJ (μ + ν + 1) z := by
  have hsum := hasSum_integral_besselJ_sin_cos (l := μ) (p := μ + 1) (a := μ + 1) (b := ν + 1)
    (by ring) (by simp; linarith) (by simp; linarith) z
  rw [show 2 * (ν + 1) - 1 = 2 * ν + 1 by ring] at hsum
  set u : ℂ := 1 / 4 * z ^ 2
  rw [← hsum.tsum_eq, besselJ_eq_mul_besselE]
  unfold besselE
  rw [show (1 / 4 : ℂ) * z ^ 2 = u from rfl, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  -- coefficients
  have hG1 : Gamma (μ + 1 + m) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hG2 : Gamma (μ + ν + 1 + m + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hfm : (m ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hcoef : besselC μ m * dlmfBeta (μ + 1 + m) (ν + 1) = Gamma (ν + 1) * besselC (μ + ν + 1) m := by
    unfold besselC dlmfBeta
    rw [show μ + 1 + m + (ν + 1) = μ + ν + 1 + m + 1 by ring, show μ + m + 1 = μ + 1 + m by ring]
    field_simp
  have hsc := sonine_scalar μ ν hz
  linear_combination (1 / 2 * (1 / 2 * z) ^ μ * u ^ m) * hcoef -
    (Gamma (ν + 1) * besselC (μ + ν + 1) m * u ^ m) * hsc

/-- `(½)^μ = (2^μ)^{−1}`. -/
theorem ofReal_half_cpow (μ : ℂ) : ((1 / 2 : ℝ) : ℂ) ^ μ = ((2 : ℂ) ^ μ)⁻¹ := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring, inv_cpow]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
  exact Real.pi_ne_zero.symm

/-- Legendre duplication at `c + k + ½`:
`Γ(c + k + ½)Γ(c + k + 1) = Γ(2c + 2k + 1) (2^c)^{−2} 4^{−k} √π`. -/
theorem Gamma_dup_shift (c : ℂ) (k : ℕ) :
    Gamma (c + k + 1 / 2) * Gamma (c + k + 1) =
      Gamma (2 * c + 2 * k + 1) * ((2 : ℂ) ^ c)⁻¹ ^ 2 * (1 / 4) ^ k * (Real.sqrt π : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_add_half (c + k + 1 / 2)
  rw [show c + k + 1 / 2 + 1 / 2 = c + k + 1 by ring,
    show 2 * (c + k + 1 / 2) = 2 * c + 2 * k + 1 by ring,
    show 1 - (2 * c + 2 * k + 1) = -c + -c + -((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ two_ne_zero, cpow_add _ _ two_ne_zero, cpow_neg, cpow_neg, cpow_natCast] at h
  rw [h, pow_mul, show ((2 : ℂ) ^ 2) ^ k = 4 ^ k by norm_num,
    show (1 / 4 : ℂ) ^ k = (4 ^ k)⁻¹ by rw [one_div, inv_pow] ]
  ring

theorem cpow_sub_one_two (μ : ℂ) : (2 : ℂ) ^ (μ - 1) = (2 : ℂ) ^ μ / 2 := by
  rw [cpow_sub _ _ two_ne_zero, cpow_one]

/-- **DLMF 10.22.20**: for `ℜμ > −½` (`z ≠ 0`),
`∫_0^{π/2} J_μ(z sin θ) sin^μθ cos^{2μ}θ dθ = π^{1/2} 2^{μ−1} z^{−μ} Γ(μ + ½) J_μ(½z)²`. -/
theorem dlmf_10_22_20 {μ : ℂ} (hμ : -1 / 2 < μ.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ *
      (Real.cos θ : ℂ) ^ (2 * μ) =
      (Real.sqrt π : ℂ) * 2 ^ (μ - 1) * z ^ (-μ) * Gamma (μ + 1 / 2) * besselJ μ (z / 2) ^ 2 := by
  have hb : 0 < (μ + 1 / 2).re := by simp; linarith
  have hsum := hasSum_integral_besselJ_sin_cos (l := μ) (p := μ) (a := μ + 1 / 2) (b := μ + 1 / 2)
    (by ring) hb hb z
  rw [show 2 * (μ + 1 / 2) - 1 = 2 * μ by ring] at hsum
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [← hsum.tsum_eq, pow_two (besselJ μ (z / 2)), dlmf_10_8_3 μ μ hz2]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun (k : ℕ) => ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- Gamma facts
  have hk1 : 0 < (μ + μ + k + 1).re := by simp; linarith
  have e1 : (ascPochhammer ℂ k).eval (μ + μ + k + 1) =
      Gamma (2 * μ + 2 * k + 1) / Gamma (2 * μ + k + 1) := by
    rw [dlmf_5_2_5 (not_mem_gammaPoles_of_re_pos hk1)]; congr 1 <;> ring_nf
  have e2 : dlmfBeta (μ + 1 / 2 + k) (μ + 1 / 2) =
      Gamma (μ + k + 1 / 2) * Gamma (μ + 1 / 2) / Gamma (2 * μ + k + 1) := by
    rw [dlmfBeta]; congr 2 <;> ring_nf
  have hdup := Gamma_dup_shift μ k
  -- scalars
  set P := (2 : ℂ) ^ μ
  set q := z ^ μ
  have hP : P ≠ 0 := by simp [P]
  have hq : q ≠ 0 := by simp [q, hz]
  have s1 : (1 / 2 * z) ^ μ = P⁻¹ * q := by
    rw [show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by norm_num,
      ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), ofReal_half_cpow]
  have s2 : (1 / 2 * (z / 2)) ^ (μ + μ) = (P⁻¹ ^ 2 * q) ^ 2 := by
    rw [show (1 / 2 : ℂ) * (z / 2) = ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * z) by push_cast; ring,
      ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2),
      ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), ofReal_half_cpow,
      cpow_add _ _ hz, cpow_add _ _ two_ne_zero]
    simp only [P, q]
    ring
  have s3 : z ^ (-μ) = q⁻¹ := cpow_neg z μ
  have s4 : (-(1 / 4 * (z / 2) ^ 2)) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k * (1 / 4) ^ k := by
    rw [show -(1 / 4 * (z / 2) ^ 2) = (-1) * (1 / 4 * z ^ 2) * (1 / 4) by ring, mul_pow, mul_pow]
  rw [e1, e2, s1, s2, s3, s4, cpow_sub_one_two]
  unfold besselC
  have hfk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hGk : Gamma (μ + k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG2 : Gamma (2 * μ + k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  set A := Gamma (μ + 1 / 2)
  set u := (1 / 4 : ℂ) * z ^ 2
  calc P⁻¹ * q * ((-1) ^ k / (k ! * Gamma (μ + k + 1)) * u ^ k) *
      (1 / 2 * (Gamma (μ + k + 1 / 2) * A / Gamma (2 * μ + k + 1))) =
      P⁻¹ * q * (-1) ^ k * u ^ k * A / (2 * k ! * Gamma (μ + k + 1) ^ 2 * Gamma (2 * μ + k + 1)) *
        (Gamma (μ + k + 1 / 2) * Gamma (μ + k + 1)) := by field_simp
    _ = P⁻¹ * q * (-1) ^ k * u ^ k * A / (2 * k ! * Gamma (μ + k + 1) ^ 2 * Gamma (2 * μ + k + 1)) *
        (Gamma (2 * μ + 2 * k + 1) * P⁻¹ ^ 2 * (1 / 4) ^ k * (Real.sqrt π : ℂ)) := by rw [hdup]
    _ = _ := by field_simp; simp only [P]; ring

/-- The `J_{−μ}` companion of 10.22.20: for `ℜμ > −½` (`z ≠ 0`),
`∫_0^{π/2} J_{−μ}(z sin θ) sin^μθ cos^{2μ}θ dθ = π^{1/2} 2^{μ−1} z^{−μ} Γ(μ + ½) J_μ(½z) J_{−μ}(½z)`. -/
theorem integral_besselJ_neg_sonine {μ : ℂ} (hμ : -1 / 2 < μ.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ (-μ) (z * Real.sin θ) * (Real.sin θ : ℂ) ^ μ *
      (Real.cos θ : ℂ) ^ (2 * μ) =
      (Real.sqrt π : ℂ) * 2 ^ (μ - 1) * z ^ (-μ) * Gamma (μ + 1 / 2) *
        (besselJ μ (z / 2) * besselJ (-μ) (z / 2)) := by
  have hb : 0 < (μ + 1 / 2).re := by simp; linarith
  have hsum := hasSum_integral_besselJ_sin_cos (l := -μ) (p := μ) (a := 1 / 2) (b := μ + 1 / 2)
    (by ring) (by norm_num) hb z
  rw [show 2 * (μ + 1 / 2) - 1 = 2 * μ by ring] at hsum
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [← hsum.tsum_eq, dlmf_10_8_3 μ (-μ) hz2, show μ + -μ = 0 by ring, cpow_zero, one_mul,
    ← tsum_mul_left]
  refine tsum_congr fun (k : ℕ) => ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : 0 < ((0 : ℂ) + k + 1).re := by simp; linarith
  have e1 : (ascPochhammer ℂ k).eval ((0 : ℂ) + k + 1) = Gamma (2 * k + 1) / Gamma (k + 1) := by
    rw [dlmf_5_2_5 (not_mem_gammaPoles_of_re_pos hk1)]; congr 1 <;> ring_nf
  have e2 : dlmfBeta (1 / 2 + k) (μ + 1 / 2) = Gamma (k + 1 / 2) * Gamma (μ + 1 / 2) /
      Gamma (μ + k + 1) := by
    rw [dlmfBeta]; congr 2 <;> ring_nf
  have hdup := Gamma_dup_shift 0 k
  simp only [zero_add, mul_zero, cpow_zero, inv_one, one_pow, mul_one] at hdup
  set P := (2 : ℂ) ^ μ
  set q := z ^ (-μ)
  have hP : P ≠ 0 := by simp [P]
  have s1 : (1 / 2 * z) ^ (-μ) = P * q := by
    rw [show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by norm_num,
      ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), cpow_neg, ofReal_half_cpow, inv_inv]
  have s4 : (-(1 / 4 * (z / 2) ^ 2)) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k * (1 / 4) ^ k := by
    rw [show -(1 / 4 * (z / 2) ^ 2) = (-1) * (1 / 4 * z ^ 2) * (1 / 4) by ring, mul_pow, mul_pow]
  rw [e1, e2, s1, s4, cpow_sub_one_two]
  unfold besselC
  have hfk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hGk : Gamma (μ + k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGk1 : Gamma (k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  set A := Gamma (μ + 1 / 2)
  set u := (1 / 4 : ℂ) * z ^ 2
  rcases eq_or_ne (Gamma (-μ + k + 1)) 0 with h0 | h0
  · simp [h0]
  calc P * q * ((-1) ^ k / (k ! * Gamma (-μ + k + 1)) * u ^ k) *
      (1 / 2 * (Gamma (k + 1 / 2) * A / Gamma (μ + k + 1))) =
      P * q * (-1) ^ k * u ^ k * A / (2 * k ! * Gamma (-μ + k + 1) * Gamma (μ + k + 1) *
        Gamma (k + 1)) * (Gamma (k + 1 / 2) * Gamma (k + 1)) := by field_simp
    _ = P * q * (-1) ^ k * u ^ k * A / (2 * k ! * Gamma (-μ + k + 1) * Gamma (μ + k + 1) *
        Gamma (k + 1)) * (Gamma (2 * k + 1) * (1 / 4) ^ k * (Real.sqrt π : ℂ)) := by rw [hdup]
    _ = _ := by field_simp; simp only [P]; ring

end Azurite.DLMF
