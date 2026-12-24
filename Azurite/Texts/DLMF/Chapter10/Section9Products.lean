/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9MellinBarnesJ
public import Azurite.Texts.DLMF.Chapter5.Section12Trig

@[expose] public section

/-!
# DLMF §10.9(iii): products (10.9.26, 10.9.27, 10.9.29)

10.9.26 integrates the series of `J_{μ+ν}(2z cos θ)` termwise against `cos((μ − ν)θ)` (5.12.5) and
compares with the Cauchy product 10.8.3.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `θ ↦ (cos θ)^p` is integrable on `[0, π/2]` for `p > −1`. -/
theorem intervalIntegrable_cos_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ => Real.cos θ ^ p) volume 0 (π / 2) := by
  have hπ := Real.pi_pos
  have h := (integral_cos_cpow_mul_cexp (a := ((p + 1 : ℝ) : ℂ)) (by simp; linarith) 0).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
  refine IntegrableOn.congr_fun (IntegrableOn.mono_set (Integrable.norm h)
    (Ioo_subset_Ioo_left (by linarith))) (fun θ hθ => ?_) measurableSet_Ioo
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  simp only [zero_mul, Complex.exp_zero, mul_one]
  rw [norm_cpow_eq_rpow_re_of_pos hc]; simp

/-- **DLMF 10.9.26**: for `ℜ(μ + ν) > −1`, `z ≠ 0`,
`J_μ(z) J_ν(z) = (2/π) ∫₀^{π/2} J_{μ+ν}(2z cos θ) cos((μ − ν)θ) dθ`. -/
theorem dlmf_10_9_26 (μ ν : ℂ) (h : -1 < (μ + ν).re) {z : ℂ} (hz : z ≠ 0) :
    besselJ μ z * besselJ ν z =
      2 / π * ∫ θ in (0 : ℝ)..(π / 2), besselJ (μ + ν) (2 * z * Real.cos θ) * cos ((μ - ν) * θ) := by
  have hπ := Real.pi_pos
  set l := μ + ν
  set b := μ - ν
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set F : ℕ → ℝ → ℂ := fun m θ => (z / 2) ^ l * (besselC l m * (z ^ 2) ^ m) *
    (((2 * Real.cos θ : ℝ) : ℂ) ^ l * ((Real.cos θ : ℝ) : ℂ) ^ (2 * m) * cos (b * θ))
  set K := ‖(z / 2) ^ l‖ * 2 ^ l.re * Real.exp (‖b‖ * (π / 2))
  set bound : ℕ → ℝ → ℝ := fun m θ => K * (‖besselC l m‖ * (‖z‖ ^ 2) ^ m) * Real.cos θ ^ l.re
  have hS : Summable fun m => ‖besselC l m‖ * (‖z‖ ^ 2) ^ m := besselC_entire l _ (by positivity)
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → θ ∈ Ioo (0 : ℝ) (π / 2) := by
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π / 2) (F := F)
    (f := fun θ => besselJ l (2 * z * Real.cos θ) * cos (b * θ)) bound
    (fun m => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [F]
      fun_prop)
    (fun m => by
      filter_upwards [hae] with θ hθ hθ'
      have hθ2 := hθ hθ'
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
      have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      simp only [F, bound, K]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * Real.cos θ), norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow (by norm_num) hc.le]
      have h1 : Real.cos θ ^ (2 * m) ≤ 1 := pow_le_one₀ hc.le hc1
      have h2 : ‖cos (b * θ)‖ ≤ Real.exp (‖b‖ * (π / 2)) := by
        refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ2.1]
        gcongr; exact hθ2.2.le
      have := Real.rpow_nonneg hc.le l.re
      calc ‖(z / 2) ^ l‖ * (‖besselC l m‖ * (‖z‖ ^ 2) ^ m) *
            (2 ^ l.re * Real.cos θ ^ l.re * Real.cos θ ^ (2 * m) * ‖cos (b * θ)‖)
          ≤ ‖(z / 2) ^ l‖ * (‖besselC l m‖ * (‖z‖ ^ 2) ^ m) *
            (2 ^ l.re * Real.cos θ ^ l.re * 1 * Real.exp (‖b‖ * (π / 2))) := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun θ _ => (hS.mul_left K).mul_right _)
    (by
      simp only [bound]
      have : (fun θ : ℝ => ∑' m : ℕ, K * (‖besselC l m‖ * (‖z‖ ^ 2) ^ m) * Real.cos θ ^ l.re) =
          fun θ => (K * ∑' m : ℕ, ‖besselC l m‖ * (‖z‖ ^ 2) ^ m) * Real.cos θ ^ l.re :=
        funext fun θ => by rw [tsum_mul_right, tsum_mul_left]
      rw [this]
      exact (intervalIntegrable_cos_rpow (by simpa using h)).const_mul _)
    (by
      filter_upwards [hae] with θ hθ hθ'
      have hθ2 := hθ hθ'
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
      have hs := (((besselC_entire l).summable (1 / 4 * (2 * z * Real.cos θ) ^ 2)).hasSum.mul_left
        (((2 * Real.cos θ : ℝ) : ℂ) ^ l * (z / 2) ^ l)).mul_right (cos (b * θ))
      rw [← pseries] at hs
      have hJ : besselJ l (2 * z * Real.cos θ) =
          ((2 * Real.cos θ : ℝ) : ℂ) ^ l * (z / 2) ^ l *
            pseries (besselC l) (1 / 4 * (2 * z * Real.cos θ) ^ 2) := by
        rw [besselJ_eq_G, show 1 / 2 * (2 * z * (Real.cos θ : ℂ)) = ((2 * Real.cos θ : ℝ) : ℂ) * (z / 2) by
          push_cast; ring, cpow_ofReal_mul_of_pos (by positivity) hz2, cexp_log_mul_cpow (by positivity)]
      rw [hJ]
      refine hs.congr_fun fun m => ?_
      simp only [F]
      rw [show 1 / 4 * (2 * z * (Real.cos θ : ℂ)) ^ 2 = z ^ 2 * ((Real.cos θ : ℝ) : ℂ) ^ 2 by ring,
        mul_pow, ← pow_mul]
      ring)
  -- the termwise integrals (5.12.5)
  have hmom : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(π / 2), F m θ =
      (z / 2) ^ l * (besselC l m * (z ^ 2) ^ m) * (2 ^ l * (π / 2 ^ (l + 2 * m + 1) *
        (1 / ((l + 2 * m + 1) * dlmfBeta (μ + m + 1) (ν + m + 1))))) := by
    intro m
    simp only [F]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have ha : 0 < (l + 2 * m + 1).re := by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h55 := dlmf_5_12_5 ha b
    rw [show (l + 2 * m + 1 + b + 1) / 2 = μ + m + 1 by simp only [l, b]; ring,
      show (l + 2 * m + 1 - b + 1) / 2 = ν + m + 1 by simp only [l, b]; ring] at h55
    rw [← h55, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with θ hθ hθ'
    have hθ2 := hθ hθ'
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
    rw [ofReal_mul, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
      show (2 : ℂ) * (Real.cos θ : ℂ) = ((2 : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) by norm_num,
      mul_cpow_ofReal_nonneg (by norm_num) hc.le, ← cpow_natCast (((Real.cos θ : ℝ) : ℂ)),
      mul_assoc (((2 : ℝ) : ℂ) ^ l), ← cpow_add _ _ (ofReal_ne_zero.2 hc.ne'),
      show l + ((2 * m : ℕ) : ℂ) = l + 2 * m + 1 - 1 by push_cast; ring]
    norm_num
    ring
  rw [← hsum.tsum_eq, dlmf_10_8_3 μ ν hz, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hmom k]
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl : -1 < μ.re + ν.re := by simpa [l] using h
  have hk1 : 0 < (μ + ν + k + 1).re := by simp; linarith
  have hka : 0 < (l + 2 * k + 1).re := by simp only [l]; simp; linarith
  have ha0 : l + 2 * k + 1 ≠ 0 := fun h0 => by rw [h0, zero_re] at hka; exact lt_irrefl 0 hka
  have e1 : (ascPochhammer ℂ k).eval (μ + ν + k + 1) = Gamma (l + 2 * k + 1) / Gamma (μ + ν + k + 1) := by
    rw [dlmf_5_2_5 (not_mem_gammaPoles_of_re_pos hk1)]; congr 1; simp only [l]; ring
  have e2 : dlmfBeta (μ + k + 1) (ν + k + 1) =
      Gamma (μ + k + 1) * Gamma (ν + k + 1) / ((l + 2 * k + 1) * Gamma (l + 2 * k + 1)) := by
    rw [dlmfBeta, show μ + k + 1 + (ν + k + 1) = (l + 2 * k + 1) + 1 by simp only [l]; ring,
      Complex.Gamma_add_one (l + 2 * k + 1) ha0]
  have e3 : (2 : ℂ) ^ (l + 2 * k + 1) = 2 ^ l * 2 ^ (2 * k + 1) := by
    rw [show l + 2 * (k : ℂ) + 1 = l + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_add (x := 2) l _ two_ne_zero, cpow_natCast]
  rw [e1, e2, e3, besselC, show z / 2 = 1 / 2 * z by ring]
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hG1 : Gamma (μ + ν + k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hk1
  have hG2 : Gamma (l + 2 * k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hka
  have h2l : (2 : ℂ) ^ l ≠ 0 := by simp
  rw [show (-(1 / 4 * z ^ 2)) ^ k = (-1) ^ k * (z ^ 2) ^ k / 4 ^ k by
      rw [show -(1 / 4 * z ^ 2) = (-1) * z ^ 2 / 4 by ring, div_pow, mul_pow],
    show (2 : ℂ) ^ (2 * k + 1) = 2 * 4 ^ k by rw [pow_succ, pow_mul]; norm_num; ring,
    show (1 / 2 * z) ^ (μ + ν) = (1 / 2 * z) ^ l from rfl]
  generalize (1 / 2 * z) ^ l = Q
  generalize Gamma (μ + k + 1) = A
  generalize Gamma (ν + k + 1) = B
  generalize Gamma (l + 2 * k + 1) = G at hG2 ⊢
  generalize Gamma (μ + ν + k + 1) = H at hG1 ⊢
  generalize (2 : ℂ) ^ l = P at h2l ⊢
  by_cases hAB : A * B = 0
  · rcases mul_eq_zero.1 hAB with hA | hB
    · simp [hA]
    · simp [hB]
  · obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hAB
    field_simp

end Azurite.DLMF
