/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Sonine
public import Azurite.Texts.DLMF.Chapter8.Section15
public import Azurite.Texts.DLMF.Chapter1.Section14TableFourier

@[expose] public section

/-!
# DLMF §10.22(ii): products of two power series in `sin θ` and `cos θ`; 10.22.26

`hasSum_integral_sin_cos_series` integrates
`(∑ α_j (U sin^{2r}θ)^j) sin^{2a−1}θ · (∑ β_k (V cos^{2r}θ)^k) cos^{2b−1}θ` over `[0, ½π]` termwise
over `ℕ × ℕ` (dominated convergence with a countable index); the `(j, k)` term is
`α_j U^j β_k V^k · ½B(a + rj, b + rk)` (5.12.2). For 10.22.26 (`r = 1`) the antidiagonal sums collapse
by the binomial theorem to the series of `J_{μ+ν+1}((ζ² + z²)^{1/2})`.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat Interval

namespace Azurite.DLMF

theorem ofReal_pow_mul_cpow_shift {s : ℝ} (hs : 0 < s) (r j : ℕ) (a : ℂ) :
    (s : ℂ) ^ (2 * r * j) * (s : ℂ) ^ (2 * a - 1) = (s : ℂ) ^ (2 * (a + r * j) - 1) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [← cpow_natCast, ← cpow_add _ _ hs0]
  congr 1; push_cast; ring

theorem series_term_shift {s : ℝ} (hs : 0 < s) (α : ℕ → ℂ) (U : ℂ) (r j : ℕ) (a : ℂ) :
    α j * (U * (s : ℂ) ^ (2 * r)) ^ j * (s : ℂ) ^ (2 * a - 1) =
      α j * U ^ j * (s : ℂ) ^ (2 * (a + r * j) - 1) := by
  rw [← ofReal_pow_mul_cpow_shift hs r j a, mul_pow, ← pow_mul]; ring

/-- Termwise integration of a product of power series in `sin^{2r}θ` and `cos^{2r}θ`. -/
theorem hasSum_integral_sin_cos_series {α β : ℕ → ℂ} (hα : IsEntireCoeff α) (hβ : IsEntireCoeff β)
    (r : ℕ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (U V : ℂ) :
    HasSum (fun x : ℕ × ℕ => α x.1 * U ^ x.1 * (β x.2 * V ^ x.2) *
      (1 / 2 * dlmfBeta (a + r * x.1) (b + r * x.2)))
      (∫ θ in (0 : ℝ)..(π / 2), pseries α (U * (Real.sin θ : ℂ) ^ (2 * r)) *
        (Real.sin θ : ℂ) ^ (2 * a - 1) *
          (pseries β (V * (Real.cos θ : ℂ) ^ (2 * r)) * (Real.cos θ : ℂ) ^ (2 * b - 1))) := by
  have hπ := Real.pi_pos
  set F : ℕ × ℕ → ℝ → ℂ := fun x θ => α x.1 * U ^ x.1 * (β x.2 * V ^ x.2) *
    ((Real.sin θ : ℂ) ^ (2 * (a + r * x.1) - 1) * (Real.cos θ : ℂ) ^ (2 * (b + r * x.2) - 1))
  set F0 : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) ^ (2 * a - 1) * (Real.cos θ : ℂ) ^ (2 * b - 1)
  have hF0 : IntervalIntegrable F0 volume 0 (π / 2) := intervalIntegrable_sin_cos_cpow ha hb
  set bound : ℕ × ℕ → ℝ → ℝ := fun x θ =>
    (‖α x.1‖ * ‖U‖ ^ x.1) * (‖β x.2‖ * ‖V‖ ^ x.2) * ‖F0 θ‖
  have hSα : Summable fun j => ‖α j‖ * ‖U‖ ^ j := hα _ (norm_nonneg _)
  have hSβ : Summable fun k => ‖β k‖ * ‖V‖ ^ k := hβ _ (norm_nonneg _)
  have hSαβ : Summable fun x : ℕ × ℕ => (‖α x.1‖ * ‖U‖ ^ x.1) * (‖β x.2‖ * ‖V‖ ^ x.2) :=
    hSα.mul_of_nonneg hSβ (fun _ => by positivity) (fun _ => by positivity)
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → θ ∈ Ioo (0 : ℝ) (π / 2) := by
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hsc : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.sin θ ∧ 0 < Real.cos θ := fun θ hθ =>
    ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩⟩
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π / 2) (F := F)
    (f := fun θ => pseries α (U * (Real.sin θ : ℂ) ^ (2 * r)) * (Real.sin θ : ℂ) ^ (2 * a - 1) *
      (pseries β (V * (Real.cos θ : ℂ) ^ (2 * r)) * (Real.cos θ : ℂ) ^ (2 * b - 1))) bound
    (fun x => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [F]
      fun_prop)
    (fun x => by
      filter_upwards [hae] with θ hθ hθ'
      obtain ⟨hs, hc⟩ := hsc θ (hθ hθ')
      simp only [F, bound, F0]
      simp only [norm_mul, norm_pow]
      rw [norm_cpow_eq_rpow_re_of_pos hs (2 * (a + r * x.1) - 1),
        norm_cpow_eq_rpow_re_of_pos hc (2 * (b + r * x.2) - 1),
        norm_cpow_eq_rpow_re_of_pos hs (2 * a - 1), norm_cpow_eq_rpow_re_of_pos hc (2 * b - 1)]
      have h1 : Real.sin θ ^ (2 * (a + r * x.1) - 1).re ≤ Real.sin θ ^ (2 * a - 1).re :=
        Real.rpow_le_rpow_of_exponent_ge hs (Real.sin_le_one θ) (by simp; positivity)
      have h2 : Real.cos θ ^ (2 * (b + r * x.2) - 1).re ≤ Real.cos θ ^ (2 * b - 1).re :=
        Real.rpow_le_rpow_of_exponent_ge hc (Real.cos_le_one θ) (by simp; positivity)
      gcongr)
    (Eventually.of_forall fun θ _ => hSαβ.mul_right _)
    (by
      simp only [bound]
      have : (fun θ : ℝ => ∑' x : ℕ × ℕ, (‖α x.1‖ * ‖U‖ ^ x.1) * (‖β x.2‖ * ‖V‖ ^ x.2) * ‖F0 θ‖) =
          fun θ => (∑' x : ℕ × ℕ, (‖α x.1‖ * ‖U‖ ^ x.1) * (‖β x.2‖ * ‖V‖ ^ x.2)) * ‖F0 θ‖ :=
        funext fun θ => by rw [tsum_mul_right]
      rw [this]
      exact hF0.norm.const_mul _)
    (by
      filter_upwards [hae] with θ hθ hθ'
      obtain ⟨hs, hc⟩ := hsc θ (hθ hθ')
      set us := U * (Real.sin θ : ℂ) ^ (2 * r)
      set vc := V * (Real.cos θ : ℂ) ^ (2 * r)
      have h1 : HasSum (fun j => α j * U ^ j * (Real.sin θ : ℂ) ^ (2 * (a + r * j) - 1))
          (pseries α us * (Real.sin θ : ℂ) ^ (2 * a - 1)) :=
        ((hα.summable us).hasSum.mul_right _).congr_fun fun j => (series_term_shift hs α U r j a).symm
      have h2 : HasSum (fun k => β k * V ^ k * (Real.cos θ : ℂ) ^ (2 * (b + r * k) - 1))
          (pseries β vc * (Real.cos θ : ℂ) ^ (2 * b - 1)) :=
        ((hβ.summable vc).hasSum.mul_right _).congr_fun fun k => (series_term_shift hc β V r k b).symm
      have n1 : Summable fun j => ‖α j * U ^ j * (Real.sin θ : ℂ) ^ (2 * (a + r * j) - 1)‖ := by
        refine ((hα ‖us‖ (norm_nonneg _)).mul_right ‖(Real.sin θ : ℂ) ^ (2 * a - 1)‖).congr fun j => ?_
        rw [← series_term_shift hs α U r j a]; simp only [us, norm_mul, norm_pow]
      have n2 : Summable fun k => ‖β k * V ^ k * (Real.cos θ : ℂ) ^ (2 * (b + r * k) - 1)‖ := by
        refine ((hβ ‖vc‖ (norm_nonneg _)).mul_right ‖(Real.cos θ : ℂ) ^ (2 * b - 1)‖).congr fun k => ?_
        rw [← series_term_shift hc β V r k b]; simp only [vc, norm_mul, norm_pow]
      have hp := h1.mul h2 (summable_mul_of_summable_norm n1 n2)
      convert hp using 1
      funext x; simp only [F]; ring)
  refine hsum.congr_fun fun x => ?_
  simp only [F]
  rw [intervalIntegral.integral_const_mul,
    dlmf_5_12_2 (by simp; positivity) (by simp; positivity)]

/-- `(X^{1/2})^λ = X^{λ/2}` (principal branches). -/
theorem cpow_half_cpow (X lam : ℂ) : (X ^ (1 / 2 : ℂ)) ^ lam = X ^ (lam / 2) := by
  have h1 : -π < (log X * (1 / 2)).im := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_im, ofReal_re, ofReal_im, mul_zero,
      zero_add, log_im]
    linarith [neg_pi_lt_arg X, Real.pi_pos]
  have h2 : (log X * (1 / 2)).im ≤ π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_im, ofReal_re, ofReal_im, mul_zero,
      zero_add, log_im]
    linarith [arg_le_pi X, Real.pi_pos]
  rw [← cpow_mul _ h1 h2]; congr 1; ring

/-- **DLMF 10.22.26**: for `ℜμ, ℜν > −1` (`z, ζ ≠ 0`, `ζ² + z² ≠ 0`),
`∫_0^{π/2} J_μ(z sin θ) J_ν(ζ cos θ) sin^{μ+1}θ cos^{ν+1}θ dθ =
z^μ ζ^ν J_{μ+ν+1}((ζ² + z²)^{1/2}) / (ζ² + z²)^{½(μ+ν+1)}`. -/
theorem dlmf_10_22_26 {μ ν : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re) {z ζ : ℂ}
    (hX : ζ ^ 2 + z ^ 2 ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * besselJ ν (ζ * Real.cos θ) *
      (Real.sin θ : ℂ) ^ (μ + 1) * (Real.cos θ : ℂ) ^ (ν + 1) =
      z ^ μ * ζ ^ ν * besselJ (μ + ν + 1) ((ζ ^ 2 + z ^ 2) ^ (1 / 2 : ℂ)) /
        (ζ ^ 2 + z ^ 2) ^ ((μ + ν + 1) / 2) := by
  have hπ := Real.pi_pos
  set u : ℂ := 1 / 4 * z ^ 2
  set v : ℂ := 1 / 4 * ζ ^ 2
  set lam := μ + ν + 1
  have hS := hasSum_integral_sin_cos_series (besselC_entire μ) (besselC_entire ν) 1
    (a := μ + 1) (b := ν + 1) (by simp; linarith) (by simp; linarith) u v
  -- the integrand
  have hint : ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * besselJ ν (ζ * Real.cos θ) *
      (Real.sin θ : ℂ) ^ (μ + 1) * (Real.cos θ : ℂ) ^ (ν + 1) =
      (1 / 2 * z) ^ μ * (1 / 2 * ζ) ^ ν * ∫ θ in (0 : ℝ)..(π / 2),
        pseries (besselC μ) (u * (Real.sin θ : ℂ) ^ (2 * 1)) * (Real.sin θ : ℂ) ^ (2 * (μ + 1) - 1) *
          (pseries (besselC ν) (v * (Real.cos θ : ℂ) ^ (2 * 1)) *
            (Real.cos θ : ℂ) ^ (2 * (ν + 1) - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩
    have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hc0 : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE,
      show 1 / 2 * (z * (Real.sin θ : ℂ)) = (Real.sin θ : ℂ) * (1 / 2 * z) by ring,
      show 1 / 2 * (ζ * (Real.cos θ : ℂ)) = (Real.cos θ : ℂ) * (1 / 2 * ζ) by ring,
      ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hc]
    unfold besselE pseries
    rw [show 1 / 4 * (z * (Real.sin θ : ℂ)) ^ 2 = u * (Real.sin θ : ℂ) ^ (2 * 1) by simp only [u]; ring,
      show 1 / 4 * (ζ * (Real.cos θ : ℂ)) ^ 2 = v * (Real.cos θ : ℂ) ^ (2 * 1) by simp only [v]; ring,
      show (2 : ℂ) * (μ + 1) - 1 = μ + (μ + 1) by ring, show (2 : ℂ) * (ν + 1) - 1 = ν + (ν + 1) by ring,
      cpow_add μ (μ + 1) hs0, cpow_add ν (ν + 1) hc0]
    ring
  rw [hint, ← hS.tsum_eq, hS.summable.tsum_prod' fun j => hS.summable.prod_factor j,
    tsum_tsum_eq_tsum_antidiagonal hS.summable]
  -- the antidiagonal sums
  have hdiag : ∀ n : ℕ, ∑ x ∈ antidiagonal n, besselC μ x.1 * u ^ x.1 * (besselC ν x.2 * v ^ x.2) *
      (1 / 2 * dlmfBeta (μ + 1 + ((1 : ℕ) : ℂ) * x.1) (ν + 1 + ((1 : ℕ) : ℂ) * x.2)) =
      1 / 2 * (besselC lam n * (u + v) ^ n) := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG1 : Gamma (μ + j + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG2 : Gamma (ν + ((n - j : ℕ) : ℂ) + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hG3 : Gamma (lam + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      simp only [lam]; simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hc : ((n.choose j : ℕ) : ℂ) * (j ! : ℂ) * ((n - j) ! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hfj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hfk : ((n - j) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hch : ((n.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
    have hsign : (-1 : ℂ) ^ j * (-1) ^ (n - j) = (-1) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hjn]
    unfold besselC dlmfBeta
    simp only [Nat.cast_one, one_mul]
    rw [show μ + 1 + j = μ + j + 1 by ring, show ν + 1 + ((n - j : ℕ) : ℂ) = ν + ((n - j : ℕ) : ℂ) + 1 by ring,
      show μ + j + 1 + (ν + ((n - j : ℕ) : ℂ) + 1) = lam + n + 1 by
        simp only [lam]; push_cast [Nat.cast_sub hjn]; ring, ← hc, ← hsign]
    field_simp
  simp only [hdiag]
  -- the target series
  set X := ζ ^ 2 + z ^ 2
  set w := X ^ (1 / 2 : ℂ)
  have hw2 : 1 / 4 * w ^ 2 = u + v := by simp only [w, cpow_half_sq, X, u, v]; ring
  have hY : ∀ e : ℂ, X ^ e ≠ 0 := fun e => by
    rw [cpow_def_of_ne_zero hX]; exact Complex.exp_ne_zero _
  rw [besselJ_eq_mul_besselE]
  unfold besselE
  rw [hw2, tsum_mul_left]
  rw [show (1 / 2 : ℂ) * w = ((1 / 2 : ℝ) : ℂ) * w by norm_num,
    ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2), cpow_half_cpow,
    show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by norm_num,
    show (1 / 2 : ℂ) * ζ = ((1 / 2 : ℝ) : ℂ) * ζ by norm_num,
    ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2),
    ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2),
    show lam = μ + ν + 1 from rfl, cpow_add _ _ (by norm_num), cpow_add _ _ (by norm_num), cpow_one]
  field_simp [hY]
  push_cast
  ring

end Azurite.DLMF
