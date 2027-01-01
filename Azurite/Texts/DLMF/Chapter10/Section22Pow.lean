/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Prod

@[expose] public section

/-!
# DLMF 10.22.10: `∫_0^x t^μ J_ν(t) dt`

With `a = (ν − μ + 1)/2`, `b = (ν + μ + 1)/2` (`ℜb > 0`): `b t^μJ_ν = (ν + 1)(t^μJ_{ν+1})′ + a t^μJ_{ν+2}`
(10.6.1–2, no division by `ν + 1`), so `I(ν) = ((ν+1)/b)x^μJ_{ν+1}(x) + (a/b)I(ν + 2)` for
`I(ν) = ∫_0^x t^μJ_ν`. Iterating gives the series with coefficients `∏_{j<k}(a+j)/(b+j)`
(`dlmf_10_22_10_prod`, all `μ, ν` with `ℜ(μ + ν + 1) > 0`), which equal `Γ(a+k)Γ(b)/(Γ(a)Γ(b+k))`
when `a ∉ −ℕ` (**10.22.10**, `dlmf_10_22_10`); for `a ∈ −ℕ` DLMF's `Γ(a + k)/Γ(a)` must be read as
the Pochhammer symbol `(a)_k`.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Nat

namespace Azurite.DLMF

theorem norm_cpow_ofReal_pos {t : ℝ} (ht : 0 < t) (μ : ℂ) : ‖(t : ℂ) ^ μ‖ = t ^ μ.re :=
  norm_cpow_eq_rpow_re_of_pos ht μ

theorem hasDerivAt_cpow_ofReal (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ μ) (μ * (t : ℂ) ^ (μ - 1)) t :=
  (hasDerivAt_cpow_id μ (ofReal_mem_slitPlane.2 ht)).comp_ofReal

/-- `‖t^μJ_ρ(t)‖ ≤ C 2^{−ℜρ} t^{ℜ(μ+ρ)} e^{x²/4}` on `(0, x]`. -/
theorem norm_cpow_mul_besselJ_le {ρ : ℂ} {C : ℝ} (hC : ∀ k : ℕ, ‖(Gamma (ρ + k + 1))⁻¹‖ ≤ C)
    (μ : ℂ) {x t : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    ‖(t : ℂ) ^ μ * besselJ ρ (t : ℂ)‖ ≤
      C * (1 / 2) ^ ρ.re * Real.exp (x ^ 2 / 4) * t ^ (μ + ρ).re := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [norm_mul, norm_cpow_ofReal_pos ht]
  have h1 := norm_besselJ_ofReal_le hC ht
  have he : Real.exp (t ^ 2 / 4) ≤ Real.exp (x ^ 2 / 4) := Real.exp_le_exp.2 (by nlinarith)
  calc t ^ μ.re * ‖besselJ ρ (t : ℂ)‖ ≤ t ^ μ.re * (C * (t / 2) ^ ρ.re * Real.exp (x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left he (by positivity)))
          (by positivity)
    _ = _ := by
        rw [add_re, Real.rpow_add ht, Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow]
        ring

/-- `t ↦ t^μJ_ρ(t)` is integrable on `[0, x]` when `ℜ(μ + ρ) > −1`. -/
theorem intervalIntegrable_cpow_mul_besselJ {μ ρ : ℂ} (h : -1 < (μ + ρ).re) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ μ * besselJ ρ (t : ℂ)) volume 0 x := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound ρ
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 / 2) ^ ρ.re * Real.exp (x ^ 2 / 4) *
      t ^ (μ + ρ).re) volume 0 x := (intervalIntegrable_rpow' h).const_mul _
  refine hg.mono_fun ?_ ?_
  · rw [uIoc_of_le hx]
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
    have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht.1
    exact (((hasDerivAt_cpow_ofReal μ ht.1).continuousAt).mul
      (continuousAt_besselJ_ofReal ρ ht.1)).continuousWithinAt
  · rw [uIoc_of_le hx]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := ht.1; positivity)]
    exact norm_cpow_mul_besselJ_le hC μ ht.1 ht.2

theorem cpow_mul_besselJ_zero {μ ρ : ℂ} (h : 0 < (μ + ρ).re) : (0 : ℂ) ^ μ * besselJ ρ 0 = 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    have hρ : ρ ≠ 0 := by intro h'; rw [h'] at h; simp at h
    rw [besselJ_zero_arg hρ, mul_zero]
  · rw [zero_cpow hμ, zero_mul]

/-- `t ↦ t^μJ_ρ(t)` is continuous on `[0, x]` when `ℜ(μ + ρ) > 0`. -/
theorem continuousOn_cpow_mul_besselJ_Icc {μ ρ : ℂ} (h : 0 < (μ + ρ).re) (x : ℝ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ μ * besselJ ρ (t : ℂ)) (Icc 0 x) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound ρ
    rw [ContinuousWithinAt, ofReal_zero, cpow_mul_besselJ_zero h]
    refine squeeze_zero_norm' (a := fun t : ℝ => C * (1 / 2) ^ ρ.re * Real.exp (x ^ 2 / 4) *
      t ^ (μ + ρ).re) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rcases eq_or_lt_of_le hs.1 with h' | h'
      · subst h'; rw [ofReal_zero, cpow_mul_besselJ_zero h, norm_zero, Real.zero_rpow h.ne']
        simp
      · exact norm_cpow_mul_besselJ_le hC μ h' hs.2
    · have : Tendsto (fun t : ℝ => C * (1 / 2) ^ ρ.re * Real.exp (x ^ 2 / 4) * t ^ (μ + ρ).re)
          (𝓝 0) (𝓝 (C * (1 / 2) ^ ρ.re * Real.exp (x ^ 2 / 4) * 0 ^ (μ + ρ).re)) :=
        tendsto_const_nhds.mul ((continuous_id.rpow_const fun _ => Or.inr h.le).tendsto 0)
      rw [Real.zero_rpow h.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · exact (((hasDerivAt_cpow_ofReal μ h0).continuousAt).mul
      (continuousAt_besselJ_ofReal ρ h0)).continuousWithinAt

/-- **The step**: `b I(ν) = (ν + 1)x^μJ_{ν+1}(x) + a I(ν + 2)`, `a = (ν−μ+1)/2`, `b = (ν+μ+1)/2`. -/
theorem integral_cpow_besselJ_step {μ ν : ℂ} (h : 0 < (μ + ν + 1).re) {x : ℝ} (hx : 0 ≤ x) :
    (ν + μ + 1) / 2 * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ ν (t : ℂ) =
      (ν + 1) * ((x : ℂ) ^ μ * besselJ (ν + 1) (x : ℂ)) +
        (ν - μ + 1) / 2 * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ (ν + 2) (t : ℂ) := by
  have h1 : 0 < (μ + (ν + 1)).re := by rw [← add_assoc]; exact h
  have hi0 := intervalIntegrable_cpow_mul_besselJ (μ := μ) (ρ := ν) (by simp at h ⊢; linarith) hx
  have hi2 := intervalIntegrable_cpow_mul_besselJ (μ := μ) (ρ := ν + 2) (by simp at h ⊢; linarith) hx
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => (ν + 1) * ((t : ℂ) ^ μ * besselJ (ν + 1) (t : ℂ)))
      ((ν + μ + 1) / 2 * ((t : ℂ) ^ μ * besselJ ν (t : ℂ)) -
        (ν - μ + 1) / 2 * ((t : ℂ) ^ μ * besselJ (ν + 2) (t : ℂ))) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    refine (((hasDerivAt_cpow_ofReal μ ht.1).mul
      (hasDerivAt_besselJ_ofReal_sub (ν + 1) ht.1)).const_mul (ν + 1)).congr_deriv ?_
    have hr := besselJ_rec (ν + 1) hs
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hr
    rw [show ν + 1 - 1 = ν by ring, cpow_sub_one_eq_div hs]
    have e : besselJ (ν + 2) (t : ℂ) = 2 * (ν + 1) / t * besselJ (ν + 1) t - besselJ ν t := by
      linear_combination hr
    rw [e]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (ν + μ + 1) / 2 * ((t : ℂ) ^ μ * besselJ ν (t : ℂ)) -
      (ν - μ + 1) / 2 * ((t : ℂ) ^ μ * besselJ (ν + 2) (t : ℂ))) volume 0 x :=
    (hi0.const_mul _).sub (hi2.const_mul _)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx
    ((continuousOn_cpow_mul_besselJ_Icc h1 x).const_smul (ν + 1)) hF hint
  rw [integral_sub (hi0.const_mul _) (hi2.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hFTC
  simp only [Pi.smul_apply, smul_eq_mul, ofReal_zero, cpow_mul_besselJ_zero h1, mul_zero,
    sub_zero] at hFTC
  linear_combination hFTC

/-- `‖t^μJ_{ν+m}(t)‖ ≤ K(x/2)^m/(m − N)!` on `(0, x]` for `m ≥ N` (`ℜ(μ + ν) > −1`). -/
theorem norm_cpow_besselJ_shift_le {μ ν : ℂ} (h : -1 < (μ + ν).re) {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, N ≤ m → ∀ t ∈ Ioc 0 x,
      ‖(t : ℂ) ^ μ * besselJ (ν + m) (t : ℂ)‖ ≤ K * ((x / 2) ^ m / (m - N)!) := by
  obtain ⟨N₀, B, hB0, hB⟩ := norm_besselJ_shift_le ν
  set N := max N₀ 1
  refine ⟨N, B * Real.exp (x ^ 2 / 4) * 2 ^ μ.re * (x / 2) ^ (μ.re + ν.re), by positivity,
    fun m hm t ht => ?_⟩
  have hm0 : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have ht0 := ht.1
  have h1 := hB m hm0 t ht0
  rw [norm_mul, norm_cpow_ofReal_pos ht0]
  have hre : 0 ≤ μ.re + (ν.re + m) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    simp at h; linarith
  have hpow : t ^ μ.re * (t / 2) ^ (ν.re + m) = 2 ^ μ.re * (t / 2) ^ (μ.re + (ν.re + m)) := by
    have e : t ^ μ.re = 2 ^ μ.re * (t / 2) ^ μ.re := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    rw [e, mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < t / 2)]
  have hle : (t / 2) ^ (μ.re + (ν.re + m)) ≤ (x / 2) ^ (μ.re + (ν.re + m)) :=
    Real.rpow_le_rpow (by positivity) (by linarith [ht.2]) hre
  have hsplit : (x / 2) ^ (μ.re + (ν.re + m)) = (x / 2) ^ (μ.re + ν.re) * (x / 2) ^ m := by
    rw [show μ.re + (ν.re + m) = (μ.re + ν.re) + m by ring, Real.rpow_add (by positivity),
      Real.rpow_natCast]
  have hf : ((m - N₀)! : ℝ) ≥ (m - N)! := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfN : (0 : ℝ) < (m - N)! := by exact_mod_cast Nat.factorial_pos _
  have he : Real.exp (t ^ 2 / 4) ≤ Real.exp (x ^ 2 / 4) := Real.exp_le_exp.2 (by nlinarith [ht.2])
  calc t ^ μ.re * ‖besselJ (ν + m) (t : ℂ)‖ ≤
      t ^ μ.re * (B / (m - N₀)! * (t / 2) ^ (ν.re + m) * Real.exp (x ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left he (by positivity)))
          (by positivity)
    _ ≤ t ^ μ.re * (B / (m - N)! * (t / 2) ^ (ν.re + m) * Real.exp (x ^ 2 / 4)) := by
        gcongr
    _ = B * Real.exp (x ^ 2 / 4) / (m - N)! * (t ^ μ.re * (t / 2) ^ (ν.re + m)) := by ring
    _ = B * Real.exp (x ^ 2 / 4) / (m - N)! * (2 ^ μ.re * (t / 2) ^ (μ.re + (ν.re + m))) := by
        rw [hpow]
    _ ≤ B * Real.exp (x ^ 2 / 4) / (m - N)! * (2 ^ μ.re * (x / 2) ^ (μ.re + (ν.re + m))) := by
        gcongr
    _ = _ := by rw [hsplit]; ring

/-- `|(a + j)/(b + j)| ≤ L := max 1 (‖a‖/ℜb)` (`ℜb > 0`). -/
theorem norm_div_add_nat_le {a b : ℂ} (hb : 0 < b.re) (j : ℕ) :
    ‖(a + j) / (b + j)‖ ≤ max 1 (‖a‖ / b.re) := by
  have hbj : 0 < (b + j).re := by simp; positivity
  have hn : (b + j).re ≤ ‖b + j‖ := re_le_norm _
  rw [norm_div, div_le_iff₀ (hbj.trans_le hn)]
  have h1 : ‖a + j‖ ≤ ‖a‖ + j := by
    refine (norm_add_le _ _).trans ?_; rw [Complex.norm_natCast]
  have h2 : ‖a‖ ≤ max 1 (‖a‖ / b.re) * b.re := by
    rw [← div_le_iff₀ hb]; exact le_max_right _ _
  have h3 : (j : ℝ) ≤ max 1 (‖a‖ / b.re) * j := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have : (b + j).re = b.re + j := by simp
  calc ‖a + j‖ ≤ ‖a‖ + j := h1
    _ ≤ max 1 (‖a‖ / b.re) * b.re + max 1 (‖a‖ / b.re) * j := add_le_add h2 h3
    _ = max 1 (‖a‖ / b.re) * (b + j).re := by rw [this]; ring
    _ ≤ max 1 (‖a‖ / b.re) * ‖b + j‖ := by gcongr

/-- **DLMF 10.22.10, product form**: with `a = (ν − μ + 1)/2`, `b = (ν + μ + 1)/2`,
`∫_0^x t^μJ_ν = ∑_k (∏_{j<k}(a+j)/(b+j)) ((ν+2k+1)/(b+k)) x^μJ_{ν+2k+1}(x)` (`ℜ(μ + ν + 1) > 0`). -/
theorem dlmf_10_22_10_prod {μ ν : ℂ} (h : 0 < (μ + ν + 1).re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (∏ j ∈ Finset.range k, ((ν - μ + 1) / 2 + j) / ((ν + μ + 1) / 2 + j)) *
        ((ν + 2 * k + 1) / ((ν + μ + 1) / 2 + k)) * ((x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ)))
      (∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ ν (t : ℂ)) := by
  set a := (ν - μ + 1) / 2
  set b := (ν + μ + 1) / 2
  have hb : 0 < b.re := by simp only [b]; simp at h ⊢; linarith
  have hbk : ∀ k : ℕ, b + k ≠ 0 := fun k h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set I : ℂ → ℂ := fun ρ' => ∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ ρ' (t : ℂ)
  set c : ℕ → ℂ := fun k => ∏ j ∈ Finset.range k, (a + j) / (b + j)
  -- one step at `ν + 2k`
  have hstep : ∀ k : ℕ, I (ν + 2 * k) = (ν + 2 * k + 1) / (b + k) * ((x : ℂ) ^ μ *
      besselJ (ν + 2 * k + 1) (x : ℂ)) + (a + k) / (b + k) * I (ν + 2 * (k + 1)) := by
    intro k
    have h1 : 0 < (μ + (ν + 2 * k) + 1).re := by
      simp at h ⊢; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := integral_cpow_besselJ_step h1 hx.le
    simp only [I]
    rw [show ν + 2 * ((k : ℂ) + 1) = ν + 2 * k + 2 by ring]
    have e1 : (ν + 2 * k + μ + 1) / 2 = b + k := by simp only [b]; ring
    have e2 : (ν + 2 * k - μ + 1) / 2 = a + k := by simp only [a]; ring
    rw [e1, e2] at this
    field_simp [hbk k]
    linear_combination this
  have hpart : ∀ n : ℕ, I ν = ∑ k ∈ Finset.range n, c k * ((ν + 2 * k + 1) / (b + k)) *
      ((x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ)) + c n * I (ν + 2 * n) := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hstep n]
      simp only [c, Finset.prod_range_succ]
      push_cast
      ring
  -- bounds
  set L := max 1 (‖a‖ / b.re)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hc : ∀ k : ℕ, ‖c k‖ ≤ L ^ k := by
    intro k
    simp only [c]
    rw [norm_prod]
    calc ∏ j ∈ Finset.range k, ‖(a + j) / (b + j)‖ ≤ ∏ _j ∈ Finset.range k, L :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_div_add_nat_le hb j)
      _ = L ^ k := by simp
  obtain ⟨N, K, hK0, hK⟩ := norm_cpow_besselJ_shift_le (μ := μ) (ν := ν) (by simp at h ⊢; linarith) hx
  set r := L * (x / 2)
  have hr0 : 0 ≤ r := by positivity
  have hsr := summable_pow_div_factorial_sub r N
  -- tail
  have htail : Tendsto (fun n : ℕ => c n * I (ν + 2 * n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
    have hq := (hsr.tendsto_atTop_zero.comp h2)
    refine squeeze_zero_norm' (a := fun n : ℕ => x * K * (r ^ (2 * n) / (2 * n - N)!)) ?_ ?_
    · filter_upwards [h2.eventually (eventually_ge_atTop N)] with n hn
      have hI := norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t : ℝ =>
        (t : ℂ) ^ μ * besselJ (ν + ((2 * n : ℕ) : ℂ)) (t : ℂ))
        (C := K * ((x / 2) ^ (2 * n) / (2 * n - N)!)) (fun t ht => by
          rw [uIoc_of_le hx.le] at ht; exact hK (2 * n) hn t ht)
      rw [sub_zero, abs_of_pos hx] at hI
      have e : I (ν + 2 * n) = ∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ (ν + ((2 * n : ℕ) : ℂ)) (t : ℂ) := by
        simp only [I]; push_cast; rfl
      rw [norm_mul, e]
      have hLn : L ^ n ≤ L ^ (2 * n) := pow_le_pow_right₀ hL1 (by omega)
      have hf : (0 : ℝ) < (2 * n - N)! := by exact_mod_cast Nat.factorial_pos _
      calc ‖c n‖ * ‖∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ (ν + ((2 * n : ℕ) : ℂ)) (t : ℂ)‖ ≤
          L ^ (2 * n) * (K * ((x / 2) ^ (2 * n) / (2 * n - N)!) * x) :=
            mul_le_mul ((hc n).trans hLn) hI (norm_nonneg _) (by positivity)
        _ = x * K * (r ^ (2 * n) / (2 * n - N)!) := by simp only [r]; rw [mul_pow]; ring
    · simpa using hq.const_mul (x * K)
  -- summability
  set M := (‖ν‖ + 1) / b.re + 2
  have hcoef : ∀ k : ℕ, ‖(ν + 2 * k + 1) / (b + k)‖ ≤ M := by
    intro k
    have hbj : 0 < (b + k).re := by simp; positivity
    have hn : (b + k).re ≤ ‖b + k‖ := re_le_norm _
    rw [norm_div, div_le_iff₀ (hbj.trans_le hn)]
    have h1 : ‖ν + 2 * k + 1‖ ≤ ‖ν‖ + 1 + 2 * k := by
      have a1 := norm_add_le (ν + 2 * k) 1
      have a2 := norm_add_le ν (2 * (k : ℂ))
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, Complex.norm_natCast] at a2
      rw [norm_one] at a1
      linarith
    have hre : (b + k).re = b.re + k := by simp
    have h2 : ‖ν‖ + 1 + 2 * k ≤ M * (b + k).re := by
      rw [hre]; simp only [M]; field_simp
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), norm_nonneg ν]
    exact h1.trans (h2.trans (by gcongr))
  have hsum : Summable fun k : ℕ => c k * ((ν + 2 * k + 1) / (b + k)) *
      ((x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ)) := by
    have hg := (hsr.mul_left (M * K)).comp_injective (i := fun k : ℕ => 2 * k + 1)
      (by intro a b h; simp only at h; omega)
    refine Summable.of_norm_bounded_eventually_nat hg ?_
    have h2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
    filter_upwards [h2.eventually (eventually_ge_atTop N)] with k hk
    simp only [Function.comp_apply]
    have hb' := hK (2 * k + 1) hk x ⟨hx, le_rfl⟩
    have hb'' : ‖(x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ)‖ ≤
        K * ((x / 2) ^ (2 * k + 1) / (2 * k + 1 - N)!) := by
      rw [show ν + 2 * (k : ℂ) + 1 = ν + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring]; exact hb'
    have hLk : L ^ k ≤ L ^ (2 * k + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hf : (0 : ℝ) < (2 * k + 1 - N)! := by exact_mod_cast Nat.factorial_pos _
    rw [norm_mul, norm_mul]
    calc ‖c k‖ * ‖(ν + 2 * k + 1) / (b + k)‖ * ‖(x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ)‖ ≤
        L ^ (2 * k + 1) * M * (K * ((x / 2) ^ (2 * k + 1) / (2 * k + 1 - N)!)) := by
          gcongr
          · exact (hc k).trans hLk
          · exact hcoef k
      _ = M * K * (r ^ (2 * k + 1) / (2 * k + 1 - N)!) := by simp only [r]; rw [mul_pow]; ring
  refine hasSum_of_summable_of_tendsto hsum ?_
  have : (fun n : ℕ => ∑ k ∈ Finset.range n, c k * ((ν + 2 * k + 1) / (b + k)) *
      ((x : ℂ) ^ μ * besselJ (ν + 2 * k + 1) (x : ℂ))) = fun n => I ν - c n * I (ν + 2 * n) := by
    funext n; rw [hpart n]; ring
  rw [this]
  simpa using (tendsto_const_nhds (x := I ν)).sub htail

/-- `∏_{j<k}(a+j)/(b+j) = Γ(a+k)Γ(b)/(Γ(a)Γ(b+k))` (`a ∉ −ℕ`, `ℜb > 0`). -/
theorem prod_ratio_eq_Gamma {a b : ℂ} (ha : ∀ m : ℕ, a ≠ -m) (hb : 0 < b.re) (k : ℕ) :
    ∏ j ∈ Finset.range k, (a + j) / (b + j) = Gamma (a + k) * Gamma b / (Gamma a * Gamma (b + k)) := by
  have hGa : Gamma a ≠ 0 := Complex.Gamma_ne_zero ha
  have hGb : ∀ j : ℕ, Gamma (b + j) ≠ 0 := fun j =>
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hbj : ∀ j : ℕ, b + j ≠ 0 := fun j h0 => by
    have := congrArg Complex.re h0; simp at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have haj : ∀ j : ℕ, a + j ≠ 0 := fun j h0 => ha j (by linear_combination h0)
  induction k with
  | zero =>
    have := hGb 0
    simp only [Nat.cast_zero, add_zero] at this ⊢
    simp only [Finset.range_zero, Finset.prod_empty]
    field_simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    rw [show a + ((k : ℂ) + 1) = (a + k) + 1 by ring, show b + ((k : ℂ) + 1) = (b + k) + 1 by ring,
      Complex.Gamma_add_one _ (haj k), Complex.Gamma_add_one _ (hbj k)]
    have := hGb k
    field_simp

/-- **DLMF 10.22.10**: `∫_0^x t^μJ_ν(t)dt = x^μ Γ(½ν+½μ+½)/Γ(½ν−½μ+½) ·
∑_k (ν+2k+1)Γ(½ν−½μ+½+k)/Γ(½ν+½μ+3/2+k) · J_{ν+2k+1}(x)` (`ℜ(μ + ν + 1) > 0`; and
`½ν − ½μ + ½ ∉ −ℕ`, where `Γ(½ν−½μ+½)` is finite — otherwise see `dlmf_10_22_10_prod`). -/
theorem dlmf_10_22_10 {μ ν : ℂ} (h : 0 < (μ + ν + 1).re) (ha : ∀ m : ℕ, ν / 2 - μ / 2 + 1 / 2 ≠ -m)
    {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (x : ℂ) ^ μ * Gamma (ν / 2 + μ / 2 + 1 / 2) / Gamma (ν / 2 - μ / 2 + 1 / 2) *
        ((ν + 2 * k + 1) * Gamma (ν / 2 - μ / 2 + 1 / 2 + k) / Gamma (ν / 2 + μ / 2 + 3 / 2 + k)) *
        besselJ (ν + 2 * k + 1) (x : ℂ))
      (∫ t in (0 : ℝ)..x, (t : ℂ) ^ μ * besselJ ν (t : ℂ)) := by
  have hb : 0 < ((ν + μ + 1) / 2).re := by simp at h ⊢; linarith
  have ha' : ∀ m : ℕ, (ν - μ + 1) / 2 ≠ -m := fun m h0 => ha m (by linear_combination h0)
  convert dlmf_10_22_10_prod h hx using 1
  funext k
  rw [prod_ratio_eq_Gamma ha' hb k]
  have e1 : ν / 2 + μ / 2 + 1 / 2 = (ν + μ + 1) / 2 := by ring
  have e2 : ν / 2 - μ / 2 + 1 / 2 = (ν - μ + 1) / 2 := by ring
  have e3 : ν / 2 + μ / 2 + 3 / 2 + k = (ν + μ + 1) / 2 + k + 1 := by ring
  rw [e1, e2, e3, Complex.Gamma_add_one _ (fun h0 => by
    have := congrArg Complex.re h0; have hb' := hb; simp at this hb'; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
  have hGa : Gamma ((ν - μ + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero ha'
  have hGb : Gamma ((ν + μ + 1) / 2 + k) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    have hb' := hb; simp at hb' ⊢; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hGb0 : Gamma ((ν + μ + 1) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb
  have hbk : (ν + μ + 1) / 2 + k ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; have hb' := hb; simp at this hb'; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  field_simp

end Azurite.DLMF
