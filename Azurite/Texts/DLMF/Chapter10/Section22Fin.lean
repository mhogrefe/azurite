/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Indef

@[expose] public section

/-!
# DLMF §10.22(ii): integrals over `[0, x]` (series and products)

Toolkit for `J_ν` on `[0, x]` (complex order): `‖1/Γ(ν + j + 1)‖ ≤ B/(j − N)!`
(`norm_inv_Gamma_shift`), `‖J_μ(t)‖ ≤ C(t/2)^{ℜμ}e^{t²/4}` (`norm_besselJ_ofReal_le`), integrability
on `[0, x]` for `ℜμ > −1`, continuity at `0` for `ℜμ > 0`, and
`∫_0^x (J_{μ−1} − J_{μ+1}) = 2J_μ(x)` (`integral_besselJ_sub`, from 10.6.1). Telescoping these
gives **10.22.8** and **10.22.9**.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `1/Γ` along `ν + ℕ` -/

/-- `‖1/Γ(ν + j + 1)‖ ≤ B/(j − N)!` for `j ≥ N`. -/
theorem norm_inv_Gamma_shift (ν : ℂ) : ∃ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, N ≤ j →
    ‖(Gamma (ν + j + 1))⁻¹‖ ≤ B / (j - N)! := by
  obtain ⟨B, hB⟩ := exists_norm_inv_Gamma_le ‖ν‖
  set N := ⌈‖ν‖⌉₊
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ν le_rfl N le_rfl)
  refine ⟨N, B, hB0, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => simpa using hB ν le_rfl N le_rfl
  | succ j hj ih =>
    have hνN : ‖ν‖ ≤ N := Nat.le_ceil _
    have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hn : (j + 1 - N : ℝ) ≤ ‖ν + j + 1‖ := by
      have := norm_sub_norm_le ((j : ℂ) + 1) (-ν)
      rw [norm_neg, sub_neg_eq_add, show (j : ℂ) + 1 + ν = ν + j + 1 by ring] at this
      have h2 : ‖(j : ℂ) + 1‖ = j + 1 := by
        rw [show (j : ℂ) + 1 = ((j + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hpos : (0 : ℝ) < j + 1 - N := by linarith
    have hne : ν + j + 1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; linarith
    have h := inv_Gamma_eq_mul_inv_Gamma_add_one (ν + j + 1)
    have e : (Gamma (ν + ((j + 1 : ℕ) : ℂ) + 1))⁻¹ = (Gamma (ν + j + 1))⁻¹ / (ν + j + 1) := by
      rw [h, show ν + ((j + 1 : ℕ) : ℂ) + 1 = ν + j + 1 + 1 by push_cast; ring]
      field_simp
    rw [e, norm_div, Nat.sub_add_comm hj, Nat.factorial_succ]
    have hf : (0 : ℝ) < (j - N)! := by exact_mod_cast Nat.factorial_pos _
    have hc : ((j - N + 1 : ℕ) : ℝ) = j + 1 - N := by push_cast [Nat.cast_sub hj]; ring
    rw [Nat.cast_mul, hc]
    calc ‖(Gamma (ν + j + 1))⁻¹‖ / ‖ν + j + 1‖ ≤ (B / (j - N)!) / (j + 1 - N) :=
          div_le_div₀ (by positivity) ih hpos hn
      _ = B / ((j + 1 - N) * (j - N)!) := by field_simp

/-- A uniform bound `‖1/Γ(μ + k + 1)‖ ≤ C` over `k`. -/
theorem exists_norm_inv_Gamma_bound (μ : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    ‖(Gamma (μ + k + 1))⁻¹‖ ≤ C := by
  obtain ⟨N, B, hB0, hB⟩ := norm_inv_Gamma_shift μ
  refine ⟨B + ∑ k ∈ Finset.range N, ‖(Gamma (μ + k + 1))⁻¹‖, by positivity, fun k => ?_⟩
  rcases lt_or_ge k N with h | h
  · have := Finset.single_le_sum (f := fun k : ℕ => ‖(Gamma (μ + k + 1))⁻¹‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 h)
    linarith
  · have h1 := hB k h
    have h2 : B / ((k - N)! : ℝ) ≤ B := div_le_self hB0 (Nat.one_le_cast.2 (Nat.factorial_pos _))
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range N) => norm_nonneg ((Gamma (μ + k + 1))⁻¹))
    linarith

/-! ### Bounds for `E_μ` and `J_μ` -/

theorem hasSum_exp_real (r : ℝ) : HasSum (fun n : ℕ => r ^ n / n !) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r

/-- `‖E_μ(z)‖ ≤ C e^{‖z‖²/4}` when `‖1/Γ(μ + k + 1)‖ ≤ C` for all `k`. -/
theorem norm_besselE_le {μ : ℂ} {C : ℝ} (hC : ∀ k : ℕ, ‖(Gamma (μ + k + 1))⁻¹‖ ≤ C) (z : ℂ) :
    ‖besselE μ z‖ ≤ C * Real.exp (‖z‖ ^ 2 / 4) := by
  have hs := (besselC_entire μ) (‖1 / 4 * z ^ 2‖) (norm_nonneg _)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  unfold besselE
  have hn : ‖1 / 4 * z ^ 2‖ = ‖z‖ ^ 2 / 4 := by
    rw [norm_mul, norm_pow]; norm_num; ring
  refine (norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_pow] using hs)).trans ?_
  have he := (hasSum_exp_real (‖z‖ ^ 2 / 4)).mul_left C
  refine (Summable.tsum_le_tsum (fun k => ?_) (by simpa [norm_mul, norm_pow] using hs)
    he.summable).trans_eq he.tsum_eq
  rw [norm_mul, norm_pow, hn, norm_besselC_le]
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  calc ‖(Gamma (μ + k + 1))⁻¹‖ / k ! * (‖z‖ ^ 2 / 4) ^ k ≤ C / k ! * (‖z‖ ^ 2 / 4) ^ k := by
        gcongr; exact hC k
    _ = C * ((‖z‖ ^ 2 / 4) ^ k / k !) := by ring

theorem besselJ_ofReal_eq_mul (μ : ℂ) (t : ℝ) :
    besselJ μ (t : ℂ) = ((t / 2 : ℝ) : ℂ) ^ μ * besselE μ t := by
  rw [besselJ_eq_mul_besselE]; congr 2; push_cast; ring

/-- `‖J_μ(t)‖ ≤ C(t/2)^{ℜμ}e^{t²/4}` for `t > 0`. -/
theorem norm_besselJ_ofReal_le {μ : ℂ} {C : ℝ} (hC : ∀ k : ℕ, ‖(Gamma (μ + k + 1))⁻¹‖ ≤ C)
    {t : ℝ} (ht : 0 < t) :
    ‖besselJ μ (t : ℂ)‖ ≤ C * (t / 2) ^ μ.re * Real.exp (t ^ 2 / 4) := by
  rw [besselJ_ofReal_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have := norm_besselE_le hC (t : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  calc (t / 2) ^ μ.re * ‖besselE μ t‖ ≤ (t / 2) ^ μ.re * (C * Real.exp (t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem besselJ_zero_arg {μ : ℂ} (hμ : μ ≠ 0) : besselJ μ 0 = 0 := by
  rw [besselJ_eq_mul_besselE, mul_zero, zero_cpow hμ, zero_mul]

theorem hasDerivAt_besselJ_ofReal_sub (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => besselJ μ (t : ℂ))
      (besselJ (μ - 1) t - μ / t * besselJ μ t) t := by
  have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht
  have h := (hasDerivAt_besselJ μ hs).comp_ofReal
  refine h.congr_deriv ?_
  rw [besselJ1_eq_sub μ (slitPlane_ne_zero hs)]

theorem continuousAt_besselJ_ofReal (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => besselJ μ (t : ℂ)) t :=
  (hasDerivAt_besselJ_ofReal_sub μ ht).continuousAt

/-- `t ↦ J_μ(t)` is continuous on `[0, x]` for `ℜμ > 0`. -/
theorem continuousOn_besselJ_Icc {μ : ℂ} (hμ : 0 < μ.re) (x : ℝ) :
    ContinuousOn (fun t : ℝ => besselJ μ (t : ℂ)) (Icc 0 x) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound μ
    have hμ0 : μ ≠ 0 := by intro h; rw [h, zero_re] at hμ; exact lt_irrefl _ hμ
    rw [ContinuousWithinAt, ofReal_zero, besselJ_zero_arg hμ0]
    refine squeeze_zero_norm' (a := fun t : ℝ => C * (t / 2) ^ μ.re * Real.exp (x ^ 2 / 4)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h; rw [ofReal_zero, besselJ_zero_arg hμ0, norm_zero]
        rw [zero_div, Real.zero_rpow hμ.ne']; simp
      · refine (norm_besselJ_ofReal_le hC h).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.2]))
          (by positivity)
    · have : Tendsto (fun t : ℝ => C * (t / 2) ^ μ.re * Real.exp (x ^ 2 / 4)) (𝓝 0)
          (𝓝 (C * (0 / 2) ^ μ.re * Real.exp (x ^ 2 / 4))) := by
        refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
        exact ((continuous_id.div_const 2).rpow_const fun _ => Or.inr hμ.le).tendsto 0
      rw [zero_div, Real.zero_rpow hμ.ne', mul_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  · exact (continuousAt_besselJ_ofReal μ h0).continuousWithinAt

/-- `t ↦ J_μ(t)` is integrable on `[0, x]` for `ℜμ > −1`. -/
theorem intervalIntegrable_besselJ {μ : ℂ} (hμ : -1 < μ.re) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => besselJ μ (t : ℂ)) volume 0 x := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound μ
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 / 2) ^ μ.re * Real.exp (x ^ 2 / 4) * t ^ μ.re)
      volume 0 x := (intervalIntegrable_rpow' hμ).const_mul _
  refine hg.mono_fun ?_ ?_
  · rw [uIoc_of_le hx]
    exact (ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_besselJ_ofReal μ
      ht.1).continuousWithinAt) measurableSet_Ioc)
  · rw [uIoc_of_le hx]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := norm_besselJ_ofReal_le hC ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := ht.1.le; positivity)]
    calc ‖besselJ μ (t : ℂ)‖ ≤ C * (t / 2) ^ μ.re * Real.exp (t ^ 2 / 4) := h1
      _ ≤ C * (t / 2) ^ μ.re * Real.exp (x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2]))
            (by have := ht.1; positivity)
      _ = _ := by
          rw [Real.div_rpow ht.1.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow]
          ring

/-- `∫_0^x (J_{μ−1}(t) − J_{μ+1}(t)) dt = 2J_μ(x)` for `ℜμ > 0` (10.6.1). -/
theorem integral_besselJ_sub {μ : ℂ} (hμ : 0 < μ.re) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (besselJ (μ - 1) (t : ℂ) - besselJ (μ + 1) t) = 2 * besselJ μ x := by
  have hμ0 : μ ≠ 0 := by intro h; rw [h, zero_re] at hμ; exact lt_irrefl _ hμ
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => 2 * besselJ μ (t : ℂ))
      (besselJ (μ - 1) (t : ℂ) - besselJ (μ + 1) t) t := by
    intro t ht
    have hs : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht.1
    refine ((hasDerivAt_besselJ_ofReal_sub μ ht.1).const_mul 2).congr_deriv ?_
    have := besselJ_rec μ (slitPlane_ne_zero hs)
    linear_combination this
  have hi1 := intervalIntegrable_besselJ (μ := μ - 1) (by simp; linarith) hx
  have hi2 := intervalIntegrable_besselJ (μ := μ + 1) (by simp; linarith) hx
  rw [integral_eq_sub_of_hasDerivAt_of_le hx ((continuousOn_besselJ_Icc hμ x).const_smul (2 : ℂ))
    hF (hi1.sub hi2)]
  simp [besselJ_zero_arg hμ0]

/-! ### `J_{ν+m}` for large `m` -/

/-- `‖J_{ν+m}(t)‖ ≤ (B/(m − N)!)(t/2)^{ℜν+m}e^{t²/4}` for `m ≥ N`, `t > 0`. -/
theorem norm_besselJ_shift_le (ν : ℂ) : ∃ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, N ≤ m →
    ∀ t : ℝ, 0 < t → ‖besselJ (ν + m) (t : ℂ)‖ ≤
      B / (m - N)! * (t / 2) ^ (ν.re + m) * Real.exp (t ^ 2 / 4) := by
  obtain ⟨N, B, hB0, hB⟩ := norm_inv_Gamma_shift ν
  refine ⟨N, B, hB0, fun m hm t ht => ?_⟩
  have hC : ∀ k : ℕ, ‖(Gamma (ν + m + k + 1))⁻¹‖ ≤ B / (m - N)! := by
    intro k
    have h := hB (m + k) (by omega)
    rw [show ν + ((m + k : ℕ) : ℂ) + 1 = ν + m + k + 1 by push_cast; ring] at h
    refine h.trans (div_le_div_of_nonneg_left hB0 (by exact_mod_cast Nat.factorial_pos _) ?_)
    exact_mod_cast Nat.factorial_le (by omega)
  have := norm_besselJ_ofReal_le hC ht
  simpa using this

/-- `c^m/(m − N)!` is summable. -/
theorem summable_pow_div_factorial_sub (c : ℝ) (N : ℕ) :
    Summable fun m : ℕ => c ^ m / (m - N)! := by
  refine (summable_nat_add_iff N).1 ?_
  have : (fun m : ℕ => c ^ (m + N) / ((m + N - N)! : ℝ)) = fun m => c ^ N * (c ^ m / m !) := by
    funext m; rw [Nat.add_sub_cancel, pow_add]; ring
  rw [this]; exact (Real.summable_pow_div_factorial c).mul_left _

/-- The bound of `norm_besselJ_shift_le` on `(0, x]`, once `ℜν + m ≥ 0`. -/
theorem norm_besselJ_shift_le_on (ν : ℂ) {x : ℝ} (hx : 0 < x) : ∃ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ m : ℕ, N ≤ m → ∀ t ∈ Ioc 0 x, ‖besselJ (ν + m) (t : ℂ)‖ ≤
      B * Real.exp (x ^ 2 / 4) * (x / 2) ^ ν.re * ((x / 2) ^ m / (m - N)!) := by
  obtain ⟨N, B, hB0, hB⟩ := norm_besselJ_shift_le ν
  set N' := max N ⌈|ν.re|⌉₊
  refine ⟨N', B, hB0, fun m hm t ht => ?_⟩
  have hmN : N ≤ m := (le_max_left _ _).trans hm
  have hre : 0 ≤ ν.re + m := by
    have h1 : |ν.re| ≤ N' := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h2 : (N' : ℝ) ≤ m := by exact_mod_cast hm
    linarith [neg_abs_le ν.re]
  have h1 := hB m hmN t ht.1
  have hf : ((m - N')! : ℝ) * (N' - N)! ≤ (m - N)! := by
    have := Nat.factorial_mul_factorial_dvd_factorial_add (m - N') (N' - N)
    rw [show m - N' + (N' - N) = m - N by omega] at this
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) this
  have hpos1 : (0 : ℝ) < (m - N)! := by exact_mod_cast Nat.factorial_pos _
  have hpos2 : (0 : ℝ) < (m - N')! := by exact_mod_cast Nat.factorial_pos _
  have hpos3 : (0 : ℝ) < (N' - N)! := by exact_mod_cast Nat.factorial_pos _
  have ht2 : (t / 2) ^ (ν.re + m) ≤ (x / 2) ^ (ν.re + m) :=
    Real.rpow_le_rpow (by have := ht.1; positivity) (by linarith [ht.2]) hre
  have hsplit : (x / 2) ^ (ν.re + m) = (x / 2) ^ ν.re * (x / 2) ^ m := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  calc ‖besselJ (ν + m) (t : ℂ)‖ ≤ B / (m - N)! * (t / 2) ^ (ν.re + m) * Real.exp (t ^ 2 / 4) := h1
    _ ≤ B / (m - N)! * (x / 2) ^ (ν.re + m) * Real.exp (x ^ 2 / 4) := by
        gcongr
        · exact ht.1.le
        · exact ht.2
    _ ≤ B / ((m - N')! * (N' - N)!) * (x / 2) ^ (ν.re + m) * Real.exp (x ^ 2 / 4) := by
        gcongr
    _ ≤ B / (m - N')! * (x / 2) ^ (ν.re + m) * Real.exp (x ^ 2 / 4) := by
        gcongr
        exact le_mul_of_one_le_right hpos2.le (Nat.one_le_cast.2 (Nat.factorial_pos _))
    _ = _ := by rw [hsplit]; ring

/-- `∫_0^x J_{ν+m} → 0` as `m → ∞`. -/
theorem tendsto_integral_besselJ_shift (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ => ∫ t in (0 : ℝ)..x, besselJ (ν + m) (t : ℂ)) atTop (𝓝 0) := by
  obtain ⟨N, B, hB0, hB⟩ := norm_besselJ_shift_le_on ν hx
  set K := B * Real.exp (x ^ 2 / 4) * (x / 2) ^ ν.re
  have hK : 0 ≤ K := by positivity
  have hlim := (summable_pow_div_factorial_sub (x / 2) N).tendsto_atTop_zero
  refine squeeze_zero_norm' (a := fun m : ℕ => x * (K * ((x / 2) ^ m / (m - N)!))) ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with m hm
    have := norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t : ℝ =>
      besselJ (ν + m) (t : ℂ)) (C := K * ((x / 2) ^ m / (m - N)!)) (fun t ht => by
        rw [uIoc_of_le hx.le] at ht; exact hB m hm t ht)
    rw [sub_zero, abs_of_pos hx] at this
    linarith
  · simpa using (hlim.const_mul K).const_mul x

/-- `J_{ν+m}(x)` is summable over `m` (factorial decay). -/
theorem summable_besselJ_shift (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ => ‖besselJ (ν + m) (x : ℂ)‖ := by
  obtain ⟨N, B, hB0, hB⟩ := norm_besselJ_shift_le_on ν hx
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_pow_div_factorial_sub (x / 2) N).mul_left (B * Real.exp (x ^ 2 / 4) * (x / 2) ^ ν.re)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [norm_norm]
  exact hB m hm x ⟨hx, le_rfl⟩

/-! ### DLMF 10.22.8 and 10.22.9 -/

theorem integral_besselJ_step {μ : ℂ} (hμ : -1 < μ.re) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, besselJ μ (t : ℂ) =
      2 * besselJ (μ + 1) x + ∫ t in (0 : ℝ)..x, besselJ (μ + 2) (t : ℂ) := by
  have h := integral_besselJ_sub (μ := μ + 1) (by simp; linarith) hx
  rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring,
    integral_sub (intervalIntegrable_besselJ hμ hx)
      (intervalIntegrable_besselJ (by simp; linarith) hx)] at h
  linear_combination h

/-- **DLMF 10.22.8**: `∫_0^x J_ν(t)dt = 2∑_{k≥0} J_{ν+2k+1}(x)` (`ℜν > −1`, `x > 0`). -/
theorem dlmf_10_22_8 {ν : ℂ} (hν : -1 < ν.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * besselJ (ν + 2 * k + 1) (x : ℂ))
      (∫ t in (0 : ℝ)..x, besselJ ν (t : ℂ)) := by
  -- partial sums
  have hpart : ∀ n : ℕ, ∫ t in (0 : ℝ)..x, besselJ ν (t : ℂ) =
      ∑ k ∈ Finset.range n, 2 * besselJ (ν + 2 * k + 1) (x : ℂ) +
        ∫ t in (0 : ℝ)..x, besselJ (ν + 2 * n) (t : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, integral_besselJ_step (μ := ν + 2 * n)
        (by simp; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) hx.le]
      push_cast
      rw [show ν + 2 * (n : ℂ) + 2 = ν + 2 * (n + 1) by ring]
      ring
  have hsum : Summable fun k : ℕ => 2 * besselJ (ν + 2 * k + 1) (x : ℂ) := by
    have h := (summable_besselJ_shift ν hx).comp_injective (i := fun k : ℕ => 2 * k + 1)
      (by intro a b h; simp only at h; omega)
    have e : ∀ k : ℕ, ν + ((2 * k + 1 : ℕ) : ℂ) = ν + 2 * k + 1 := fun k => by push_cast; ring
    have h' : Summable fun k : ℕ => ‖besselJ (ν + 2 * k + 1) (x : ℂ)‖ := by
      refine h.congr fun k => ?_
      simp only [Function.comp_apply, e]
    exact h'.of_norm.mul_left 2
  have ht := tendsto_integral_besselJ_shift ν hx
  have ht2 : Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..x, besselJ (ν + 2 * n) (t : ℂ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
    have := ht.comp h2
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; rfl
  have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, 2 * besselJ (ν + 2 * k + 1) (x : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..x, besselJ ν (t : ℂ))) := by
    have : (fun n : ℕ => ∑ k ∈ Finset.range n, 2 * besselJ (ν + 2 * k + 1) (x : ℂ)) =
        fun n : ℕ => (∫ t in (0 : ℝ)..x, besselJ ν (t : ℂ)) -
          ∫ t in (0 : ℝ)..x, besselJ (ν + 2 * n) (t : ℂ) := by
      funext n; rw [hpart n]; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..x, besselJ ν (t : ℂ))).sub ht2
  have := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
  rw [← this]; exact hsum.hasSum

/-! ### Integer orders: 10.22.9 -/

theorem continuous_besselJ_zero_ofReal : Continuous fun t : ℝ => besselJ 0 (t : ℂ) := by
  have h : besselJ 0 = besselE 0 := funext fun z => by rw [besselJ_eq_mul_besselE, cpow_zero, one_mul]
  rw [h, besselE_eq_qser]
  exact (continuous_iff_continuousAt.2 fun z => ((besselC_entire 0).hasDerivAt_qser z).continuousAt).comp
    continuous_ofReal

theorem besselJ_zero_zero : besselJ 0 0 = 1 := by
  rw [besselJ_eq_mul_besselE, cpow_zero, one_mul, besselE, tsum_eq_single 0 (fun k hk => by
    simp [zero_pow hk])]
  simp [besselC]

/-- `∫_0^x J_1 = 1 − J_0(x)`. -/
theorem integral_besselJ_one {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, besselJ 1 (t : ℂ) = 1 - besselJ 0 x := by
  have hF : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => -besselJ 0 (t : ℂ)) (besselJ 1 (t : ℂ)) t := by
    intro t ht
    have hs : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    refine (hasDerivAt_besselJ_ofReal_sub 0 ht.1).neg.congr_deriv ?_
    have := besselJ_rec 0 hs
    simp only [zero_sub, mul_zero, zero_div, zero_mul, zero_add] at this ⊢
    linear_combination -this
  rw [integral_eq_sub_of_hasDerivAt_of_le hx continuous_besselJ_zero_ofReal.neg.continuousOn hF
    (intervalIntegrable_besselJ (by simp) hx)]
  simp [besselJ_zero_zero]; ring

/-- **DLMF 10.22.9**: `∫_0^x J_{2n} = ∫_0^x J_0 − 2∑_{k=0}^{n−1} J_{2k+1}(x)` and
`∫_0^x J_{2n+1} = 1 − J_0(x) − 2∑_{k=1}^{n} J_{2k}(x)`. -/
theorem dlmf_10_22_9 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ (2 * n) (t : ℂ) =
        (∫ t in (0 : ℝ)..x, besselJ 0 (t : ℂ)) - 2 * ∑ k ∈ Finset.range n, besselJ (2 * k + 1) x ∧
      ∫ t in (0 : ℝ)..x, besselJ (2 * n + 1) (t : ℂ) =
        1 - besselJ 0 x - 2 * ∑ k ∈ Finset.Icc 1 n, besselJ (2 * k) x := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      have h := integral_besselJ_step (μ := 2 * n) (by simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hx.le
      rw [Finset.sum_range_succ]
      push_cast
      rw [show (2 : ℂ) * (n + 1) = 2 * n + 2 by ring]
      linear_combination -h + ih
  · induction n with
    | zero => simpa using integral_besselJ_one hx.le
    | succ n ih =>
      have h := integral_besselJ_step (μ := 2 * n + 1) (by simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hx.le
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      rw [show (2 : ℂ) * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
        show (2 : ℂ) * (n + 1) = 2 * n + 1 + 1 by ring]
      linear_combination -h + ih

end Azurite.DLMF
