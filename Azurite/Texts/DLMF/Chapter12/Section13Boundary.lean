/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section13Add
public import Azurite.Texts.DLMF.Chapter12.Section3
public import Azurite.Texts.DLMF.Chapter1.Section15Tauberian

@[expose] public section

/-!
# DLMF 12.13.5 at `t = ¼π`, and the errata

* `dlmf_12_13_5_boundary`: for `ℜa ≤ −½`, `x ≥ 0`, `y` real, the series converges at `t = ¼π`. Its terms are `O(1/m)` (`exists_pcfAdd_boundary_bound`), so Abel's limit is the sum by Littlewood's
  theorem (§1.15(viii)).
* `dlmf_12_13_5_erratum`: without the factor `(cos t)^{−a−½}` the formula is false.
* `dlmf_12_13_5_diverges`: for `x < 0` the series can diverge at `t = ¼π` (`a = −1`, `x = −1`, `y = 0`), which DLMF allows.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

theorem exists_pcfAdd_boundary_bound {a : ℂ} (ha : a.re ≤ -1 / 2) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 0 < m → ‖pcfAddT a x y 1 m‖ ≤ K / m := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-(a.re + 1 / 2))
  have hσ : 0 < a.re + 1 / 2 + M := by linarith
  set K₁ := ‖cexp (-(1 / 4 * (x : ℂ) ^ 2)) / Gamma (1 / 2 + a)‖ with hK₁
  set K₂ := √(2 / π) * Real.exp (1 / 4 * y ^ 2) with hK₂
  set p : ℕ → ℝ := fun m => pcfMr (a.re + 1 / 2 + m) 0 * pcfMr (m + 1) 0 / (m ! : ℝ) with hp
  have hp0 (m : ℕ) : 0 ≤ p m := div_nonneg (mul_nonneg (pcfMr_nonneg _ _) (pcfMr_nonneg _ _)) (by positivity)
  -- the terms
  have hJ {s : ℂ} (hs : 0 < s.re) : ‖pcfJ s x‖ ≤ pcfMr s.re 0 := by
    refine norm_integral_le_of_norm_le (integrableOn_Mr hs 0) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re, show (-(1 / 2 * (t : ℂ) ^ 2 + x * t)) = ((-(1 / 2 * t ^ 2 + x * t) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hx ht0.le])) (by positivity)
  have hD (m : ℕ) : ‖pcfDn m y‖ ≤ K₂ * pcfMr (m + 1) 0 := by
    have hre : (-(m : ℂ) - 1 / 2).re < 1 / 2 := by
      rw [show (-(m : ℂ) - 1 / 2) = ((-(m : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
    rw [pcfDn, dlmf_12_5_4 hre, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), show (1 / 4 * (y : ℂ) ^ 2) = ((1 / 4 * y ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (integrableOn_Mr (by positivity : (0 : ℝ) < m + 1) 0) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))) (by positivity)
    have ht0 : 0 < t := ht
    have n1 : ‖Complex.cos ((y : ℂ) * t + ((-(m : ℂ) - 1 / 2) / 2 + 1 / 4) * π)‖ ≤ 1 := by
      rw [show ((y : ℂ) * t + ((-(m : ℂ) - 1 / 2) / 2 + 1 / 4) * π) = ((y * t + ((-(m : ℝ) - 1 / 2) / 2 + 1 / 4) * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, Complex.norm_real]; exact Real.abs_cos_le_one _
    have n2 : ‖(t : ℂ) ^ (-(-(m : ℂ) - 1 / 2) - 1 / 2)‖ = t ^ ((m : ℝ) + 1 - 1) := by
      rw [show (-(-(m : ℂ) - 1 / 2) - 1 / 2) = (((m : ℝ) + 1 - 1 : ℝ) : ℂ) by push_cast; ring, norm_cpow_ofReal_pos ht0, ofReal_re]
    rw [norm_mul, norm_mul, n2, show (-(1 / 2 * (t : ℂ) ^ 2)) = ((-(1 / 2 * t ^ 2) + 0 * t : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (by positivity) n1
  have hT (m : ℕ) (hm : M ≤ m) : ‖pcfAddT a x y 1 m‖ ≤ K₁ * K₂ * p m := by
    have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
    have hre : (a + 1 / 2 + (m : ℂ)).re = a.re + 1 / 2 + m := by rw [show (a + 1 / 2 + (m : ℂ)) = a + ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, add_re, ofReal_re]; ring
    have h1 := hJ (s := a + 1 / 2 + m) (by rw [hre]; linarith)
    rw [hre] at h1
    have hF : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
    have n1 : ‖(-1) ^ m * cexp (-(1 / 4 * (x : ℂ) ^ 2)) / ((m ! : ℂ) * Gamma (1 / 2 + a))‖ = K₁ / (m ! : ℝ) := by
      rw [hK₁, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast]; field_simp
    rw [pcfAddT, one_pow, mul_one, choose_mul_pcfU (by linarith) (x : ℂ), norm_mul, norm_mul, n1]
    calc _ ≤ K₁ / (m ! : ℝ) * pcfMr (a.re + 1 / 2 + m) 0 * (K₂ * pcfMr (m + 1) 0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) (hD m) (norm_nonneg _) (mul_nonneg (by positivity) (pcfMr_nonneg _ _))
      _ = _ := by simp only [hp]; ring
  -- `(m + 2)p_{m+2} = (ℜa + ½ + m)p_m ≤ mp_m`
  have hrec (m : ℕ) (hm : M ≤ m) : ((m + 2 : ℕ) : ℝ) * p (m + 2) ≤ m * p m := by
    have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
    have r1 := pcfMr_rec (σ := a.re + 1 / 2 + m) (by linarith) 0
    have r2 := pcfMr_rec (σ := (m : ℝ) + 1) (by positivity) 0
    have hF : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast m.factorial_pos
    have e : ((m + 2 : ℕ) : ℝ) * p (m + 2) = (a.re + 1 / 2 + m) * p m := by
      simp only [hp]
      rw [show a.re + 1 / 2 + ((m + 2 : ℕ) : ℝ) = a.re + 1 / 2 + m + 2 by push_cast; ring, show ((m + 2 : ℕ) : ℝ) + 1 = (m : ℝ) + 1 + 2 by push_cast; ring, r1, r2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (hp0 m)
  set B := (M : ℝ) * p M + ((M + 1 : ℕ) : ℝ) * p (M + 1) with hB
  have hBM : 0 ≤ (M : ℝ) * p M := mul_nonneg (by positivity) (hp0 _)
  have hBM1 : 0 ≤ ((M + 1 : ℕ) : ℝ) * p (M + 1) := mul_nonneg (by positivity) (hp0 _)
  have hq (j : ℕ) : ((M + j : ℕ) : ℝ) * p (M + j) ≤ B ∧ ((M + j + 1 : ℕ) : ℝ) * p (M + j + 1) ≤ B := by
    induction j with
    | zero => exact ⟨by rw [hB]; simpa using hBM1, by rw [hB]; simpa using hBM⟩
    | succ j ih => exact ⟨ih.2, (hrec (M + j) (by omega)).trans ih.1⟩
  set C₂ := ∑ k ∈ Finset.range M, (k : ℝ) * ‖pcfAddT a x y 1 k‖ with hC₂
  have hC₂0 : 0 ≤ C₂ := Finset.sum_nonneg fun k _ => by positivity
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hKK : 0 ≤ K₁ * K₂ := by positivity
  refine ⟨C₂ + K₁ * K₂ * B + 1, by positivity, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm0, mul_comm]
  rcases Nat.lt_or_ge m M with h | h
  · have h1 : (m : ℝ) * ‖pcfAddT a x y 1 m‖ ≤ C₂ := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) * ‖pcfAddT a x y 1 k‖) (fun k _ => by positivity) (Finset.mem_range.2 h)
    have : 0 ≤ K₁ * K₂ * B := by positivity
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, m = M + j := ⟨m - M, by omega⟩
    calc _ ≤ ((M + j : ℕ) : ℝ) * (K₁ * K₂ * p (M + j)) := mul_le_mul_of_nonneg_left (hT _ h) hm0.le
      _ = K₁ * K₂ * (((M + j : ℕ) : ℝ) * p (M + j)) := by ring
      _ ≤ K₁ * K₂ * B := mul_le_mul_of_nonneg_left (hq j).1 hKK
      _ ≤ _ := by linarith

/-- `κ(τ) = (1 + τ²)^{−½}`. -/
theorem pcf_kappa_facts (τ : ℝ) : 0 < (√(1 + τ ^ 2))⁻¹ ∧ (((√(1 + τ ^ 2))⁻¹ : ℝ) : ℂ) ^ 2 * (1 + (τ : ℂ) ^ 2) = 1 := by
  have h : 0 < 1 + τ ^ 2 := by positivity
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
  have : ((√(1 + τ ^ 2))⁻¹) ^ 2 * (1 + τ ^ 2) = 1 := by rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  exact_mod_cast this

/-- The sum for `τ = 1`. -/
theorem pcf_add_boundary {a : ℂ} (ha : a.re ≤ -1 / 2) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : Tendsto (fun N => ∑ m ∈ Finset.range N, pcfAddT a x y 1 m) atTop (𝓝 (pcfAddR a x y 1 (√2)⁻¹)) := by
  obtain ⟨K, hK, hb⟩ := exists_pcfAdd_boundary_bound ha hx y
  set b : ℕ → ℂ := pcfAddT a x y 1 with hbd
  have hbτ (τ : ℝ) (m : ℕ) : pcfAddT a x y τ m = b m * ((τ ^ m : ℝ) : ℂ) := by simp only [hbd, pcfAddT]; push_cast; ring
  have hS {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : HasSum (fun m => b m * ((τ ^ m : ℝ) : ℂ)) (pcfAddR a x y τ (√(1 + τ ^ 2))⁻¹) := by
    have := pcf_add_hasSum a x y (τ := (τ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hτ.1.le]; exact hτ.2) (pcf_kappa_facts τ).1 (pcf_kappa_facts τ).2
    exact this.congr_fun fun m => (hbτ τ m).symm
  have hcont : Tendsto (fun τ : ℝ => pcfAddR a x y τ (√(1 + τ ^ 2))⁻¹) (𝓝[<] 1) (𝓝 (pcfAddR a x y 1 (√2)⁻¹)) := by
    have hκc : Continuous fun τ : ℝ => (((√(1 + τ ^ 2))⁻¹ : ℝ) : ℂ) := continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun τ => (Real.sqrt_pos.2 (by positivity)).ne')
    have hU := (dlmf_12_2_i_entire a 0 0).1.1.continuous
    have hc : Continuous fun τ : ℝ => pcfAddR a x y τ (√(1 + τ ^ 2))⁻¹ := by
      unfold pcfAddR
      refine Continuous.mul (Continuous.mul (hκc.cpow continuous_const fun τ => Or.inl (by rw [ofReal_re]; exact (pcf_kappa_facts τ).1)) ?_) (hU.comp ?_)
      · fun_prop
      · fun_prop
    have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, ofReal_one] at h1
  have hI : ∀ᶠ τ : ℝ in 𝓝[<] 1, τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  -- a real part
  have part (L : ℂ →L[ℝ] ℝ) (hL1 : ∀ z, |L z| ≤ ‖z‖) : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), L (b n)) atTop (𝓝 (L (pcfAddR a x y 1 (√2)⁻¹))) := by
    have hLs {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) : HasSum (fun m => L (b m) * τ ^ m) (L (pcfAddR a x y τ (√(1 + τ ^ 2))⁻¹)) := by
      refine (L.hasSum (hS hτ)).congr_fun fun m => ?_
      rw [mul_comm (b m), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    refine littlewood (K := K + 1) (by linarith) (fun n hn => ?_) (fun τ hτ => (hLs hτ).summable) ?_
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 := (hL1 (b n)).trans (hb n hn)
      have h2 : K / n < (K + 1) / n := div_lt_div_of_pos_right (by linarith) hn0
      rw [neg_div]; linarith [(abs_le.1 h1).1]
    · refine ((L.continuous.tendsto _).comp hcont).congr' ?_
      filter_upwards [hI] with τ hτ using (hLs hτ).tsum_eq.symm
  have h1 := part reCLM abs_re_le_norm
  have h2 := part imCLM abs_im_le_norm
  have h3 := ((continuous_ofReal.tendsto _).comp h1).add (((continuous_ofReal.tendsto _).comp h2).mul_const I)
  simp only [reCLM_apply, imCLM_apply, re_add_im] at h3
  refine (tendsto_add_atTop_iff_nat 1).1 (h3.congr fun N => ?_)
  simp only [Function.comp_apply]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => re_add_im _

theorem ofReal_cos_sin_quarter : ((Real.cos (π / 4) : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) ∧ ((Real.sin (π / 4) : ℝ) : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : 0 < √2 := by positivity
  have : √2 / 2 = (√2)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, this]; exact ⟨rfl, rfl⟩

/-- **DLMF 12.13.5** (corrected) at `t = ¼π`: `ℜa ≤ −½`, `x ≥ 0`, `y` real; convergence of the partial sums. -/
theorem dlmf_12_13_5_boundary {a : ℂ} (ha : a.re ≤ -1 / 2) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, (Real.cos (π / 4) : ℂ) ^ (-a - 1 / 2) * cexp (1 / 4 * (x * Real.sin (π / 4) - y * Real.cos (π / 4)) ^ 2) *
      (Ring.choose (-a - 1 / 2) m * (Real.tan (π / 4) : ℂ) ^ m * pcfU (m + a) x * pcfU (-m - 1 / 2) y)) atTop (𝓝 (pcfU a (x * Real.cos (π / 4) + y * Real.sin (π / 4)))) := by
  obtain ⟨c1, c2⟩ := ofReal_cos_sin_quarter
  have hk : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hk' : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hk2r : ((√2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt two_pos.le]; norm_num
  have hk2 : (((√2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [← ofReal_pow, hk2r]; push_cast; rfl
  rw [c1, c2, Real.tan_pi_div_four]
  set k : ℂ := (((√2)⁻¹ : ℝ) : ℂ) with hkd
  have h := (pcf_add_boundary ha hx y).const_mul (k ^ (-a - 1 / 2) * cexp (1 / 4 * (x * k - y * k) ^ 2))
  have e : k ^ (-a - 1 / 2) * cexp (1 / 4 * (x * k - y * k) ^ 2) * pcfAddR a x y 1 (√2)⁻¹ = pcfU a (x * k + y * k) := by
    have p : k ^ (-a - 1 / 2) * k ^ (a + 1 / 2) = 1 := by rw [← cpow_add _ _ hk', show -a - 1 / 2 + (a + 1 / 2) = 0 by ring, cpow_zero]
    have q : cexp (1 / 4 * (x * k - y * k) ^ 2) * cexp (1 / 4 * ((k * (x + 1 * y)) ^ 2 - x ^ 2 - y ^ 2)) = 1 := by
      have e0 : 1 / 4 * ((x : ℂ) * k - y * k) ^ 2 + 1 / 4 * ((k * (x + 1 * y)) ^ 2 - x ^ 2 - y ^ 2) = 0 := by linear_combination (1 / 2 * ((x : ℂ) ^ 2 + y ^ 2)) * hk2
      rw [← Complex.exp_add, e0, Complex.exp_zero]
    rw [pcfAddR, ← hkd, show (x : ℂ) * k + y * k = k * (x + 1 * y) by ring]
    calc _ = (k ^ (-a - 1 / 2) * k ^ (a + 1 / 2)) * (cexp (1 / 4 * (x * k - y * k) ^ 2) * cexp (1 / 4 * ((k * (x + 1 * y)) ^ 2 - x ^ 2 - y ^ 2))) * pcfU a (k * (x + 1 * y)) := by ring
      _ = _ := by rw [p, q, one_mul, one_mul]
  rw [e] at h
  refine h.congr fun N => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pcfAddT, pcfDn, add_comm a (m : ℂ), ofReal_one]

/-- **Erratum for DLMF 12.13.5**: without the factor `(cos t)^{−a−½}` the formula fails, e.g. for `a = −3/2`, `x = 1`, `y = 0`, `t = π/6`. -/
theorem dlmf_12_13_5_erratum : ¬HasSum (fun m : ℕ => cexp (1 / 4 * ((1 : ℂ) * Real.sin (π / 6) - 0 * Real.cos (π / 6)) ^ 2) *
    (Ring.choose (-(-(3 / 2)) - 1 / 2 : ℂ) m * (Real.tan (π / 6) : ℂ) ^ m * pcfU (m + -(3 / 2)) 1 * pcfU (-m - 1 / 2) 0)) (pcfU (-(3 / 2)) (1 * Real.cos (π / 6) + 0 * Real.sin (π / 6))) := by
  intro h
  have hπ := Real.pi_pos
  have h1 := dlmf_12_13_5 (-(3 / 2)) 1 0 (t := π / 6) (by rw [abs_of_pos (by positivity)]; linarith)
  have hκ : 0 < Real.cos (π / 6) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hκ1 : Real.cos (π / 6) ≠ 1 := fun h0 => by
    have := Real.sin_sq_add_cos_sq (π / 6)
    rw [h0, Real.sin_pi_div_six] at this; norm_num at this
  have h2 := h.mul_left ((Real.cos (π / 6) : ℂ) ^ (-(-(3 / 2)) - 1 / 2 : ℂ))
  have h3 := h1.unique (h2.congr_fun fun m => by ring)
  set X : ℂ := 1 * Real.cos (π / 6) + 0 * Real.sin (π / 6) with hX
  have hU : pcfU (-(3 / 2)) X = X * cexp (-(1 / 4 * X ^ 2)) := by
    have e1 := (pcfD_rec X).2
    rw [show -((1 : ℕ) : ℂ) - 1 / 2 = -(3 / 2) by push_cast; ring, show -((0 : ℕ) : ℂ) - 1 / 2 = -(1 / 2) by push_cast; ring, (dlmf_12_7_1 X).1, (dlmf_12_7_1 X).2] at e1
    exact e1
  have hX0 : X ≠ 0 := by rw [hX, one_mul, zero_mul, add_zero]; exact ofReal_ne_zero.2 hκ.ne'
  have hU0 : pcfU (-(3 / 2)) X ≠ 0 := by rw [hU]; exact mul_ne_zero hX0 (exp_ne_zero _)
  rw [show (-(-(3 / 2)) - 1 / 2 : ℂ) = 1 by norm_num, cpow_one] at h3
  have h4 : ((Real.cos (π / 6) : ℝ) : ℂ) = 1 := mul_right_cancel₀ hU0 (by rw [one_mul]; exact h3.symm)
  exact hκ1 (by exact_mod_cast h4)

/-- `U(α, −1) ≥ U(α, 0)(1 + α²/24)`, `α ≥ 0`. -/
theorem pcfUr_neg_one_ge {α : ℝ} (hα : 0 ≤ α) : pcfUr α 0 * (1 + α ^ 2 / 24) ≤ pcfUr α (-1) := by
  set f : ℝ → ℝ := fun s => pcfUr α (-s) with hf
  set f₁ : ℝ → ℝ := fun s => -pcfUDr α (-s) with hf₁
  set u := pcfUr α 0 with hu
  have hpos (s : ℝ) : 0 < f s := pcfUr_pos (by linarith) _
  have hu0 : 0 < u := pcfUr_pos (by linarith) _
  have d0 (s : ℝ) : HasDerivAt f (f₁ s) s := by
    have := (hasDerivAt_pcf_real α (-s)).1.1.comp s (hasDerivAt_neg s)
    exact this.congr_deriv (by simp only [hf₁]; ring)
  have d1 (s : ℝ) : HasDerivAt f₁ ((1 / 4 * s ^ 2 + α) * f s) s := by
    have := ((hasDerivAt_pcf_real α (-s)).1.2.comp s (hasDerivAt_neg s)).neg
    exact this.congr_deriv (by simp only [hf]; ring)
  -- comparison
  have comp {g g' h h' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (hh : ∀ s, HasDerivAt h (h' s) s) (h0 : h 0 ≤ g 0) (hle : ∀ s, 0 ≤ s → h' s ≤ g' s) (s : ℝ) (hs : 0 ≤ s) : h s ≤ g s := by
    have hm : MonotoneOn (fun s => g s - h s) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => ((hg s).sub (hh s)).continuousAt.continuousWithinAt) (fun s _ => ((hg s).sub (hh s)).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have : deriv (fun s => g s - h s) s = g' s - h' s := ((hg s).sub (hh s)).deriv
      rw [this]; linarith [hle s (le_of_lt hs)]
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only at this; linarith
  have hf₁0 : 0 ≤ f₁ 0 := by
    have h1 := (hasDerivAt_pcf_real α 0).1.1
    have h2 : pcfUDr α 0 ≤ 0 := by rw [← h1.deriv]; exact (pcfUr_strictAnti hα).antitone.deriv_nonpos
    simp only [hf₁, neg_zero]; linarith
  have hf0 : f 0 = u := by simp only [hf, neg_zero, hu]
  have s1 := comp d0 (fun s => hasDerivAt_const s u) hf0.ge (fun s hs => by
    refine comp d1 (fun s => hasDerivAt_const s (0 : ℝ)) hf₁0 (fun s _ => ?_) s hs
    have := hpos s; positivity)
  have hm1 (s : ℝ) : HasDerivAt (fun s : ℝ => α * u * s) (α * u) s := by simpa using (hasDerivAt_id s).const_mul (α * u)
  have s2 := comp d1 hm1 (by simpa using hf₁0) fun s hs => by
    have h1 := s1 s hs
    have h2 := mul_le_mul_of_nonneg_left h1 hα
    have h3 : 0 ≤ 1 / 4 * s ^ 2 * f s := by have := hpos s; positivity
    linarith
  have hm2 (s : ℝ) : HasDerivAt (fun s : ℝ => u + α * u * s ^ 2 / 2) (α * u * s) s := by
    refine ((((hasDerivAt_pow 2 s).const_mul (α * u)).div_const 2).const_add u).congr_deriv ?_
    push_cast; ring
  have s3 := comp d0 hm2 (by simp [hf0]) s2
  have hm3 (s : ℝ) : HasDerivAt (fun s : ℝ => α * u * s + α ^ 2 * u * s ^ 3 / 6) (α * u + α ^ 2 * u * s ^ 2 / 2) s := by
    refine ((hm1 s).add (((hasDerivAt_pow 3 s).const_mul (α ^ 2 * u)).div_const 6)).congr_deriv ?_
    push_cast; ring
  have s4 := comp d1 hm3 (by simpa using hf₁0) fun s hs => by
    have h2 := mul_le_mul_of_nonneg_left (s3 s hs) hα
    have h3 : 0 ≤ 1 / 4 * s ^ 2 * f s := by have := hpos s; positivity
    linarith
  have hm4 (s : ℝ) : HasDerivAt (fun s : ℝ => u + α * u * s ^ 2 / 2 + α ^ 2 * u * s ^ 4 / 24) (α * u * s + α ^ 2 * u * s ^ 3 / 6) s := by
    refine ((hm2 s).add (((hasDerivAt_pow 4 s).const_mul (α ^ 2 * u)).div_const 24)).congr_deriv ?_
    push_cast; ring
  have s5 := comp d0 hm4 (by simp [hf0]) s4 1 zero_le_one
  have : 0 ≤ α * u := by positivity
  simp only [hf] at s5
  nlinarith

/-- **Erratum for DLMF 12.13.5**, `t = ¼π`: DLMF allows every real `x`, but for `x < 0` the series can diverge; e.g. `a = −1`, `x = −1`, `y = 0`. -/
theorem dlmf_12_13_5_diverges : ¬∃ L : ℂ, Tendsto (fun N => ∑ m ∈ Finset.range N, Ring.choose (-(-1) - 1 / 2 : ℂ) m * (Real.tan (π / 4) : ℂ) ^ m * pcfU (m + -1) (-1) * pcfU (-m - 1 / 2) 0) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  set T : ℕ → ℂ := fun m => Ring.choose (-(-1) - 1 / 2 : ℂ) m * (Real.tan (π / 4) : ℂ) ^ m * pcfU (m + -1) (-1) * pcfU (-m - 1 / 2) 0 with hT
  have hT0 : Tendsto T atTop (𝓝 0) := by
    have h1 := ((tendsto_add_atTop_iff_nat 1).2 hL).sub hL
    rw [sub_self] at h1
    exact h1.congr fun N => by rw [Finset.sum_range_succ]; ring
  set v : ℕ → ℝ := fun k => ‖Ring.choose (1 / 2 : ℂ) (2 * k)‖ * pcfUr (2 * k - 1) 0 * ‖pcfDn (2 * k) 0‖ with hv
  -- the recurrence of `v`
  have hvrec (k : ℕ) (hk : 1 ≤ k) : v (k + 1) = (2 * k - 1 / 2) / (2 * k + 2) * v k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have c1 : ‖Ring.choose (1 / 2 : ℂ) (2 * k + 1)‖ = (2 * k - 1 / 2) / (2 * k + 1) * ‖Ring.choose (1 / 2 : ℂ) (2 * k)‖ := by
      have h := congrArg norm (choose_rules (1 / 2) (2 * k)).1
      rw [norm_mul, norm_mul, show (((2 * k : ℕ) : ℂ) + 1) = ((2 * k + 1 : ℝ) : ℂ) by push_cast; ring, show (1 / 2 - ((2 * k : ℕ) : ℂ)) = ((-(2 * k - 1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_neg, Real.norm_of_nonneg (by linarith)] at h
      field_simp; linear_combination 2 * h
    have c2 : ‖Ring.choose (1 / 2 : ℂ) (2 * k + 2)‖ = (2 * k + 1 / 2) / (2 * k + 2) * ‖Ring.choose (1 / 2 : ℂ) (2 * k + 1)‖ := by
      have h := congrArg norm (choose_rules (1 / 2) (2 * k + 1)).1
      rw [norm_mul, norm_mul, show (((2 * k + 1 : ℕ) : ℂ) + 1) = ((2 * k + 2 : ℝ) : ℂ) by push_cast; ring, show (1 / 2 - ((2 * k + 1 : ℕ) : ℂ)) = ((-(2 * k + 1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_neg, Real.norm_of_nonneg (by positivity)] at h
      field_simp; linear_combination 2 * h
    have c3 : ‖pcfDn (2 * k + 2) 0‖ = (2 * k + 1) * ‖pcfDn (2 * k) 0‖ := by
      have h : pcfDn (2 * k + 2) 0 = 0 * pcfDn (2 * k + 1) 0 - (((2 * k : ℕ) : ℂ) + 1) * pcfDn (2 * k) 0 := (pcfD_rec 0).1 (2 * k)
      rw [h, zero_mul, zero_sub, norm_neg, norm_mul, show (((2 * k : ℕ) : ℂ) + 1) = ((2 * k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have c4 : pcfUr (2 * k - 1) 0 = (2 * k + 1 / 2) * pcfUr (2 * k + 1) 0 := by
      have h := pcfU_three_term ((2 * k : ℝ) : ℂ) ((0 : ℝ) : ℂ)
      rw [show ((2 * k : ℝ) : ℂ) - 1 = ((2 * k - 1 : ℝ) : ℂ) by push_cast; ring, show ((2 * k : ℝ) : ℂ) + 1 = ((2 * k + 1 : ℝ) : ℂ) by push_cast; ring, (pcf_ofReal _ _).1, (pcf_ofReal _ _).1, (pcf_ofReal _ _).1] at h
      have h' : (0 : ℝ) * pcfUr (2 * k) 0 - pcfUr (2 * k - 1) 0 + (2 * k + 1 / 2) * pcfUr (2 * k + 1) 0 = 0 := by
        apply ofReal_injective; push_cast at h ⊢; linear_combination h
      linarith
    simp only [hv]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, c2, c1, c3, c4, show 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * k + 1 by push_cast; ring]
    field_simp
  have hv0 (k : ℕ) : 0 ≤ v k := mul_nonneg (mul_nonneg (norm_nonneg _) (by
    rcases k with _ | k
    · have h := pcfU_three_term ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ)
      rw [show ((0 : ℝ) : ℂ) - 1 = ((-1 : ℝ) : ℂ) by push_cast; ring, show ((0 : ℝ) : ℂ) + 1 = ((1 : ℝ) : ℂ) by push_cast; ring, (pcf_ofReal _ _).1, (pcf_ofReal _ _).1, (pcf_ofReal _ _).1] at h
      have h' : (0 : ℝ) * pcfUr 0 0 - pcfUr (-1) 0 + (0 + 1 / 2) * pcfUr 1 0 = 0 := by
        apply ofReal_injective; push_cast at h ⊢; linear_combination h
      have := pcfUr_pos (a := 1) (by norm_num) 0
      rw [show 2 * ((0 : ℕ) : ℝ) - 1 = -1 by push_cast; ring]; linarith
    · exact (pcfUr_pos (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) _).le)) (norm_nonneg _)
  have hv1 : 0 < v 1 := by
    have h1 : Ring.choose (1 / 2 : ℂ) 2 ≠ 0 := fun h0 => by
      have h := (choose_rules (1 / 2) 1).1
      rw [show 1 + 1 = 2 by norm_num, h0, Ring.choose_one_right] at h; norm_num at h
    have h2 : pcfDn 2 0 ≠ 0 := by
      have h : pcfDn (0 + 2) 0 = 0 * pcfDn (0 + 1) 0 - (((0 : ℕ) : ℂ) + 1) * pcfDn 0 0 := (pcfD_rec 0).1 0
      rw [zero_add] at h
      have h' : pcfDn 0 0 = 1 := by rw [pcfDn, show -((0 : ℕ) : ℂ) - 1 / 2 = -(1 / 2) by push_cast; ring, (dlmf_12_7_1 0).1, (dlmf_12_7_1 0).2]; simp
      rw [h, h']; simp
    have h3 := pcfUr_pos (a := 2 * ((1 : ℕ) : ℝ) - 1) (by norm_num) 0
    simp only [hv, mul_one]
    exact mul_pos (mul_pos (norm_pos_iff.2 h1) h3) (norm_pos_iff.2 h2)
  have hvlow (k : ℕ) (hk : 1 ≤ k) : v 1 ≤ (k : ℝ) ^ 2 * v k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hvrec k hk]
      refine ih.trans ?_
      have h1 : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 * k - 1 / 2) / (2 * k + 2)) := by
        push_cast; rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
      calc _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 * k - 1 / 2) / (2 * k + 2)) * v k := mul_le_mul_of_nonneg_right h1 (hv0 k)
        _ = _ := by ring
  -- the terms stay away from `0`
  have hTlow (k : ℕ) (hk : 1 ≤ k) : v 1 / 24 ≤ ‖T (2 * k)‖ := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := pcfUr_neg_one_ge (α := 2 * k - 1) (by linarith)
    have hp := pcfUr_pos (a := 2 * k - 1) (by linarith) 0
    have hp1 := pcfUr_pos (a := 2 * k - 1) (by linarith) (-1)
    have e : ‖T (2 * k)‖ = ‖Ring.choose (1 / 2 : ℂ) (2 * k)‖ * pcfUr (2 * k - 1) (-1) * ‖pcfDn (2 * k) 0‖ := by
      simp only [hT]
      rw [Real.tan_pi_div_four, ofReal_one, one_pow, mul_one, show (-(-1) - 1 / 2 : ℂ) = 1 / 2 by norm_num, show (((2 * k : ℕ) : ℂ) + -1) = ((2 * k - 1 : ℝ) : ℂ) by push_cast; ring, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
        (pcf_ofReal _ _).1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le]; rfl
    have h2 : v 1 / 24 ≤ (2 * k - 1) ^ 2 / 24 * v k := by
      have h3 := hvlow k hk
      have h4 : (k : ℝ) ^ 2 * v k ≤ (2 * k - 1) ^ 2 * v k := mul_le_mul_of_nonneg_right (by nlinarith) (hv0 k)
      linarith
    rw [e]
    have hc := norm_nonneg (Ring.choose (1 / 2 : ℂ) (2 * k))
    have hd := norm_nonneg (pcfDn (2 * k) 0)
    calc _ ≤ (2 * k - 1) ^ 2 / 24 * v k := h2
      _ ≤ ‖Ring.choose (1 / 2 : ℂ) (2 * k)‖ * (pcfUr (2 * k - 1) 0 * (1 + (2 * k - 1) ^ 2 / 24)) * ‖pcfDn (2 * k) 0‖ := by
        have : 0 ≤ v k := hv0 k
        simp only [hv] at this ⊢; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) hd
  have h5 := (hT0.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).norm
  rw [norm_zero] at h5
  have h6 := ge_of_tendsto h5 (by filter_upwards [eventually_ge_atTop 1] with k hk using hTlow k hk)
  linarith

end Azurite.DLMF
