/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Coeff
public import Azurite.Texts.DLMF.Chapter10.Section18Identities
public import Azurite.Texts.DLMF.Chapter10.Section17Real
public import Azurite.Texts.DLMF.Chapter2.Section11TerminantStirling

@[expose] public section

/-!
# DLMF 10.18.17: `M_ν²` for large argument

`(πx/2) M_ν(x)² = |√(πx/2) e^{−iω} H⁽¹⁾_ν(x)|²`. The Hankel expansion 10.17.5 on the positive axis
(`hankNorm1_real_expansion`) and the Cauchy product (`norm_cauchy_trunc_sub_le`) give
`(πx/2)M² = ∑_{p<n} c_p x^{−p} + O(x^{−n})`. The coefficients `c_p` are evaluated in
`Section18Coeff`.
-/

open Complex Filter Topology Set Asymptotics ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-- The Hankel expansion 10.17.5 on the positive axis, all real `ν`. -/
theorem hankNorm1_real_expansion (ν : ℝ) (n : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x →
    ‖hankNorm1 ν x - ∑ k ∈ Finset.range n, I ^ k * hankelA ν k / (x : ℂ) ^ k‖ ≤ C / x ^ n := by
  have hS := hankelH1_expansion_principal (ν : ℂ) (δ := π / 2) (by positivity) le_rfl n
  have hk : Tendsto (fun x : ℝ => (x : ℂ)) atTop
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | -π + π / 2 ≤ arg z ∧ arg z ≤ π - π / 2}) := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
    · simpa using tendsto_abs_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [arg_ofReal_of_nonneg hx.le]
      constructor <;> linarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := hS
  have hC' := hk.eventually (Filter.eventually_map.mp hC)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hC'.and (eventually_ge_atTop 1))
  refine ⟨C, max R 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hR x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hxn : 0 < x ^ n := pow_pos hx0 n
  have e : ∑ k ∈ Finset.range n, I ^ k * hankelA ν k * (x : ℂ) ^ (-(k : ℤ)) =
      ∑ k ∈ Finset.range n, I ^ k * hankelA ν k / (x : ℂ) ^ k :=
    Finset.sum_congr rfl fun k _ => by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  simp only [e] at h1
  rw [norm_div, zpow_neg, zpow_natCast, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx0.le, div_inv_eq_mul] at h1
  rw [le_div_iff₀ hxn]
  exact h1

/-- `|√(πx/2) e^{−iω} H⁽¹⁾_ν(x)|² = (πx/2) M_ν(x)²`. -/
theorem norm_hankNorm1_sq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖hankNorm1 ν x‖ ^ 2 = π / 2 * x * besselM ν x ^ 2 := by
  have hω : ‖cexp (-(I * hankelOmega ν x))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [hankelOmega]
  have hs : ‖(x : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Real.sqrt_eq_rpow]; norm_num
  rw [hankNorm1, norm_mul, norm_mul, norm_mul, hω, hs, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← besselM_eq_norm ν hx, mul_one]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx.le]

/-- DLMF's coefficients of 10.18.17, as reals. -/
noncomputable def besselM2CoeffR (ν : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 * (j : ℝ) + 1) / (2 * j + 2) * (4 * ν ^ 2 - (2 * j + 1) ^ 2))

theorem besselM2Coeff_ofReal (ν : ℝ) (k : ℕ) :
    besselM2Coeff ν k = (besselM2CoeffR ν k : ℂ) := by
  simp [besselM2Coeff, besselM2CoeffR]

/-- **DLMF 10.18.17**: `M_ν(x)² = (2/(πx)) ∑_{k<K} c_k/(2x)^{2k} + O(x^{−2K−1})`,
`c_k = (1·3⋯(2k−1))/(2·4⋯2k) (μ − 1)(μ − 9)⋯(μ − (2k−1)²)`, `μ = 4ν²`, all real `ν`. -/
theorem dlmf_10_18_17 (ν : ℝ) (K : ℕ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x →
    |besselM ν x ^ 2 - 2 / (π * x) *
      ∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k)| ≤ C / x ^ (2 * K + 1) := by
  set n := 2 * K
  obtain ⟨C1, R1, hR1, h1⟩ := hankNorm1_real_expansion ν n
  set g : ℕ → ℂ := fun k => I ^ k * hankelA ν k
  set g' : ℕ → ℂ := fun k => (-I) ^ k * hankelA ν k
  set B := ∑ k ∈ Finset.range n, ‖g k‖
  set Cc := ∑ k ∈ Finset.range n, ∑ s ∈ Finset.range n, ‖g k‖ * ‖g' s‖
  set D := Cc + |C1| * (2 * B + |C1|)
  refine ⟨2 / π * D, R1, hR1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hR1.trans hx
  have hx0 : 0 < x := by linarith
  have hxn : 0 < x ^ n := pow_pos hx0 n
  set N1 := hankNorm1 ν x
  set S := ∑ k ∈ Finset.range n, g k / (x : ℂ) ^ k
  set S' := ∑ k ∈ Finset.range n, g' k / (x : ℂ) ^ k
  have hS' : S' = conj S := by
    simp only [S, S', g, g', map_sum, map_div₀, map_mul, map_pow, conj_I, conj_ofReal,
      conj_hankelA]
  have hSb : ‖S‖ ≤ B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hx1))
  set ρ := N1 - S
  have hρ : ‖ρ‖ ≤ C1 / x ^ n := h1 x hx
  have hρ' : ‖ρ‖ ≤ |C1| / x ^ n := hρ.trans (by gcongr; exact le_abs_self _)
  have hρ1 : ‖ρ‖ ≤ |C1| := hρ'.trans (div_le_self (abs_nonneg _) (one_le_pow₀ hx1))
  -- `|N1|² − |S|²`
  have e1 : (((π / 2 * x * besselM ν x ^ 2 : ℝ)) : ℂ) - S * S' =
      ρ * conj S + S * conj ρ + ρ * conj ρ := by
    rw [← norm_hankNorm1_sq ν hx0, hS']
    push_cast
    rw [← Complex.mul_conj']
    simp only [ρ, map_sub]
    ring
  have b1 : ‖ρ * conj S + S * conj ρ + ρ * conj ρ‖ ≤ |C1| * (2 * B + |C1|) / x ^ n := by
    calc _ ≤ ‖ρ‖ * ‖S‖ + ‖S‖ * ‖ρ‖ + ‖ρ‖ * ‖ρ‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
          · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          · rw [norm_mul, Complex.norm_conj]
      _ = ‖ρ‖ * (2 * ‖S‖ + ‖ρ‖) := by ring
      _ ≤ |C1| / x ^ n * (2 * B + |C1|) := by
          gcongr
      _ = _ := by ring
  -- the Cauchy product
  have b2 := norm_cauchy_trunc_sub_le g g' n hx1
  have hconv : ∀ s, ∑ k ∈ Finset.range (s + 1), g k * g' (s - k) = hankelConv ν s := fun s => by
    rw [hankelConv, convC, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => I ^ i * hankelA ν i * ((-I) ^ j * hankelA ν j)) s]
  simp only [hconv] at b2
  have e2 : ∑ s ∈ Finset.range n, hankelConv ν s / (x : ℂ) ^ s =
      ((∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k) : ℝ) : ℂ) := by
    rw [show n = 2 * K from rfl, sum_range_two_mul_split]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hankelConv_closed ν k).1, (hankelConv_closed ν k).2, besselM2Coeff_ofReal, zero_div,
      add_zero, mul_pow, pow_mul, pow_mul]
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    field_simp
    ring
  rw [e2] at b2
  -- combine
  have hmain : |π / 2 * x * besselM ν x ^ 2 -
      ∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k)| ≤ D / x ^ n := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    have := norm_add_le ((((π / 2 * x * besselM ν x ^ 2 : ℝ)) : ℂ) - S * S')
      (S * S' - ((∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k) : ℝ) : ℂ))
    rw [e1] at this
    push_cast at this b2 ⊢
    calc _ = ‖(ρ * conj S + S * conj ρ + ρ * conj ρ) + (S * S' -
          ∑ k ∈ Finset.range K, (besselM2CoeffR ν k : ℂ) / (2 * (x : ℂ)) ^ (2 * k))‖ := by
          congr 1
          rw [← e1]; push_cast; ring
      _ ≤ |C1| * (2 * B + |C1|) / x ^ n + Cc / x ^ n := (norm_add_le _ _).trans
          (add_le_add b1 (by simpa using b2))
      _ = D / x ^ n := by simp only [D]; ring
  have hπ := Real.pi_pos
  rw [show besselM ν x ^ 2 - 2 / (π * x) *
      ∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k) =
      2 / (π * x) * (π / 2 * x * besselM ν x ^ 2 -
        ∑ k ∈ Finset.range K, besselM2CoeffR ν k / (2 * x) ^ (2 * k)) by
    field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (π * x))]
  calc 2 / (π * x) * |_| ≤ 2 / (π * x) * (D / x ^ n) := by gcongr
    _ = 2 / π * D / x ^ (2 * K + 1) := by simp only [n]; rw [pow_succ]; field_simp

/-! ### Integrating asymptotic bounds from `∞` -/

/-- If `h → 0` at `∞` and `|h′(t)| ≤ C/t^{m+2}` on `[X, ∞)`, then
`|h(x)| ≤ C/((m+1)x^{m+1})` there. -/
theorem abs_le_of_deriv_tail {h h' : ℝ → ℝ} {X C : ℝ} {m : ℕ} (hX : 0 < X)
    (hd : ∀ t, X ≤ t → HasDerivAt h (h' t) t) (hb : ∀ t, X ≤ t → |h' t| ≤ C / t ^ (m + 2))
    (hlim : Tendsto h atTop (𝓝 0)) : ∀ x, X ≤ x → |h x| ≤ C / ((m + 1) * x ^ (m + 1)) := by
  set u : ℝ → ℝ := fun t => C / ((m + 1) * t ^ (m + 1))
  have hu : ∀ t, X ≤ t → HasDerivAt u (-(C / t ^ (m + 2))) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hX ht
    have h1 := ((hasDerivAt_pow (m + 1) t).const_mul ((m : ℝ) + 1)).inv
      (by positivity : ((m : ℝ) + 1) * t ^ (m + 1) ≠ 0) |>.const_mul C
    convert h1 using 1
    · funext y; simp only [u, div_eq_mul_inv, Pi.inv_apply]
    · field_simp
      push_cast
      ring
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => ((m : ℝ) + 1) * t ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega)).const_mul_atTop (by positivity)
    simpa [u] using this.const_div_atTop C
  -- a monotone function tending to `0` is `≤ 0`
  have key : ∀ ψ ψ' : ℝ → ℝ, (∀ t, X ≤ t → HasDerivAt ψ (ψ' t) t) → (∀ t, X ≤ t → 0 ≤ ψ' t) →
      Tendsto ψ atTop (𝓝 0) → ∀ x, X ≤ x → ψ x ≤ 0 := by
    intro ψ ψ' hψ hψ' hψl x hx
    have hmono : MonotoneOn ψ (Ici X) :=
      monotoneOn_of_deriv_nonneg (convex_Ici X)
        (fun t ht => (hψ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hψ t (interior_subset ht)).deriv]; exact hψ' t (interior_subset ht))
    refine ge_of_tendsto hψl ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hx (hx.trans hy) hy
  intro x hx
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb X le_rfl)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (by
      have := pow_pos hX (m + 2); linarith)
  have h1 := key (fun t => h t - u t) (fun t => h' t + C / t ^ (m + 2))
    (fun t ht => by
      have := (hd t ht).fun_sub (hu t ht)
      simpa [sub_neg_eq_add] using this)
    (fun t ht => by linarith [neg_abs_le (h' t), hb t ht])
    (by simpa using hlim.sub hu0) x hx
  have h2 := key (fun t => -h t - u t) (fun t => -h' t + C / t ^ (m + 2))
    (fun t ht => by
      have := (hd t ht).fun_neg.fun_sub (hu t ht)
      simpa [sub_neg_eq_add] using this)
    (fun t ht => by linarith [le_abs_self (h' t), hb t ht])
    (by simpa using hlim.neg.sub hu0) x hx
  rw [abs_le]
  constructor <;> simp only [u] at h1 h2 <;> linarith

/-! ### The leading behaviour of `N_ν²` -/

/-- `(πx/2) N_ν(x)² = 1 + O(x^{−2})`, from 10.17.11 with two terms. -/
theorem besselN_sq_leading (ν : ℝ) : ∃ C R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x →
    |π / 2 * x * besselN ν x ^ 2 - 1| ≤ C / x ^ 2 := by
  obtain ⟨C0, R0, h0⟩ := dlmf_10_17_11 (ν : ℂ) (δ := π / 2) (by positivity) le_rfl 1
  set b : ℝ := (4 * ν ^ 2 + 3) / 8
  have hb : hankelB (ν : ℂ) 1 = (b : ℂ) := by rw [hankelB_one]; simp only [b]; push_cast; ring
  set C := 2 * |C0| + (|b| + |C0|) ^ 2
  refine ⟨C, max 1 (Real.exp R0), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hxR : R0 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨ρ, hρ, heq⟩ := h0 (Real.log x : ℂ) (by simp; linarith [Real.pi_pos])
    (by simp; linarith [Real.pi_pos]) (by simpa using hxR)
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx0.le).symm
  have hd := deriv_hankelH1_eq (ν := (ν : ℂ)) (ofReal_mem_slitPlane_pos hx0)
  rw [hlog] at hd
  rw [← hd] at heq
  rw [Complex.ofReal_re] at hρ
  have hew : cexp (Real.log x : ℂ) = x := by rw [← Complex.ofReal_exp, Real.exp_log hx0]
  have hρ' : ‖ρ‖ ≤ |C0| / x ^ 2 := by
    refine hρ.trans ?_
    rw [show ((1 + 1 : ℕ) : ℝ) * Real.log x = Real.log (x ^ 2) by
      rw [Real.log_pow], Real.exp_neg, Real.exp_log (by positivity),
      ← div_eq_mul_inv]
    gcongr
    exact le_abs_self _
  set z : ℂ := I * (b : ℂ) / x + ρ
  have hsum : ∑ k ∈ Finset.range (1 + 1), I ^ k * hankelB (ν : ℂ) k * cexp (-(k : ℂ) *
      (Real.log x : ℂ)) + ρ = 1 + z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, pow_one,
      Nat.cast_one, neg_mul, one_mul, hb]
    rw [Complex.exp_neg, hew, hankelB_zero]
    simp only [z]; field_simp; ring
  rw [hsum] at heq
  have hnorm : ‖deriv (hankelH1 ν) x‖ = Real.sqrt (2 / π) * (Real.sqrt x)⁻¹ * ‖1 + z‖ := by
    rw [heq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp]
    have h1 : (-((Real.log x : ℂ) / 2)).re = Real.log ((Real.sqrt x)⁻¹) := by
      rw [Real.log_inv, Real.log_sqrt hx0.le]; simp
    have h2 : (I * hankelOmega (ν : ℂ) (cexp (Real.log x : ℂ))).re = 0 := by
      rw [hew]; simp [hankelOmega]
    rw [h1, h2, Real.exp_zero, mul_one, Real.exp_log (by positivity)]
  have hN : π / 2 * x * besselN ν x ^ 2 = ‖1 + z‖ ^ 2 := by
    rw [besselN_eq_norm ν hx0, hnorm, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow,
      Real.sq_sqrt hx0.le]
    field_simp
  rw [hN]
  -- `|1 + z|² − 1 = 2ℜz + |z|²`, `ℜz = ℜρ`
  have hre : (1 + z).re = 1 + ρ.re := by simp [z]
  have hz : ‖z‖ ≤ (|b| + |C0|) / x := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hx0.le]
    have : |C0| / x ^ 2 ≤ |C0| / x := by
      gcongr; nlinarith
    rw [add_div]; linarith
  have hsq : ‖1 + z‖ ^ 2 - 1 = 2 * ρ.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, hre]
    simp [z]; ring
  rw [hsq]
  have h1 : |2 * ρ.re| ≤ 2 * |C0| / x ^ 2 := by
    rw [abs_mul, abs_two, mul_div_assoc]
    have := (Complex.abs_re_le_norm ρ).trans hρ'
    linarith
  have h2 : ‖z‖ ^ 2 ≤ (|b| + |C0|) ^ 2 / x ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rwa [div_pow] at this
  calc |2 * ρ.re + ‖z‖ ^ 2| ≤ |2 * ρ.re| + |‖z‖ ^ 2| := abs_add_le _ _
    _ = |2 * ρ.re| + ‖z‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖z‖)]
    _ ≤ 2 * |C0| / x ^ 2 + (|b| + |C0|) ^ 2 / x ^ 2 := add_le_add h1 h2
    _ = C / x ^ 2 := by simp only [C]; ring

/-! ### The coefficients of `N_ν²` (10.18.19, 10.18.20) -/

/-- DLMF's coefficients `e_k` of `(2x)^{−2k}` in 10.18.19: `e_0 = 1`,
`e_{k+1} = −d_k (μ − (2k+3)(2k+1)²)/(2k+2)` with `d_k = besselM2CoeffR ν k`. -/
noncomputable def besselN2CoeffR (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(besselM2CoeffR ν k / (2 * k + 2) * (4 * ν ^ 2 - (2 * k + 3) * (2 * k + 1) ^ 2))

theorem besselM2CoeffR_succ (ν : ℝ) (k : ℕ) : besselM2CoeffR ν (k + 1) =
    besselM2CoeffR ν k * ((2 * (k : ℝ) + 1) / (2 * k + 2) * (4 * ν ^ 2 - (2 * k + 1) ^ 2)) :=
  Finset.prod_range_succ _ _

/-- `e_{k+1} = −d_{k+1}(2k+3)/(2k+1) + μ d_k` (the recurrence behind 10.18.10). -/
theorem besselN2CoeffR_rel (ν : ℝ) (k : ℕ) :
    besselN2CoeffR ν (k + 1) =
      -(besselM2CoeffR ν (k + 1) * (2 * k + 3) / (2 * k + 1)) + 4 * ν ^ 2 * besselM2CoeffR ν k := by
  rw [besselN2CoeffR, besselM2CoeffR_succ]
  have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem doubleFactorial_two_mul_add_one (k : ℕ) :
    ((2 * k + 1).doubleFactorial : ℝ) = (2 * k + 1) * ((2 * k - 1).doubleFactorial : ℝ) := by
  rcases k with _ | k
  · simp
  · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, Nat.doubleFactorial_add_two,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    push_cast; ring

theorem prod_odd_div_even (k : ℕ) :
    ∏ j ∈ Finset.range k, ((2 * (j : ℝ) + 1) / (2 * j + 2)) =
      ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      doubleFactorial_two_mul_add_one, show 2 * (k + 1) = 2 * k + 2 by ring,
      Nat.doubleFactorial_add_two]
    have h1 : ((2 * k).doubleFactorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    push_cast
    field_simp

/-- **DLMF 10.18.17** coefficients in DLMF's form:
`d_k = (1·3⋯(2k−1))/(2·4⋯2k) ∏_{j<k}(μ − (2j+1)²)`. -/
theorem besselM2CoeffR_eq (ν : ℝ) (k : ℕ) :
    besselM2CoeffR ν k = ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) *
      ∏ j ∈ Finset.range k, (4 * ν ^ 2 - (2 * j + 1) ^ 2) := by
  rw [besselM2CoeffR, Finset.prod_mul_distrib, prod_odd_div_even]

/-- **DLMF 10.18.20**: for `k ≥ 2` the coefficient of `(2x)^{−2k}` in 10.18.19 is
`−((2k−3)!!/(2k)!!) (μ − 1)(μ − 9)⋯(μ − (2k−3)²)(μ − (2k+1)(2k−1)²)` (here `k + 1` in place of
DLMF's `k`, any `k ≥ 0`). -/
theorem dlmf_10_18_20 (ν : ℝ) (k : ℕ) :
    besselN2CoeffR ν (k + 1) =
      -(((2 * k - 1).doubleFactorial : ℝ) / ((2 * k + 2).doubleFactorial : ℝ) *
        (∏ j ∈ Finset.range k, (4 * ν ^ 2 - (2 * j + 1) ^ 2)) *
          (4 * ν ^ 2 - (2 * k + 3) * (2 * k + 1) ^ 2)) := by
  rw [besselN2CoeffR, besselM2CoeffR_eq, Nat.doubleFactorial_add_two]
  have h1 : ((2 * k).doubleFactorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  push_cast
  field_simp

/-- The first terms of 10.18.19: `e_0 = 1`, `e_1 = −(μ − 3)/2`, `e_2 = −(μ − 1)(μ − 45)/8`. -/
theorem besselN2CoeffR_first (ν : ℝ) :
    besselN2CoeffR ν 0 = 1 ∧ besselN2CoeffR ν 1 = -(1 / 2 * (4 * ν ^ 2 - 3)) ∧
      besselN2CoeffR ν 2 = -(1 / (2 * 4) * ((4 * ν ^ 2 - 1) * (4 * ν ^ 2 - 45))) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [besselN2CoeffR, besselM2CoeffR]
  · simp [besselN2CoeffR, besselM2CoeffR]; ring

end Azurite.DLMF
