/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21LargeSigmaZero

@[expose] public section

/-!
# DLMF 10.21.27, 10.21.28, 10.21.36–10.21.39

From `besselSigma_large`: **10.21.27** `σ_ν(t) ∼ ν ∑ α′_k ν^{−2k/3}` (`t ≥ 0`), and with
`cyl_expansion`, the Lipschitz bound and `sigma_residual`, **10.21.28**
`𝒞_ν(σ_ν(t)) ∼ (2/ν)^{1/3}/(πN(−2^{1/3}α′)) ∑ β′_k ν^{−2k/3}` (`B_t(α′) = 1/(πN)`). At `t = m − 1`
and `m − ½`: **10.21.36–10.21.39** for `j′_{ν,m}`, `y′_{ν,m}`, `J_ν(j′_{ν,m})`, `Y_ν(y′_{ν,m})`.
(DLMF states 10.21.27 for `t > −1/6`; `σ_ν(t)` is defined here for `t ≥ 0`.)
-/

open Filter Topology Set Complex Polynomial
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.21.27**: `σ_ν(t) ∼ ν ∑_k α′_k ν^{−2k/3}` as `ν → ∞` (`t ≥ 0` fixed), `α′_k` at
`α′ = α′(t)` of 10.21.29 (printed values 10.21.30). -/
theorem dlmf_10_21_27 {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselSigma ν t - ν * ∑ k ∈ Finset.range n,
          besselZeroAD (besselZeroAlphaD t) k / ν ^ (2 * k / 3 : ℝ)| ≤
        C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  set α := besselZeroAlphaD t
  obtain ⟨M, R, hR, h⟩ := besselSigma_large ht n
  refine ⟨|M| + |besselZeroAD α n| + |besselZeroAD α (n + 1)|, max R 1, fun ν hν => ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hν)
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  obtain ⟨a, ha, hσ⟩ := h ν ((le_max_left _ _).trans hν)
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 0 < w := rpow_third_pos hν0
  have hw3 : w ^ 3 = ν := rpow_third_cube hν0.le
  have hw1 : 1 ≤ w := by
    by_contra hc; push Not at hc
    have := pow_lt_one₀ hw.le hc (by norm_num : (3 : ℕ) ≠ 0); linarith
  set ε := w⁻¹ ^ 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)
  have hsum : ∀ m : ℕ, ν * ∑ k ∈ Finset.range m, besselZeroAD α k / ν ^ (2 * k / 3 : ℝ) =
      ∑ k ∈ Finset.range m, besselZeroAD α k * (ν * ε ^ k) := by
    intro m; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc', mul_comm ν, mul_div_assoc, div_rpow_two_k_third hν0]
  have hνε : ν * ε = w := by
    rw [show ε = w⁻¹ ^ 2 from rfl, ← hw3]; field_simp
  have hδ : (sDelta α n).eval ε = ∑ k ∈ Finset.range n, besselZeroAD α (k + 2) * ε ^ (k + 1) := by
    rw [sDelta_eq_sum, eval_finsetSum]; simp
  have hfull : ∑ k ∈ Finset.range (n + 2), besselZeroAD α k * (ν * ε ^ k) =
      ν + (α + (sDelta α n).eval ε) * w := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hδ]
    simp only [pow_zero, mul_one]
    rw [add_mul, Finset.sum_mul]
    have : ∀ k ∈ Finset.range n, besselZeroAD α (k + 1 + 1) * (ν * ε ^ (k + 1 + 1)) =
        besselZeroAD α (k + 2) * ε ^ (k + 1) * w := by
      intro k _
      rw [show ε ^ (k + 1 + 1) = ε * ε ^ (k + 1) by ring, ← mul_assoc ν, hνε]; ring
    rw [Finset.sum_congr rfl this]
    have h1 : besselZeroAD α (0 + 1) = α := rfl
    have h0 : besselZeroAD α 0 = 1 := rfl
    rw [h1, h0, zero_add, pow_one]
    linear_combination α * hνε
  have herr : |besselSigma ν t - ∑ k ∈ Finset.range (n + 2), besselZeroAD α k * (ν * ε ^ k)| ≤
      |M| * (ν * ε ^ n) := by
    rw [hfull, hσ, show ν + a * w - (ν + (α + (sDelta α n).eval ε) * w) =
      (a - (α + (sDelta α n).eval ε)) * w by ring, abs_mul, abs_of_pos hw]
    calc |a - (α + (sDelta α n).eval ε)| * w ≤ M * ε ^ (n + 1) * w := by gcongr
      _ ≤ |M| * ε ^ (n + 1) * w := by gcongr; exact le_abs_self _
      _ = |M| * (ε ^ n * (ε * w)) := by ring
      _ ≤ |M| * (ε ^ n * ν) := by
        have hεw : ε * w = w⁻¹ := by rw [show ε = w⁻¹ ^ 2 from rfl]; field_simp
        gcongr
        rw [hεw]; exact (inv_le_one_of_one_le₀ hw1).trans hν1
      _ = _ := by ring
  rw [hsum n, div_rpow_two_k_third hν0]
  rw [show n + 2 = n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ] at herr
  have hεn1 : ν * ε ^ (n + 1) ≤ ν * ε ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1 (Nat.le_succ n)) hν0.le
  have t1 : |besselZeroAD α n * (ν * ε ^ n)| ≤ |besselZeroAD α n| * (ν * ε ^ n) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hν0.le (pow_nonneg hε0.le n))]
  have t2 : |besselZeroAD α (n + 1) * (ν * ε ^ (n + 1))| ≤ |besselZeroAD α (n + 1)| * (ν * ε ^ n) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hν0.le (pow_nonneg hε0.le _))]
    exact mul_le_mul_of_nonneg_left hεn1 (abs_nonneg _)
  set S := ∑ k ∈ Finset.range n, besselZeroAD α k * (ν * ε ^ k)
  have := abs_sub_le (besselSigma ν t) (S + besselZeroAD α n * (ν * ε ^ n) +
    besselZeroAD α (n + 1) * (ν * ε ^ (n + 1))) S
  have h3 : |S + besselZeroAD α n * (ν * ε ^ n) + besselZeroAD α (n + 1) * (ν * ε ^ (n + 1)) - S| ≤
      |besselZeroAD α n| * (ν * ε ^ n) + |besselZeroAD α (n + 1)| * (ν * ε ^ n) := by
    rw [show S + besselZeroAD α n * (ν * ε ^ n) + besselZeroAD α (n + 1) * (ν * ε ^ (n + 1)) - S =
      besselZeroAD α n * (ν * ε ^ n) + besselZeroAD α (n + 1) * (ν * ε ^ (n + 1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add t1 t2)
  have e : ν * ε ^ n = ν * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ n := rfl
  rw [← e]
  linarith only [this, herr, h3]

/-- **DLMF 10.21.36**: `j′_{ν,m} ∼ ν ∑ α′_k ν^{−2k/3}` with `α′ = −2^{−1/3}a′_m`. -/
theorem dlmf_10_21_36 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselJdZero ν m - ν * ∑ k ∈ Finset.range n,
          besselZeroAD (-airyZeroAD m / cbrt2) k / ν ^ (2 * k / 3 : ℝ)| ≤
        C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  have hm' : (0 : ℝ) ≤ m - 1 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
  obtain ⟨C, R, h⟩ := dlmf_10_21_27 hm' n
  rw [besselZeroAlphaD_nat] at h
  exact ⟨C, R, h⟩

/-- **DLMF 10.21.37**: `y′_{ν,m} ∼ ν ∑ α′_k ν^{−2k/3}` with `α′ = −2^{−1/3}b′_m`. -/
theorem dlmf_10_21_37 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      |besselYdZero ν m - ν * ∑ k ∈ Finset.range n,
          besselZeroAD (-airyZeroBD m / cbrt2) k / ν ^ (2 * k / 3 : ℝ)| ≤
        C * (ν / ν ^ (2 * n / 3 : ℝ)) := by
  have hm' : (0 : ℝ) ≤ m - 1 / 2 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                       linarith
  obtain ⟨C, R, h⟩ := dlmf_10_21_27 hm' n
  rw [besselZeroAlphaD_half] at h
  exact ⟨C, R, h⟩

/-! ### `𝒞_ν(σ_ν(t))` -/

set_option maxHeartbeats 1000000 in
/-- **`𝒞_ν(σ_ν(t)) = 2^{1/3}w⁻¹ B_t(α′) ∑_{k ≤ N} β′_k εᵏ + O(w⁻¹ε^{N+1})`**. -/
theorem besselSigmaC_large {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ ν : ℝ, R ≤ ν →
      ‖cylinderCt ν t (besselSigma ν t) -
          (cbrt2 : ℂ) * (((ν ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) *
            ((1 / (π * airyN (-(cbrt2 * besselZeroAlphaD t))) : ℝ) : ℂ) *
            ((∑ k ∈ Finset.range (N + 1), besselZeroBD (besselZeroAlphaD t) k *
              ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ k : ℝ) : ℂ)‖ ≤
        C * ((ν ^ (1 / 3 : ℝ))⁻¹ * ((ν ^ (1 / 3 : ℝ))⁻¹ ^ 2) ^ (N + 1)) := by
  set α := besselZeroAlphaD t
  have hα : 0 < α := besselZeroAlphaD_pos ht
  set A2 := α + 2 with hA2
  have hA2p : 0 < A2 := by positivity
  have hBα := zB_besselZeroAlphaD ht
  obtain ⟨L0, hL0⟩ := zB_bound (A2 + 1)
  set L := |L0|
  have hL : 0 ≤ L := abs_nonneg _
  have hLb : ∀ x : ℝ, |x| ≤ A2 + 1 → ‖zB t x‖ ≤ L ∧ ‖zBD t x‖ ≤ L := fun x hx =>
    ⟨(hL0 t x hx).1.trans (le_abs_self _), (hL0 t x hx).2.trans (le_abs_self _)⟩
  obtain ⟨M, R0, hR0, hloc⟩ := besselSigma_large ht N
  obtain ⟨Kr, Kd, εr, hεr, hres⟩ := sigma_residual ht N
  obtain ⟨Kc, Rc, hRc, hcyl⟩ := cyl_expansion t N hA2p.le
  set K' := ∑ j ∈ Finset.range (N + 1),
    (tlAbs (zpDPow 1 (zIn j)).1 A2 + tlAbs (zpDPow 1 (zIn j)).2 A2)
  have hK' : 0 ≤ K' := Finset.sum_nonneg fun j _ =>
    add_nonneg (tlAbs_nonneg _ hA2p.le) (tlAbs_nonneg _ hA2p.le)
  set ε1 := min (min εr 1) (1 / (|M| + 1))
  have hε1 : 0 < ε1 := lt_min (lt_min hεr one_pos) (by positivity)
  set T := max 1 (1 / ε1)
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨|Kc| + cbrt2 * (L * K' * |M| + |Kr|), max (max R0 Rc) (T ^ 3),
    lt_of_lt_of_le hR0 ((le_max_left _ _).trans (le_max_left _ _)), fun ν hν => ?_⟩
  have hν0' : R0 ≤ ν := (le_max_left _ _).trans ((le_max_left _ _).trans hν)
  have hνc : Rc ≤ ν := (le_max_right _ _).trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := hR0.trans_le hν0'
  set w := ν ^ (1 / 3 : ℝ) with hwdef
  have hw : 0 < w := rpow_third_pos hν0
  have hwT : T ≤ w := le_rpow_third (by linarith only [hT1]) ((le_max_right _ _).trans hν)
  have hwi : 0 < w⁻¹ := inv_pos.2 hw
  have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hT1.trans hwT)
  have hwε1 : w⁻¹ ≤ ε1 := by
    rw [inv_le_comm₀ hw hε1]
    exact (by rw [one_div] : ε1⁻¹ = 1 / ε1) ▸ ((le_max_right 1 (1 / ε1)).trans hwT)
  set ε := w⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hεε1 : ε ≤ ε1 := (pow_le_of_le_one hwi.le hwi1 (by norm_num)).trans hwε1
  have hε1' : ε ≤ 1 := hεε1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεr' : |ε| ≤ εr := by
    rw [abs_of_pos hε0]; exact hεε1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεM : ε * (|M| + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hεε1.trans (min_le_right _ _))
  obtain ⟨a, ha, hσ⟩ := hloc ν hν0'
  obtain ⟨-, hδ1, -, hΦ⟩ := hres ε hεr'
  rw [abs_of_pos hε0] at hΦ
  set δ := (sDelta α N).eval ε
  set x0 := α + δ with hx0
  set E := ε ^ (N + 1)
  have hE0 : 0 < E := by positivity
  have hEε : E ≤ ε := pow_le_of_le_one hε0.le hε1' (by omega)
  have haM : |a - x0| ≤ |M| * E := ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0.le)
  have haM1 : |a - x0| ≤ 1 := by
    have : |M| * E ≤ |M| * ε := mul_le_mul_of_nonneg_left hEε (abs_nonneg _)
    linarith only [haM, this, hεM, hε0]
  have hx0A : |x0| ≤ A2 := by
    have := abs_add_le α δ; rw [abs_of_pos hα] at this; rw [hA2]; linarith only [this, hδ1]
  have haA : |a| ≤ A2 := by
    have h1 := abs_sub_abs_le_abs_sub a x0
    have h2 := abs_add_le α δ
    rw [abs_of_pos hα] at h2
    rw [hA2]; linarith only [h1, h2, hδ1, haM1]
  have hC := hcyl a haA ν hνc
  rw [← hσ] at hC
  have hlip := zChain_lipschitz (hasDerivAt_zB t) (hasDerivAt_zBD t)
    (fun x hx => hLb x (by linarith only [hx])) zIn N (by rw [abs_of_pos hε0]; exact hε1')
    hx0A haA
  set Φ := zChain (zB t) (zBD t) zIn N ε 0
  set S : ℂ := ((∑ k ∈ Finset.range (N + 1), besselZeroBD α k * ε ^ k : ℝ) : ℂ)
  have hwE : w⁻¹ ^ (2 * N + 3) = w⁻¹ * E := by
    show w⁻¹ ^ (2 * N + 3) = w⁻¹ * (w⁻¹ ^ 2) ^ (N + 1)
    rw [← pow_mul, ← pow_succ']; ring_nf
  rw [hwE] at hC
  rw [hBα] at hΦ
  have e : cylinderCt ν t (besselSigma ν t) - (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) *
        ((1 / (π * airyN (-(cbrt2 * α))) : ℝ) : ℂ) * S =
      (cylinderCt ν t (besselSigma ν t) - (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * Φ a) +
        (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (Φ a - Φ x0) +
        (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) *
          (Φ x0 - ((1 / (π * airyN (-(cbrt2 * α))) : ℝ) : ℂ) * S) := by ring
  have hcw : ‖(cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ)‖ = cbrt2 * w⁻¹ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos cbrt2_pos, abs_of_pos hwi]
  have hcw0 : 0 ≤ cbrt2 * w⁻¹ := mul_nonneg cbrt2_pos.le hwi.le
  rw [e]
  have h2 : ‖(cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * (Φ a - Φ x0)‖ ≤ cbrt2 * w⁻¹ * (L * K' * (|M| * E)) := by
    rw [norm_mul, hcw]
    exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left haM
      (mul_nonneg hL hK'))) hcw0
  have h3 : ‖(cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) *
      (Φ x0 - ((1 / (π * airyN (-(cbrt2 * α))) : ℝ) : ℂ) * S)‖ ≤ cbrt2 * w⁻¹ * (|Kr| * E) := by
    rw [norm_mul, hcw]
    exact mul_le_mul_of_nonneg_left (hΦ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE0.le)) hcw0
  have h1 : ‖cylinderCt ν t (besselSigma ν t) - (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * Φ a‖ ≤
      |Kc| * (w⁻¹ * E) := hC.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc _ ≤ |Kc| * (w⁻¹ * E) + cbrt2 * w⁻¹ * (L * K' * (|M| * E)) + cbrt2 * w⁻¹ * (|Kr| * E) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by ring

theorem two_div_rpow_third {ν : ℝ} (hν : 0 < ν) :
    (2 / ν) ^ (1 / 3 : ℝ) = cbrt2 * (ν ^ (1 / 3 : ℝ))⁻¹ := by
  rw [Real.div_rpow (by norm_num) hν.le, cbrt2, div_eq_mul_inv]

/-- **DLMF 10.21.28**: `𝒞_ν(σ_ν(t)) ∼ (2/ν)^{1/3}/(πN(−2^{1/3}α′)) ∑_k β′_k ν^{−2k/3}`
(`β′_k = besselZeroBD α′ k`, printed values 10.21.31). -/
theorem dlmf_10_21_28 {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖cylinderCt ν t (besselSigma ν t) -
          (((2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (-(cbrt2 * besselZeroAlphaD t))) *
            ∑ k ∈ Finset.range n, besselZeroBD (besselZeroAlphaD t) k / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (1 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  set α := besselZeroAlphaD t
  set Nα := airyN (-(cbrt2 * α))
  have hNα : 0 < Nα := airyN_pos _
  obtain ⟨C, R, hR, h⟩ := besselSigmaC_large ht n
  have hc0 := cbrt2_pos
  refine ⟨|C| / cbrt2 + |besselZeroBD α n| / (π * Nα), max R 1, fun ν hν => ?_⟩
  have hν0 : 0 < ν := hR.trans_le ((le_max_left _ _).trans hν)
  have hm := h ν ((le_max_left _ _).trans hν)
  set w := ν ^ (1 / 3 : ℝ)
  have hw : 0 < w := rpow_third_pos hν0
  have hw1 : 1 ≤ w := Real.one_le_rpow ((le_max_right _ _).trans hν) (by norm_num)
  set ε := w⁻¹ ^ 2 with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw1)
  set P := cbrt2 * w⁻¹ / (π * Nα)
  have hP0 : 0 ≤ P := by have := Real.pi_pos; have := inv_pos.2 hw; positivity
  have hP : (2 / ν) ^ (1 / 3 : ℝ) / (π * Nα) = P := by rw [two_div_rpow_third hν0]
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m, besselZeroBD α k / ν ^ (2 * k / 3 : ℝ) =
      ∑ k ∈ Finset.range m, besselZeroBD α k * ε ^ k := fun m =>
    Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_one_div, inv_rpow_two_k_third hν0]
  have hmain : (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) * ((1 / (π * Nα) : ℝ) : ℂ) *
      ((∑ k ∈ Finset.range (n + 1), besselZeroBD α k * ε ^ k : ℝ) : ℂ) =
      ((P * ∑ k ∈ Finset.range n, besselZeroBD α k * ε ^ k : ℝ) : ℂ) +
        ((P * (besselZeroBD α n * ε ^ n) : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ]; simp only [P]; push_cast; ring
  change ‖cylinderCt ν t (besselSigma ν t) - (cbrt2 : ℂ) * ((w⁻¹ : ℝ) : ℂ) *
    ((1 / (π * Nα) : ℝ) : ℂ) * ((∑ k ∈ Finset.range (n + 1), besselZeroBD α k * ε ^ k : ℝ) : ℂ)‖ ≤
    C * (w⁻¹ * ε ^ (n + 1)) at hm
  rw [hmain] at hm
  rw [hP, hsum]
  have hdiff : cylinderCt ν t (besselSigma ν t) -
      ((P * ∑ k ∈ Finset.range n, besselZeroBD α k * ε ^ k : ℝ) : ℂ) =
      (cylinderCt ν t (besselSigma ν t) -
        (((P * ∑ k ∈ Finset.range n, besselZeroBD α k * ε ^ k : ℝ) : ℂ) +
          ((P * (besselZeroBD α n * ε ^ n) : ℝ) : ℂ))) + ((P * (besselZeroBD α n * ε ^ n) : ℝ) : ℂ) := by
    ring
  rw [hdiff]
  have ht2 : ‖(((P * (besselZeroBD α n * ε ^ n)) : ℝ) : ℂ)‖ ≤ P * (|besselZeroBD α n| * ε ^ n) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ n)]
  have herr : (2 / ν) ^ (1 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ) = cbrt2 * w⁻¹ * ε ^ n := by
    rw [div_eq_mul_one_div, inv_rpow_two_k_third hν0, two_div_rpow_third hν0]
  rw [herr]
  have hCε : C * (w⁻¹ * ε ^ (n + 1)) ≤ |C| * (w⁻¹ * ε ^ n) := by
    calc C * (w⁻¹ * ε ^ (n + 1)) ≤ |C| * (w⁻¹ * ε ^ (n + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C| * (w⁻¹ * ε ^ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hε0.le hε1 (by omega)) (by positivity)) (abs_nonneg _)
  have hπN : 0 < π * Nα := mul_pos Real.pi_pos hNα
  have e2 : (|C| / cbrt2 + |besselZeroBD α n| / (π * Nα)) * (cbrt2 * w⁻¹ * ε ^ n) =
      |C| * (w⁻¹ * ε ^ n) + P * (|besselZeroBD α n| * ε ^ n) := by
    have hc0' : cbrt2 ≠ 0 := hc0.ne'
    simp only [P]; field_simp
  rw [e2]
  exact (norm_add_le _ _).trans (add_le_add (hm.trans hCε) ht2)

/-- **DLMF 10.21.38**: `J_ν(j′_{ν,m}) ∼ (−1)^{m−1}(2/ν)^{1/3}/(πN(a′_m)) ∑_k β′_k ν^{−2k/3}`,
`β′_k` at `α′ = −2^{−1/3}a′_m`. -/
theorem dlmf_10_21_38 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖besselJ ν (besselJdZero ν m) -
          (((-1) ^ (m - 1) * (2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroAD m)) *
            ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroAD m / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (1 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have ht : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  obtain ⟨C, R, h⟩ := dlmf_10_21_28 ht n
  refine ⟨C, R, fun ν hν => ?_⟩
  have := h ν hν
  rw [besselZeroAlphaD_nat,
    show -(cbrt2 * (-airyZeroAD (j + 1) / cbrt2)) = airyZeroAD (j + 1) by field_simp [cbrt2_pos.ne'],
    show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℕ) by push_cast; ring, cylinderCt_nat] at this
  simp only [Nat.add_sub_cancel]
  rw [besselJdZero, show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℕ) by push_cast; ring,
    show ((((-1) ^ j * (2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroAD (j + 1))) *
      ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroAD (j + 1) / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ)) : ℂ) =
      (-1 : ℂ) ^ j * (((2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroAD (j + 1))) *
      ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroAD (j + 1) / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_sign_sub]
  exact this

/-- **DLMF 10.21.39**: `Y_ν(y′_{ν,m}) ∼ (−1)^{m−1}(2/ν)^{1/3}/(πN(b′_m)) ∑_k β′_k ν^{−2k/3}`,
`β′_k` at `α′ = −2^{−1/3}b′_m`. -/
theorem dlmf_10_21_39 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℝ, R ≤ ν →
      ‖besselY ν (besselYdZero ν m) -
          (((-1) ^ (m - 1) * (2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroBD m)) *
            ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroBD m / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ)‖ ≤
        C * ((2 / ν) ^ (1 / 3 : ℝ) / ν ^ (2 * n / 3 : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have ht : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 / 2 := by
    push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  obtain ⟨C, R, h⟩ := dlmf_10_21_28 ht n
  refine ⟨C, R, fun ν hν => ?_⟩
  have := h ν hν
  rw [besselZeroAlphaD_half,
    show -(cbrt2 * (-airyZeroBD (j + 1) / cbrt2)) = airyZeroBD (j + 1) by field_simp [cbrt2_pos.ne'],
    cylinderCt_half_nat] at this
  simp only [Nat.add_sub_cancel]
  rw [besselYdZero, show ((((-1) ^ j * (2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroBD (j + 1))) *
      ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroBD (j + 1) / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ)) : ℂ) =
      (-1 : ℂ) ^ j * (((2 / ν) ^ (1 / 3 : ℝ) / (π * airyN (airyZeroBD (j + 1))) *
      ∑ k ∈ Finset.range n, besselZeroBD (-airyZeroBD (j + 1) / cbrt2) k / ν ^ (2 * k / 3 : ℝ) : ℝ) : ℂ) by
        push_cast; ring, norm_sign_sub]
  exact this

end Azurite.DLMF
