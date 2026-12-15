/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Asymp

@[expose] public section

/-!
# DLMF §8.12: the uniform expansion for real `a` and `λ > 0`

* `stirlingCoeff_mul_alt`: `(∑ g_k x^k)(∑ (−1)^k g_k x^k) = 1` (Stirling's series 5.11.1 is odd,
  so `Γ*` has the formal reciprocal `∑ (−1)^k g_k x^k`); `invStirlingC_eq_alt`:
  `invStirlingC k = (−1)^k g_k`.
* `etaEps_eq`: `ε_k = (−1)^k g_k`, from `ρ_K = O(a^{−K−1/2})` (`etaRho_bound`) and the
  expansion of `1/Γ*` (5.11.3) by uniqueness of the coefficients.
* **8.12.9–8.12.10** (`dlmf_8_12_9`, `dlmf_8_12_10`): `c₀ = 1/μ − 1/η`,
  `c_k = η⁻¹ dc_{k−1}/dη + (−1)^k g_k/μ` off `λ = 1`, with `c_k` holomorphic on a neighbourhood
  of `(0, ∞)` (the singularities at `η = 0` are removable, `differentiableOn_etaC`).
* **8.12.7** for real `a → ∞`, uniformly in `λ > 0` (`dlmf_8_12_7`):
  `S(a, η) = e^{−aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) a^{−k} + O(a^{−K}))`.
* **8.12.15** for real `a` (`dlmf_8_12_15`): `Q(a, a) = ½ + (2πa)^{−1/2}(∑_{k<K} c_k(0) a^{−k} +
  O(a^{−K}))`.
-/

open Complex Filter Topology Set MeasureTheory PowerSeries
open scoped Real

namespace Azurite.DLMF

/-! ### The reciprocal of Stirling's series -/

theorem derivative_rescale {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    d⁄dX (rescale c f) = C c * rescale c (d⁄dX f) := by
  ext n
  rw [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_derivative, pow_succ]
  ring

theorem rescale_derivative_stirlingLog :
    rescale (-1 : ℚ) (d⁄dX (mk BZ.stirlingLogCoeff)) = d⁄dX (mk BZ.stirlingLogCoeff) := by
  ext n
  rw [coeff_rescale, coeff_derivative, coeff_mk]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_mul]
  · have : BZ.stirlingLogCoeff (n + 1) = 0 := by
      rw [BZ.stirlingLogCoeff, ite_eq_right]
      obtain ⟨m, rfl⟩ := hn
      omega
    rw [this]; ring

theorem stirlingCoeff_mul_alt_rat :
    mk BZ.stirlingCoeff * rescale (-1 : ℚ) (mk BZ.stirlingCoeff) = 1 := by
  set B : ℚ⟦X⟧ := mk BZ.stirlingCoeff with hB
  set A : ℚ⟦X⟧ := mk BZ.stirlingLogCoeff with hA
  have hdB : d⁄dX B = d⁄dX A * B := BZ.derivative_mk_seriesExp BZ.stirlingLogCoeff
  have hdF : d⁄dX (B * rescale (-1) B) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_rescale, hdB, map_mul,
      rescale_derivative_stirlingLog]
    simp only [map_neg, map_one]
    ring
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, hB, coeff_mk, BZ.stirlingCoeff_zero]
    simp
  · have h := congrArg (coeff n) hdF
    rw [coeff_derivative, map_zero] at h
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp h).resolve_right hn

/-- **`1/Γ*` has the coefficients `(−1)^k g_k`**: `invStirlingC k = (−1)^k g_k`. -/
theorem invStirlingC_eq_alt (k : ℕ) :
    invStirlingC k = (-1) ^ k * (BZ.stirlingCoeff k : ℂ) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) stirlingCoeff_mul_alt_rat
  rw [map_mul, map_one] at h
  have hB : PowerSeries.map (algebraMap ℚ ℂ) (mk BZ.stirlingCoeff) =
      mk fun k => (BZ.stirlingCoeff k : ℂ) := by
    ext n; simp [coeff_map]
  have hB' : PowerSeries.map (algebraMap ℚ ℂ) (rescale (-1 : ℚ) (mk BZ.stirlingCoeff)) =
      mk fun k => (-1) ^ k * (BZ.stirlingCoeff k : ℂ) := by
    ext n; simp [coeff_map, coeff_rescale]
  rw [hB, hB'] at h
  have hc : constantCoeff (mk fun k => (BZ.stirlingCoeff k : ℂ)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, BZ.stirlingCoeff_zero]; simp
  have hinv : (mk fun k => (BZ.stirlingCoeff k : ℂ))⁻¹ =
      mk fun k => (-1) ^ k * (BZ.stirlingCoeff k : ℂ) :=
    ((PowerSeries.eq_inv_iff_mul_eq_one hc).mpr (by rw [mul_comm]; exact h)).symm
  rw [invStirlingC, hinv, coeff_mk]

/-! ### `ε_k = (−1)^k g_k` -/

/-- Uniqueness of coefficients of an expansion in powers of `1/a`. -/
theorem coeff_zero_of_bound {δ : ℕ → ℂ}
    (h : ∀ K : ℕ, ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a →
      ‖∑ k ∈ Finset.range (K + 1), δ k * (a : ℂ)⁻¹ ^ k‖ ≤ C * a⁻¹ ^ K * (Real.sqrt a)⁻¹) :
    ∀ k, δ k = 0 := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    obtain ⟨C, A, hA, hC⟩ := h K
    have hsum : ∀ a : ℝ, ∑ k ∈ Finset.range (K + 1), δ k * (a : ℂ)⁻¹ ^ k = δ K * (a : ℂ)⁻¹ ^ K := by
      intro a
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
        rw [ih k (Finset.mem_range.mp hk), zero_mul], zero_add]
    have hle : ∀ᶠ a : ℝ in atTop, ‖δ K‖ ≤ C * (Real.sqrt a)⁻¹ := by
      filter_upwards [eventually_ge_atTop A] with a ha
      have ha0 : 0 < a := lt_of_lt_of_le hA ha
      have h1 := hC a ha
      rw [hsum, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha0] at h1
      have hp : 0 < a⁻¹ ^ K := by positivity
      exact le_of_mul_le_mul_right (by linarith [h1]) hp
    have hlim : Tendsto (fun a : ℝ => C * (Real.sqrt a)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hle) (norm_nonneg _))

/-- **`ε_k = (−1)^k g_k`**: the constants of the construction are the coefficients of `1/Γ*`. -/
theorem etaEps_eq (k : ℕ) : etaEps k = (-1) ^ k * (BZ.stirlingCoeff k : ℂ) := by
  rw [← invStirlingC_eq_alt]
  have h := coeff_zero_of_bound (δ := fun k => etaEps k - invStirlingC k) (fun K => ?_) k
  · exact sub_eq_zero.mp h
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  obtain ⟨A1, hA1, hgs⟩ := gammaStarR_ge_half
  obtain ⟨C, R, hR, hCR⟩ := inv_gammaStarR_expansion (K + 1)
  refine ⟨4 * M + |C|, max (max A1 R) 1, by positivity, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hgsa := hgs a (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha)
  have hρ := etaRho_bound ha0 K hM0 hM
  have hexp := hCR a (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsqa : Real.sqrt a ≤ Real.sqrt (2 * π * a) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hsa1 : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
  have hpow : 0 ≤ a⁻¹ ^ K := by positivity
  -- `‖ρ_K‖ ≤ 4M a^{−K}/√a`
  have hρ' : ‖etaRho a K‖ ≤ 4 * M * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := by
    have h1 : ‖etaRho a K‖ * (1 / 2) ≤ 2 * M * a⁻¹ ^ K / Real.sqrt (2 * π * a) :=
      le_trans (mul_le_mul_of_nonneg_left hgsa (norm_nonneg _)) hρ
    have h2 : 2 * M * a⁻¹ ^ K / Real.sqrt (2 * π * a) ≤ 2 * M * a⁻¹ ^ K / Real.sqrt a :=
      div_le_div_of_nonneg_left (by positivity) hsa hsqa
    have h3 : ‖etaRho a K‖ ≤ 2 * (2 * M * a⁻¹ ^ K / Real.sqrt a) := by linarith
    refine h3.trans (le_of_eq ?_)
    ring
  -- `C a^{−K−1} ≤ |C| a^{−K}/√a`
  have hC' : C * a⁻¹ ^ (K + 1) ≤ |C| * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := by
    have hi : a⁻¹ ≤ (Real.sqrt a)⁻¹ := by
      rw [inv_le_inv₀ ha0 hsa]
      calc Real.sqrt a ≤ Real.sqrt a * Real.sqrt a := le_mul_of_one_le_left hsa.le hsa1
        _ = a := Real.mul_self_sqrt ha0.le
    calc C * a⁻¹ ^ (K + 1) ≤ |C| * (a⁻¹ ^ K * a⁻¹) := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (a⁻¹ ^ K * (Real.sqrt a)⁻¹) := by gcongr
      _ = |C| * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := by ring
  have hdiff : ∑ k ∈ Finset.range (K + 1), (etaEps k - invStirlingC k) * (a : ℂ)⁻¹ ^ k =
      (((gammaStarR a)⁻¹ : ℝ) - ∑ j ∈ Finset.range (K + 1), invStirlingC j * (a : ℂ)⁻¹ ^ j) -
        etaRho a K := by
    rw [etaRho]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  push_cast at hexp ⊢
  refine (norm_sub_le _ _).trans ?_
  calc _ ≤ C * a⁻¹ ^ (K + 1) + 4 * M * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := add_le_add hexp hρ'
    _ ≤ |C| * a⁻¹ ^ K * (Real.sqrt a)⁻¹ + 4 * M * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := by linarith
    _ = (4 * M + |C|) * a⁻¹ ^ K * (Real.sqrt a)⁻¹ := by ring

/-! ### DLMF 8.12.9–8.12.10 -/

/-- **DLMF 8.12.9**: `c₀(η) = 1/μ − 1/η` (`μ = λ − 1`, `λ ≠ 1`); `c₀` is holomorphic on a
neighbourhood of `(0, ∞)` (the singularity at `η = 0` is removable). -/
theorem dlmf_8_12_9 {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaC 0 l = 1 / (l - 1) - 1 / etaFun l :=
  etaC_zero_eq hl h1

/-- **DLMF 8.12.10**: `c_k(η) = η⁻¹ dc_{k−1}/dη + (−1)^k g_k/μ` (`λ ≠ 1`; `g_k` the coefficients
of 5.11.3, `d/dη = (dη/dλ)⁻¹ d/dλ`). -/
theorem dlmf_8_12_10 (k : ℕ) {l : ℂ} (hl : l ∈ etaDom') (h1 : l ≠ 1) :
    etaC (k + 1) l = etaD (etaC k) l / etaFun l +
      (-1) ^ (k + 1) * (BZ.stirlingCoeff (k + 1) : ℂ) / (l - 1) := by
  rw [etaC_succ_eq k hl h1, etaEps_eq]

/-- The removable singularities: every `c_k` is holomorphic on `etaDom' ⊇ (0, ∞)`. -/
theorem dlmf_8_12_10_removable (k : ℕ) : DifferentiableOn ℂ (etaC k) etaDom' :=
  differentiableOn_etaC k

/-! ### DLMF 8.12.7 and 8.12.15 for real `a` -/

theorem etaS_ofReal {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : etaS a t = (etaSR a t : ℂ) := by
  have hat : (0 : ℝ) ≤ a * t := (mul_pos ha ht).le
  rw [etaS, etaSR, show (a : ℂ) * t = ((a * t : ℝ) : ℂ) by push_cast; ring,
    incGammaQ, incGammaUpper_ofReal a hat, Complex.Gamma_ofReal, etaFun_ofReal_eq ht,
    show (a : ℂ) / 2 = ((a / 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, ← ofReal_mul, erfc_ofReal]
  push_cast; ring

theorem cexp_eta_ofReal {a t : ℝ} (ht : 0 < t) :
    cexp (-(a : ℂ) * etaFun t ^ 2 / 2) = (gaussR a t : ℂ) := by
  rw [etaFun_ofReal_eq ht, gaussR_eq ht, ofReal_exp]; push_cast; ring_nf

theorem etaRem_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (K : ℕ) :
    etaRem a K t = etaS a t - cexp (-(a : ℂ) * etaFun t ^ 2 / 2) / (Real.sqrt (2 * π * a) : ℂ) *
      ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k := by
  rw [etaRem, etaS_ofReal ha ht, cexp_eta_ofReal ht]; push_cast; ring

/-- **DLMF 8.12.7** (real `a → ∞`, uniformly for `λ > 0`): with `μ = λ − 1` and `c_k` from
8.12.9–8.12.10,
`S(a, η) = e^{−aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) a^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_7 (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ t : ℝ, 0 < t →
      ‖etaS a t - cexp (-(a : ℂ) * etaFun t ^ 2 / 2) / (Real.sqrt (2 * π * a) : ℂ) *
          ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k‖ ≤
        C * ‖cexp (-(a : ℂ) * etaFun t ^ 2 / 2) / (Real.sqrt (2 * π * a) : ℂ)‖ * a⁻¹ ^ K := by
  obtain ⟨L, A, hA, hL⟩ := etaRem_bound (K + 1)
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  refine ⟨|L| * Real.sqrt (2 * π) + M, max A 1, by positivity, fun a ha t ht => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hs0 : 0 < Real.sqrt (2 * π * a) := by positivity
  have hG := gaussR_pos a t
  have hW : ‖cexp (-(a : ℂ) * etaFun t ^ 2 / 2) / (Real.sqrt (2 * π * a) : ℂ)‖ =
      gaussR a t / Real.sqrt (2 * π * a) := by
    rw [cexp_eta_ofReal ht, ← ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [← etaRem_eq ha0 ht, hW]
  -- `R_K = R_{K+1} + W c_K a^{−K}`
  have hsplit : etaRem a K t = etaRem a (K + 1) t +
      ((gaussR a t / Real.sqrt (2 * π * a) : ℝ) : ℂ) * (etaC K t * (a : ℂ)⁻¹ ^ K) := by
    rw [etaRem, etaRem, Finset.sum_range_succ]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := hL a (le_trans (le_max_left _ _) ha) t ht
  have h2 : ‖((gaussR a t / Real.sqrt (2 * π * a) : ℝ) : ℂ) * (etaC K t * (a : ℂ)⁻¹ ^ K)‖ ≤
      gaussR a t / Real.sqrt (2 * π * a) * (M * a⁻¹ ^ K) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    gcongr
    exact hM t ht
  -- `L a^{−K−1} G ≤ |L| √(2π) a^{−K} G/√(2πa)`
  have h3 : L * a⁻¹ ^ (K + 1) * gaussR a t ≤
      |L| * Real.sqrt (2 * π) * (gaussR a t / Real.sqrt (2 * π * a)) * a⁻¹ ^ K := by
    have hsa : Real.sqrt (2 * π * a) = Real.sqrt (2 * π) * Real.sqrt a := by
      rw [Real.sqrt_mul (by positivity)]
    have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hsa1 : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
    have hp0 : 0 < Real.sqrt (2 * π) := by positivity
    have key : a⁻¹ ≤ (Real.sqrt a)⁻¹ := by
      rw [inv_le_inv₀ ha0 hsa0]
      calc Real.sqrt a ≤ Real.sqrt a * Real.sqrt a := le_mul_of_one_le_left hsa0.le hsa1
        _ = a := Real.mul_self_sqrt ha0.le
    calc L * a⁻¹ ^ (K + 1) * gaussR a t ≤ |L| * a⁻¹ ^ (K + 1) * gaussR a t := by
          gcongr; exact le_abs_self L
      _ = |L| * a⁻¹ ^ K * a⁻¹ * gaussR a t := by ring
      _ ≤ |L| * a⁻¹ ^ K * (Real.sqrt a)⁻¹ * gaussR a t := by gcongr
      _ = |L| * Real.sqrt (2 * π) * (gaussR a t / Real.sqrt (2 * π * a)) * a⁻¹ ^ K := by
          rw [hsa]; field_simp
  calc ‖etaRem a (K + 1) t‖ + ‖((gaussR a t / Real.sqrt (2 * π * a) : ℝ) : ℂ) *
        (etaC K t * (a : ℂ)⁻¹ ^ K)‖
      ≤ L * a⁻¹ ^ (K + 1) * gaussR a t + gaussR a t / Real.sqrt (2 * π * a) * (M * a⁻¹ ^ K) :=
        add_le_add h1 h2
    _ ≤ |L| * Real.sqrt (2 * π) * (gaussR a t / Real.sqrt (2 * π * a)) * a⁻¹ ^ K +
        gaussR a t / Real.sqrt (2 * π * a) * (M * a⁻¹ ^ K) := by linarith
    _ = (|L| * Real.sqrt (2 * π) + M) * (gaussR a t / Real.sqrt (2 * π * a)) * a⁻¹ ^ K := by ring

/-- **DLMF 8.12.15** (real `a → ∞`): `Q(a, a) = ½ + (2πa)^{−1/2} (∑_{k<K} c_k(0) a^{−k} +
O(a^{−K}))`, `c_k(0)` the value of `c_k` at `η = 0` (`λ = 1`). -/
theorem dlmf_8_12_15 (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a →
      ‖incGammaQ a a - 1 / 2 - 1 / (Real.sqrt (2 * π * a) : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * (a : ℂ)⁻¹ ^ k‖ ≤
        C / Real.sqrt (2 * π * a) * a⁻¹ ^ K := by
  obtain ⟨C, A, hA, h⟩ := dlmf_8_12_7 K
  refine ⟨C, A, hA, fun a ha => ?_⟩
  have h1 := h a ha 1 one_pos
  have ha0 : 0 < a := lt_of_lt_of_le hA ha
  have hη : etaFun ((1 : ℝ) : ℂ) = 0 := by rw [ofReal_one, etaFun_one]
  have hS : etaS a ((1 : ℝ) : ℂ) = incGammaQ a a - 1 / 2 := by
    rw [etaS, ofReal_one, mul_one, etaFun_one, zero_mul]
    rw [show erfc 0 = 1 by rw [dlmf_7_2_2, show erf 0 = 0 by simp [erf]]; ring]
  rw [hS, hη] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Complex.exp_zero, ofReal_one] at h1
  have hs0 : 0 < Real.sqrt (2 * π * a) := by positivity
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end Azurite.DLMF
