/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Elem

@[expose] public section

/-!
# DLMF §12.10(vi): Temme's modified expansion

`𝖠ₛ(τ) = Tₛ(2τ + 1)` (`pcfTA`), `τ = ½(t/√(t² − 1) − 1)`: the coefficients normalized at `t = ∞`, for which the comparison lemma works directly, with `h(μ)` in place of `g(μ)`.

* 12.10.33 (`dlmf_12_10_33`), 12.10.34 (`dlmf_12_10_34`); `𝖠ₛ(τ) = τˢ·(polynomial of degree 2s)` (`pcfTA_structure`); `𝖠ₛ(τ) = O(t^{−2s})` (`exists_pcfTA_le`).
* 12.10.31 with the double asymptotic property (`dlmf_12_10_31`): the error of the sum with `n` terms is `O((μt)^{−2n})`, uniformly for all `μ > 0`, `t ≥ 1 + δ` with
  `μt ≥ M`; so `μ`, or `t`, or both may tend to infinity.
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-- **`𝖠ₛ(τ)`** of DLMF 12.10.31–12.10.33. -/
noncomputable def pcfTA (s : ℕ) : ℚ[X] := (lgT s).comp (2 * X + 1)

theorem derivative_pcfTA (s : ℕ) : derivative (pcfTA s) = 2 * (derivative (lgT s)).comp (2 * X + 1) := by
  rw [pcfTA, derivative_comp]; simp

theorem pcfTA_zero : pcfTA 0 = 1 := by simp [pcfTA, lgT_zero]

theorem pcfTA_succ_eval_zero (s : ℕ) : (pcfTA (s + 1)).eval 0 = 0 := by
  rw [pcfTA, eval_comp]; simpa using lgT_eval_one s

/-- 12.10.33 as an identity of polynomials. -/
theorem pcfTA_succ (s : ℕ) : pcfTA (s + 1) = -4 * X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s) - C (1 / 4) * polyInt ((20 * X ^ 2 + 20 * X + 3) * pcfTA s) := by
  refine poly_eq_of_derivative ?_ 0 ?_
  · have h := congrArg (fun P : ℚ[X] => 2 * P.comp (2 * X + 1)) (isLGFamily_lgT s)
    rw [← derivative_pcfTA] at h
    rw [h, derivative_sub, derivative_C_mul, derivative_polyInt]
    have e1 : derivative (((X ^ 2 - 1) ^ 2 * derivative (lgT s)).comp (2 * X + 1)) = 2 * (derivative ((X ^ 2 - 1) ^ 2 * derivative (lgT s))).comp (2 * X + 1) := by rw [derivative_comp]; simp
    have e2 : ((X ^ 2 - 1) ^ 2 * derivative (lgT s)).comp (2 * X + 1) = 8 * (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) := by
      rw [derivative_pcfTA]; simp only [mul_comp, pow_comp, sub_comp, X_comp, one_comp]; ring
    rw [e2] at e1
    have e3 : derivative (8 * (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s))) = 8 * derivative (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) := by
      rw [show (8 : ℚ[X]) = C 8 from (map_ofNat C 8).symm, derivative_C_mul]
    have e4 : derivative (-4 * X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) = -4 * derivative (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) := by
      rw [show (-4 : ℚ[X]) * X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s) = C (-4) * (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) by rw [C_neg, map_ofNat C 4]; ring, derivative_C_mul, C_neg, map_ofNat C 4]
    rw [e3] at e1
    rw [e4]
    simp only [sub_comp, mul_comp, C_comp, pow_comp, X_comp, ofNat_comp]
    have h2 : (derivative ((X ^ 2 - 1) ^ 2 * derivative (lgT s))).comp (2 * X + 1) = 4 * derivative (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)) := by
      have h3 : (2 : ℚ[X]) * ((derivative ((X ^ 2 - 1) ^ 2 * derivative (lgT s))).comp (2 * X + 1)) = 2 * (4 * derivative (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s))) := by linear_combination -e1
      exact mul_left_cancel₀ (by norm_num) h3
    rw [h2, show (lgT s).comp (2 * X + 1) = pcfTA s from rfl]
    have c1 : (C (-1 / 2) : ℚ[X]) * 2 = -1 := by rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    have c2 : (C (1 / 8) : ℚ[X]) * 2 = C (1 / 4) := by rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (4 * derivative (X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s))) * c1 - ((5 * (2 * X + 1) ^ 2 - 2) * pcfTA s) * c2
  · rw [pcfTA_succ_eval_zero, eval_sub, eval_mul (p := C _), polyInt_eval_zero]; simp

theorem integral_poly (P : ℚ[X]) (x : ℝ) : ∫ v in (0 : ℝ)..x, aeval v P = aeval x (polyInt P) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => aeval v (polyInt P)) (f' := fun v => aeval v P) (a := 0) (b := x)
    (fun v _ => by have := Polynomial.hasDerivAt_aeval (polyInt P) v; rwa [derivative_polyInt] at this) ((Polynomial.continuous_aeval P).intervalIntegrable _ _)
  rw [h]
  have h0 : aeval (0 : ℝ) (polyInt P) = 0 := by
    rw [show (0 : ℝ) = algebraMap ℚ ℝ 0 by simp, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, polyInt_eval_zero, map_zero]
  rw [h0, sub_zero]

/-- **DLMF 12.10.33**: `𝖠ₛ₊₁(τ) = −4τ²(τ + 1)²𝖠ₛ′(τ) − ¼∫₀^τ(20v² + 20v + 3)𝖠ₛ(v)dv`, `𝖠₀ = 1`. -/
theorem dlmf_12_10_33 : pcfTA 0 = 1 ∧ ∀ (s : ℕ) (τ : ℝ), aeval τ (pcfTA (s + 1)) =
    -4 * τ ^ 2 * (τ + 1) ^ 2 * deriv (fun v : ℝ => aeval v (pcfTA s)) τ - 1 / 4 * ∫ v in (0 : ℝ)..τ, (20 * v ^ 2 + 20 * v + 3) * aeval v (pcfTA s) := by
  refine ⟨pcfTA_zero, fun s τ => ?_⟩
  have h : ∫ v in (0 : ℝ)..τ, (20 * v ^ 2 + 20 * v + 3) * aeval v (pcfTA s) = aeval τ (polyInt ((20 * X ^ 2 + 20 * X + 3) * pcfTA s)) := by
    rw [← integral_poly]; congr 1; funext v; simp only [map_mul, map_add, map_pow, aeval_X, map_ofNat]
  rw [h, (Polynomial.hasDerivAt_aeval (pcfTA s) τ).deriv, pcfTA_succ s]
  simp only [map_mul, map_sub, map_neg, map_add, map_pow, aeval_X, map_ofNat, map_one, aeval_C, eq_ratCast]; push_cast; ring

/-- **DLMF 12.10.34**: `𝖠₁(τ) = −(1/12)τ(20τ² + 30τ + 9)`, `𝖠₂(τ) = (1/288)τ²(6160τ⁴ + 18480τ³ + 19404τ² + 8028τ + 945)`. -/
theorem dlmf_12_10_34 : pcfTA 1 = C (-1 / 12) * X * (20 * X ^ 2 + 30 * X + 9) ∧
    pcfTA 2 = C (1 / 288) * X ^ 2 * (6160 * X ^ 4 + 18480 * X ^ 3 + 19404 * X ^ 2 + 8028 * X + 945) := by
  have h1 : pcfTA 1 = C (-1 / 12) * X * (20 * X ^ 2 + 30 * X + 9) := by
    refine poly_eq_of_derivative ?_ 0 (by rw [pcfTA_succ_eval_zero]; simp)
    rw [pcfTA_succ 0, pcfTA_zero, derivative_one, mul_zero, zero_sub, derivative_neg, derivative_C_mul, derivative_polyInt]
    refine Polynomial.funext fun x => ?_
    simp; ring
  refine ⟨h1, poly_eq_of_derivative ?_ 0 (by rw [pcfTA_succ_eval_zero]; simp)⟩
  rw [pcfTA_succ 1, h1, derivative_sub, derivative_C_mul, derivative_polyInt, show ((X : ℚ[X]) + 1) ^ 2 = X ^ 2 + 2 * X + 1 by ring,
    show (C (-1 / 12) * X * (20 * X ^ 2 + 30 * X + 9) : ℚ[X]) = C (-5 / 3) * X ^ 3 + C (-5 / 2) * X ^ 2 + C (-3 / 4) * X by
      refine Polynomial.funext fun x => ?_
      simp; ring]
  refine Polynomial.funext fun x => ?_
  simp; ring

theorem X_pow_dvd_polyInt {P : ℚ[X]} {s : ℕ} (h : X ^ s ∣ P) : X ^ (s + 1) ∣ polyInt P := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  rcases d with _ | d
  · rw [coeff_zero_eq_eval_zero, polyInt_eval_zero]
  · have h1 := congrArg (fun Q : ℚ[X] => Q.coeff d) (derivative_polyInt P)
    simp only [coeff_derivative] at h1
    rw [h d (by omega)] at h1
    exact (mul_eq_zero.1 h1).resolve_right (by positivity)

/-- "`𝖠ₛ(τ)` is the product of `τˢ` and a polynomial in `τ` of degree `2s`." -/
theorem pcfTA_structure (s : ℕ) : ∃ P : ℚ[X], pcfTA s = X ^ s * P ∧ P.natDegree = 2 * s := by
  have hdvd : X ^ s ∣ pcfTA s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pcfTA_succ]
      refine dvd_sub ?_ ((X_pow_dvd_polyInt (ih.mul_left _)).mul_left _)
      obtain ⟨Q, hQ⟩ := ih
      rw [hQ, derivative_mul, derivative_X_pow]
      rcases s with _ | s
      · exact ⟨-4 * X * (X + 1) ^ 2 * derivative Q, by simp; ring⟩
      · refine ⟨-4 * (X + 1) ^ 2 * (C ((s + 1 : ℕ) : ℚ) * Q + X * derivative Q), ?_⟩
        rw [Nat.add_sub_cancel]; ring
  have hdeg : (pcfTA s).natDegree ≤ 3 * s := by
    rw [pcfTA, natDegree_comp]
    have : (2 * X + 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree
    exact (Nat.mul_le_mul (natDegree_lgT_le s) this).trans (by omega)
  have hco : (pcfTA s).coeff (3 * s) ≠ 0 := by
    have key : ∀ s, 0 < (-1) ^ s * (pcfTA s).coeff (3 * s) := fun s => by
      induction s with
      | zero => simp [pcfTA_zero]
      | succ s ih =>
        have hds : (pcfTA s).natDegree ≤ 3 * s := by
          rw [pcfTA, natDegree_comp]
          have : (2 * X + 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree
          exact (Nat.mul_le_mul (natDegree_lgT_le s) this).trans (by omega)
        have h1 := congrArg (fun Q : ℚ[X] => Q.coeff (3 * s + 2)) (derivative_polyInt ((20 * X ^ 2 + 20 * X + 3) * pcfTA s))
        simp only [coeff_derivative] at h1
        have h2 : ((20 * X ^ 2 + 20 * X + 3) * pcfTA s).coeff (3 * s + 2) = 20 * (pcfTA s).coeff (3 * s) := by
          rw [add_comm (3 * s) 2, Polynomial.coeff_mul_add_eq_of_natDegree_le (by compute_degree) hds]
          congr 1; simp [coeff_X, coeff_ofNat_mul]
        rw [h2] at h1
        have h3 : (-4 * X ^ 2 * (X + 1) ^ 2 * derivative (pcfTA s)).coeff (3 * s + 3) = -4 * ((3 * s) * (pcfTA s).coeff (3 * s)) := by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · simp [pcfTA_zero]
          · obtain ⟨j, hj⟩ : ∃ j, 3 * s = j + 1 := ⟨3 * s - 1, by omega⟩
            have hd' : (derivative (pcfTA s)).natDegree ≤ j := (natDegree_derivative_le _).trans (by omega)
            have hq : (-4 * X ^ 2 * (X + 1) ^ 2 : ℚ[X]).natDegree ≤ 4 := by compute_degree
            rw [show 3 * s + 3 = 4 + j by omega, Polynomial.coeff_mul_add_eq_of_natDegree_le hq hd', coeff_derivative, hj]
            have : (-4 * X ^ 2 * (X + 1) ^ 2 : ℚ[X]).coeff 4 = -4 := by
              rw [show (-4 * X ^ 2 * (X + 1) ^ 2 : ℚ[X]) = C (-4) * X ^ 4 + C (-8) * X ^ 3 + C (-4) * X ^ 2 by rw [C_neg, C_neg, map_ofNat C 4, map_ofNat C 8]; ring]
              simp [coeff_X_pow]
            rw [this, show ((3 : ℚ) * s) = j + 1 by exact_mod_cast hj]; ring
        have h4 : (pcfTA (s + 1)).coeff (3 * (s + 1)) = -(12 * s + 5 / (3 * s + 3)) * (pcfTA s).coeff (3 * s) := by
          rw [pcfTA_succ, show 3 * (s + 1) = 3 * s + 3 by ring, coeff_sub, h3, coeff_C_mul]
          have hs3 : (3 * (s : ℚ) + 3) ≠ 0 := by positivity
          have h5 : (polyInt ((20 * X ^ 2 + 20 * X + 3) * pcfTA s)).coeff (3 * s + 3) = 20 * (pcfTA s).coeff (3 * s) / (3 * s + 3) := by
            rw [eq_div_iff hs3, ← h1]; push_cast; ring
          rw [h5]; field_simp; ring
        rw [h4, pow_succ]
        have h6 : 0 < 12 * (s : ℚ) + 5 / (3 * s + 3) := by positivity
        have := mul_pos h6 ih
        linarith
    intro h0
    have := key s; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨P, hP⟩ := hdvd
  refine ⟨P, hP, ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; rw [hP, mul_zero, coeff_zero] at hco; exact hco rfl
  have h1 : (pcfTA s).natDegree = 3 * s := le_antisymm hdeg (le_natDegree_of_ne_zero hco)
  rw [hP, natDegree_mul (pow_ne_zero _ X_ne_zero) hP0, natDegree_X_pow] at h1
  omega

/-! ### The expansion -/

/-- **DLMF 12.10.32**: `τ = ½(t/√(t² − 1) − 1)`. -/
noncomputable def pcfτ (t : ℝ) : ℝ := 1 / 2 * (t / √(t ^ 2 - 1) - 1)

/-- `t² − 1 ≥ ct²` and `0 ≤ τ ≤ C/t²` for `t ≥ 1 + δ`. -/
theorem pcfτ_bounds {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t : ℝ, 1 + δ ≤ t → c * t ^ 2 ≤ t ^ 2 - 1 ∧ c * t ≤ √(t ^ 2 - 1) ∧ 0 ≤ pcfτ t ∧ pcfτ t ≤ (1 / c) / t ^ 2 := by
  set c := 1 - 1 / (1 + δ) ^ 2 with hc
  have h1 : 1 < (1 + δ) ^ 2 := by nlinarith
  have hc0 : 0 < c := by rw [hc, sub_pos, div_lt_one (by positivity)]; exact h1
  have hc1 : c ≤ 1 := by rw [hc]; have : 0 ≤ 1 / (1 + δ) ^ 2 := by positivity
                         linarith
  refine ⟨c, hc0, hc1, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have ht1 : 1 < t := by linarith
  have h2 : c * t ^ 2 ≤ t ^ 2 - 1 := by
    have h3 : (1 + δ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
    have h4 : 1 ≤ 1 / (1 + δ) ^ 2 * t ^ 2 := by rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    rw [hc]; linarith
  obtain ⟨s1, s2⟩ := lg_sqrt ht1
  have h3 : c * t ≤ √(t ^ 2 - 1) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)
  have h5 : pcfτ t = 1 / (2 * √(t ^ 2 - 1) * (t + √(t ^ 2 - 1))) := by
    have : t + √(t ^ 2 - 1) ≠ 0 := by positivity
    rw [pcfτ]; field_simp; linear_combination -s1
  refine ⟨h2, h3, by rw [h5]; positivity, ?_⟩
  rw [h5, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_right h3 ht0.le, mul_pos s2 s2, mul_pos s2 ht0]

/-- `|P(τ)| ≤ Ct^{−2k}` if `τᵏ` divides `P`. -/
theorem exists_dvd_bound {P : ℚ[X]} {k : ℕ} (h : X ^ k ∣ P) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 + δ ≤ t → |aeval (pcfτ t) P| ≤ C / t ^ (2 * k) := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨c, hc0, hc1, hc⟩ := pcfτ_bounds hδ
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / c)).exists_bound_of_continuousOn (Polynomial.continuous_aeval Q).continuousOn
  refine ⟨(1 / c) ^ k * max B 0, by positivity, fun t ht => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := hc t ht
  have ht1 : 1 ≤ t := by linarith
  have h3 : pcfτ t ≤ 1 / c := h2.trans (div_le_self (by positivity) (one_le_pow₀ ht1))
  have h4 := (hB _ ⟨h1, h3⟩).trans (le_max_left B 0)
  rw [map_mul, map_pow, aeval_X, abs_mul, abs_pow, abs_of_nonneg h1]
  calc _ ≤ ((1 / c) / t ^ 2) ^ k * max B 0 := mul_le_mul (pow_le_pow_left₀ h1 h2 k) h4 (abs_nonneg _) (by positivity)
    _ = _ := by rw [div_pow, ← pow_mul]; ring

/-- "`𝖠ₛ(τ) = O(t^{−2s})`" as `t → ∞`, `t ≥ 1 + δ`. -/
theorem exists_pcfTA_le (s : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 + δ ≤ t → |aeval (pcfτ t) (pcfTA s)| ≤ C / t ^ (2 * s) := by
  obtain ⟨P, hP, -⟩ := pcfTA_structure s
  exact exists_dvd_bound ⟨P, hP⟩ hδ

/-- **DLMF 12.10.31** with the double asymptotic property: for `t ≥ 1 + δ`, `μ > 0`, `μt ≥ M`,
`U(−½μ², μt√2) = (h(μ)e^{−μ²ξ}/(t² − 1)^{¼})(∑_{s<n}𝖠ₛ(τ)/μ^{2s} + ρ)`, `|ρ| ≤ C(μt)^{−2n}`. -/
theorem dlmf_12_10_31 {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) : ∃ C M : ℝ, ∀ μ t : ℝ, 0 < μ → 1 + δ ≤ t → M ≤ μ * t → ∃ ρ : ℝ, |ρ| ≤ C / (μ * t) ^ (2 * n) ∧
    pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = pcfh μ * Real.exp (-(μ ^ 2 * pcfξ t)) / (t ^ 2 - 1) ^ (1 / 4 : ℝ) * (∑ s ∈ Finset.range n, aeval (pcfτ t) (pcfTA s) / μ ^ (2 * s) + ρ) := by
  obtain ⟨c, hc0, hc1, hc⟩ := pcfτ_bounds hδ
  -- `|Tₙ′(p)| ≤ Bt^{2−2n}`
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 + δ ≤ t → |aeval (t / √(t ^ 2 - 1)) (derivative (lgT n))| ≤ B / t ^ (2 * (n - 1)) := by
    obtain ⟨P, hP, -⟩ := pcfTA_structure n
    have hd : X ^ (n - 1) ∣ derivative (pcfTA n) := by
      rw [hP, derivative_mul, derivative_X_pow]
      refine dvd_add (Dvd.intro_left _ rfl |>.mul_right _) ?_
      exact ⟨X * derivative P, by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]⟩
    obtain ⟨B, hB0, hB⟩ := exists_dvd_bound hd hδ
    refine ⟨B, hB0, fun t ht => ?_⟩
    have h1 := hB t ht
    rw [derivative_pcfTA, map_mul, Polynomial.aeval_comp] at h1
    simp only [map_add, map_mul, map_ofNat, aeval_X, map_one] at h1
    rw [show 2 * pcfτ t + 1 = t / √(t ^ 2 - 1) by rw [pcfτ]; ring, abs_mul, abs_two] at h1
    linarith [abs_nonneg (aeval (t / √(t ^ 2 - 1)) (derivative (lgT n)))]
  set P₀ := 1 / c with hP₀
  have hP0 : 0 < P₀ := by positivity
  set K₀ := (5 * P₀ ^ 2 + 2) / 4 / c ^ 3 with hK₀
  have hK0 : 0 < K₀ := by positivity
  refine ⟨2 * B / c ^ 3, max 1 (√(K₀) + 1), fun μ t hμ ht hM => ?_⟩
  have hu0 : 0 < μ ^ 2 := by positivity
  have ht1 : 1 < t := by linarith
  have ht0 : 0 < t := by linarith
  have hL : LGLine 1 (min δ 1 / 3) 0 t := lgLine_pos (lt_min hδ one_pos) (min_le_right _ _) (Or.inl (by linarith [min_le_left δ 1]))
  -- the functions on the real line
  have hreal (x : ℝ) (hx : 1 < x) : lgr 1 ((x : ℂ) + (0 : ℝ) * I) = (√(x ^ 2 - 1) : ℝ) ∧ lgp 1 ((x : ℂ) + (0 : ℝ) * I) = ((x / √(x ^ 2 - 1) : ℝ) : ℂ) := by
    rw [ofReal_zero, zero_mul, add_zero]; exact ⟨(lg_real_gt hx).1, (lg_real_gt hx).2.2.2⟩
  have hpq (x : ℝ) (hx : 1 < x) : (x / √(x ^ 2 - 1)) ^ 2 - 1 = 1 / √(x ^ 2 - 1) ^ 2 := by
    obtain ⟨s1, s2⟩ := lg_sqrt hx
    rw [div_pow]; field_simp; linear_combination -s1
  have hweight (x : ℝ) (hx : 1 + δ ≤ x) : √(x ^ 2 - 1) * ((x / √(x ^ 2 - 1)) ^ 2 - 1) ^ 2 ≤ 1 / c ^ 3 / x ^ 3 := by
    have hx1 : 1 < x := by linarith
    obtain ⟨s1, s2⟩ := lg_sqrt hx1
    rw [hpq x hx1, div_div, ← mul_pow]
    have h2 := pow_le_pow_left₀ (by positivity) (hc x hx).2.1 3
    calc √(x ^ 2 - 1) * (1 / √(x ^ 2 - 1) ^ 2) ^ 2 = 1 / √(x ^ 2 - 1) ^ 3 := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) h2
  have hp1 (x : ℝ) (hx : 1 + δ ≤ x) : 0 ≤ x / √(x ^ 2 - 1) ∧ x / √(x ^ 2 - 1) ≤ P₀ := by
    have hx1 : 1 < x := by linarith
    obtain ⟨s1, s2⟩ := lg_sqrt hx1
    refine ⟨by positivity, ?_⟩
    rw [hP₀, div_le_div_iff₀ s2 hc0]; linarith [(hc x hx).2.1]
  have hdpow (A : ℝ) (k : ℕ) (hk : k ≠ 0) (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x : ℝ => A / k / x ^ k) (-(A / x ^ (k + 1))) x := by
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ((hasDerivAt_const x (A / (j.succ : ℝ))).div (hasDerivAt_pow j.succ x) (by positivity)).congr_deriv ?_
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
    field_simp; ring
  set M₀ := 2 * B / c ^ 3 * (μ ^ 2 / (μ ^ 2) ^ n) with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  have h2n : 2 * n ≠ 0 := by omega
  have h := lg_bound_core (b := 1) (c := 1) (one_mul 1) hμ hL.slit (by omega : n ≠ 0) (K := fun x => K₀ / (2 : ℕ) / x ^ 2) (k := fun x => K₀ / x ^ (2 + 1)) (M := fun x => M₀ / (2 * n : ℕ) / x ^ (2 * n))
    (mm := fun x => M₀ / x ^ (2 * n + 1)) (fun x hx => hdpow K₀ 2 two_ne_zero x (by linarith)) (fun x hx => hdpow M₀ (2 * n) h2n x (by linarith))
    (fun x hx => by have : 0 < x := by linarith
                    positivity) (fun x hx => by have : 0 < x := by linarith
                                                positivity) (fun x hx => ?_) (fun x hx => ?_) ?_ le_rfl
  · -- conclusion
    rw [(lgH_one hμ)] at h
    have h1 := h.1
    rw [ofReal_zero, zero_mul, add_zero] at h1
    obtain ⟨-, e1, e2, e3⟩ := lg_real_gt ht1
    have h0 : 0 < t ^ 2 - 1 := by nlinarith
    set r := (t ^ 2 - 1) ^ (1 / 4 : ℝ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
    have hh := pcfh_pos hμ
    have hE : Real.exp (-(μ ^ 2 * pcfξ t)) * Real.exp (μ ^ 2 * pcfξ t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ⟨r * Real.exp (μ ^ 2 * pcfξ t) * pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) / pcfh μ - ∑ s ∈ Finset.range n, aeval (pcfτ t) (pcfTA s) / μ ^ (2 * s), ?_, ?_⟩
    · have hS : lgS lgT 1 n (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, aeval (pcfτ t) (pcfTA s) / μ ^ (2 * s) : ℝ) : ℂ) := by
        rw [lgS, e3]; push_cast
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← ofReal_div, aeval_ofReal', pcfTA, Polynomial.aeval_comp, one_pow, one_mul, pow_mul]
        simp only [map_add, map_mul, map_ofNat, aeval_X, map_one]
        rw [show 2 * pcfτ t + 1 = t / √(t ^ 2 - 1) by rw [pcfτ]; ring]
      rw [hS, lgY, e1, e2, (pcfLG_one μ t).1, (pcfμ_real μ t).1, ← ofReal_mul (μ ^ 2), ← ofReal_exp, ← ofReal_mul, ← ofReal_mul, ← ofReal_div, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      refine h1.trans ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have e : 2 / μ ^ 2 * (M₀ / (2 * n : ℕ) / t ^ (2 * n)) = 2 * B / c ^ 3 / (μ * t) ^ (2 * n) * (1 / n) := by
        rw [hM₀, mul_pow, pow_mul μ]; push_cast; field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; exact hn1)
    · rw [add_sub_cancel]
      generalize pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = W
      field_simp; linear_combination (-W) * hE
  · have hx' : 1 + δ ≤ x := ht.trans hx
    obtain ⟨a1, a2⟩ := hreal x (by linarith)
    rw [one_pow, one_mul]
    obtain ⟨b1, b2⟩ := hp1 x hx'
    rw [a1, a2, lgκ, show ((√(x ^ 2 - 1) : ℝ) : ℂ) * (1 / 4 * (5 * ((x / √(x ^ 2 - 1) : ℝ) : ℂ) ^ 2 - 2) * (((x / √(x ^ 2 - 1) : ℝ) : ℂ) ^ 2 - 1) ^ 2) =
      ((1 / 4 * (5 * (x / √(x ^ 2 - 1)) ^ 2 - 2) * (√(x ^ 2 - 1) * ((x / √(x ^ 2 - 1)) ^ 2 - 1) ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hx0 : 0 < x := by linarith
    have h3 : |1 / 4 * (5 * (x / √(x ^ 2 - 1)) ^ 2 - 2)| ≤ (5 * P₀ ^ 2 + 2) / 4 := by
      have := pow_le_pow_left₀ b1 b2 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x / √(x ^ 2 - 1)), sq_nonneg P₀]
    rw [abs_of_nonneg (show 0 ≤ √(x ^ 2 - 1) * ((x / √(x ^ 2 - 1)) ^ 2 - 1) ^ 2 by positivity)]
    calc _ ≤ (5 * P₀ ^ 2 + 2) / 4 * (1 / c ^ 3 / x ^ 3) := mul_le_mul h3 (hweight x hx') (by positivity) (by positivity)
      _ = _ := by rw [hK₀]; ring
  · have hx' : 1 + δ ≤ x := ht.trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨a1, a2⟩ := hreal x (by linarith)
    rw [a1, a2, aeval_ofReal', show ((√(x ^ 2 - 1) : ℝ) : ℂ) * (2 * (1 ^ n * (-1 * (((x / √(x ^ 2 - 1) : ℝ) : ℂ) ^ 2 - 1) ^ 2 * ((aeval (x / √(x ^ 2 - 1)) (derivative (lgT n)) : ℝ) : ℂ))) * ((μ ^ 2 : ℝ) : ℂ) / ((μ ^ 2 : ℝ) : ℂ) ^ n) =
      ((-(2 * aeval (x / √(x ^ 2 - 1)) (derivative (lgT n)) * (√(x ^ 2 - 1) * ((x / √(x ^ 2 - 1)) ^ 2 - 1) ^ 2) * (μ ^ 2 / (μ ^ 2) ^ n)) : ℝ) : ℂ) by push_cast; rw [one_pow]; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (show 0 ≤ √(x ^ 2 - 1) * ((x / √(x ^ 2 - 1)) ^ 2 - 1) ^ 2 by positivity),
      abs_of_pos (show 0 < μ ^ 2 / (μ ^ 2) ^ n by positivity)]
    calc _ ≤ 2 * (B / x ^ (2 * (n - 1))) * (1 / c ^ 3 / x ^ 3) * (μ ^ 2 / (μ ^ 2) ^ n) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hB x hx']) (hweight x hx') (by positivity) (by positivity)) (by positivity)
      _ = _ := by
          have e : x ^ (2 * n + 1) = x ^ (2 * (n - 1)) * x ^ 3 := by rw [← pow_add]; congr 1; omega
          rw [hM₀, e]; field_simp
  · have h1 := (le_max_right 1 (√K₀ + 1)).trans hM
    have h2 : √K₀ ≤ μ * t := by linarith
    have h3 : K₀ ≤ (μ * t) ^ 2 := by rw [← Real.sq_sqrt hK0.le]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [div_div, div_le_div_iff₀ (by positivity) two_pos]; push_cast
    nlinarith

end Azurite.DLMF
