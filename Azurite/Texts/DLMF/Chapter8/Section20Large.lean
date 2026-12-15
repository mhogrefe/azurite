/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19Real
public import Azurite.Texts.DLMF.Chapter8.Section11Saddle

@[expose] public section

/-!
# DLMF §8.20(ii): `E_p(λp)` for large `p`

* **8.20.4** (`gauA`, `dlmf_8_20_4`), **8.20.5** (`dlmf_8_20_5`); `A_{k+1}` has degree `k`
  (`natDegree_gauA_succ`, leading coefficient `(−1)ᵏ(k + 1)!`: `coeff_gauA_succ`).
* **8.20.6** (`dlmf_8_20_6`): for `p ≥ 2` and all `λ ≥ 0`,
  `|E_p(λp) − (e^{−λp}/((λ + 1)p)) ∑_{k<n} A_k(λ)/((λ + 1)^{2k} pᵏ)| ≤
    C (e^{−λp}/((λ + 1)p)) /((λ + 1)ⁿ pⁿ)`.

With `φ(s) = λs + ln(1 + s)`: `e^{λp} E_p(λp) = ∫_0^∞ e^{−pφ(s)} ds`. Put `μ = λ(1 + s)`,
`G_k = (1 + s)A_k(μ)/(μ + 1)^{2k+1}`, `H_k = G_k φ′ = A_k(μ)/(μ + 1)^{2k}`. The recurrence 8.20.4 is
`G_k′ = H_{k+1}` (`hasDerivAt_gauG`), so integration by parts gives
`∫ e^{−pφ}H_k = G_k(0)/p + (1/p)∫ e^{−pφ}H_{k+1}` (`gau_step`), with
`G_k(0) = A_k(λ)/(λ + 1)^{2k+1}`. The case `k = 0` also gives `∫ e^{−pφ} ≤ 2/((λ + 1)p)`.
-/

open Filter Topology Set MeasureTheory Polynomial
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The polynomials `A_k` -/

/-- **DLMF 8.20.4**: `A₀ = 1`, `A_{k+1} = (1 − 2kλ)A_k + λ(λ + 1) dA_k/dλ`. -/
noncomputable def gauA : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => (1 - C (2 * (k : ℝ)) * X) * gauA k + X * (X + 1) * derivative (gauA k)

/-- **DLMF 8.20.4**. -/
theorem dlmf_8_20_4 (k : ℕ) (l : ℝ) :
    (gauA (k + 1)).eval l = (1 - 2 * k * l) * (gauA k).eval l +
      l * (l + 1) * (derivative (gauA k)).eval l := by
  simp [gauA]

theorem gauA_one : gauA 1 = 1 := by simp [gauA]

/-- **DLMF 8.20.5**: `A₁ = 1`, `A₂ = 1 − 2λ`, `A₃ = 1 − 8λ + 6λ²`. -/
theorem dlmf_8_20_5 (l : ℝ) :
    (gauA 1).eval l = 1 ∧ (gauA 2).eval l = 1 - 2 * l ∧
      (gauA 3).eval l = 1 - 8 * l + 6 * l ^ 2 := by
  refine ⟨by simp [gauA], by simp [gauA], ?_⟩
  simp [gauA]
  ring

theorem natDegree_gau_step (P : ℝ[X]) :
    (X * (X + 1) * derivative P).natDegree ≤ P.natDegree + 1 := by
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0]; simp
  · have h1 : (X * (X + 1) : ℝ[X]).natDegree ≤ 2 := by
      refine natDegree_mul_le.trans ?_
      have : ((X : ℝ[X]) + 1).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
      have hX : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    have h2 := natDegree_derivative_le P
    refine natDegree_mul_le.trans ?_
    omega

theorem natDegree_gauA_succ_le : ∀ k : ℕ, (gauA (k + 1)).natDegree ≤ k
  | 0 => by rw [gauA_one]; simp
  | k + 1 => by
    have ih := natDegree_gauA_succ_le k
    have h1 : ((1 : ℝ[X]) - C (2 * ((k + 1 : ℕ) : ℝ)) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have h2 := natDegree_gau_step (gauA (k + 1))
    rw [gauA]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      omega
    · omega

theorem natDegree_gauA_le (n : ℕ) : (gauA n).natDegree ≤ n := by
  rcases n with _ | k
  · simp [gauA]
  · exact (natDegree_gauA_succ_le k).trans (Nat.le_succ k)

/-- A polynomial is `O((1 + μ)^d)` on `μ ≥ 0`. -/
theorem poly_abs_le (P : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℝ, 0 ≤ μ → |P.eval μ| ≤ K * (1 + μ) ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun μ hμ => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [abs_mul, abs_pow, abs_of_nonneg hμ]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc μ ^ i ≤ (1 + μ) ^ i := pow_le_pow_left₀ hμ (by linarith) i
    _ ≤ (1 + μ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) hi'

theorem gauA_abs_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℝ, 0 ≤ μ → |(gauA n).eval μ| ≤ K * (1 + μ) ^ n := by
  obtain ⟨K, hK0, hK⟩ := poly_abs_le (gauA n)
  refine ⟨K, hK0, fun μ hμ => (hK μ hμ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (natDegree_gauA_le n)) hK0

/-- The coefficient of `λᵏ` in `A_{k+1}` is `(−1)ᵏ (k + 1)!`. -/
theorem coeff_gauA_succ : ∀ k : ℕ, (gauA (k + 1)).coeff k = (-1) ^ k * ((k + 1)! : ℝ)
  | 0 => by rw [gauA_one]; simp
  | k + 1 => by
    have ih := coeff_gauA_succ k
    have hdeg := natDegree_gauA_succ_le k
    have h0 : (gauA (k + 1)).coeff (k + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    have e : gauA (k + 1 + 1) = gauA (k + 1) - C (2 * ((k + 1 : ℕ) : ℝ)) * (X * gauA (k + 1)) +
        (X ^ 2 * derivative (gauA (k + 1)) + X * derivative (gauA (k + 1))) := by
      rw [gauA]; ring
    rw [e, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_add, coeff_X_mul, h0,
      coeff_derivative, h0, ih, Nat.factorial_succ (k + 1)]
    rcases k with _ | j
    · simp [coeff_X_pow_mul']
    · rw [show j + 1 + 1 = j + 2 from rfl, coeff_X_pow_mul, coeff_derivative, ih]
      push_cast
      ring

/-- "`A_k(λ)` is a polynomial in `λ` of degree `k − 1` when `k ≥ 1`." -/
theorem natDegree_gauA_succ (k : ℕ) : (gauA (k + 1)).natDegree = k := by
  refine le_antisymm (natDegree_gauA_succ_le k) (le_natDegree_of_ne_zero ?_)
  rw [coeff_gauA_succ]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

/-! ### The integrals -/

/-- The weight `e^{−λpt} t^{−p}`, the integrand of `E_p(λp)`. -/
noncomputable def gauW (l p t : ℝ) : ℝ := Real.exp (-(l * p * t)) * t ^ (-p)

/-- `H_k(t) = A_k(λt)/(λt + 1)^{2k}`. -/
noncomputable def gauH (k : ℕ) (l t : ℝ) : ℝ := (gauA k).eval (l * t) / (l * t + 1) ^ (2 * k)

/-- `G_k(t) = t A_k(λt)/(λt + 1)^{2k+1}`. -/
noncomputable def gauG (k : ℕ) (l t : ℝ) : ℝ :=
  t * (gauA k).eval (l * t) / (l * t + 1) ^ (2 * k + 1)

/-- `J_k = ∫_1^∞ e^{−λpt} t^{−p} H_k(t) dt`. -/
noncomputable def gauJ (k : ℕ) (l p : ℝ) : ℝ := ∫ t in Ioi (1 : ℝ), gauW l p t * gauH k l t

theorem gauG_deriv_alg (k : ℕ) (a a' u l t : ℝ) (hu : u + 1 ≠ 0) (hut : u = l * t) :
    ((1 * a + t * (a' * l)) * (u + 1) ^ (2 * k + 1) -
        t * a * (((2 * k + 1 : ℕ) : ℝ) * (u + 1) ^ (2 * k) * l)) / ((u + 1) ^ (2 * k + 1)) ^ 2 =
      ((1 - 2 * k * u) * a + u * (u + 1) * a') / (u + 1) ^ (2 * (k + 1)) := by
  have e1 : ((u + 1) ^ (2 * k + 1)) ^ 2 = (u + 1) ^ (2 * (k + 1)) * (u + 1) ^ (2 * k) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have e2 : (u + 1) ^ (2 * k + 1) = (u + 1) ^ (2 * k) * (u + 1) := pow_succ _ _
  rw [e1, e2, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu))
    (pow_ne_zero _ hu)]
  push_cast
  subst hut
  ring

/-- The recurrence 8.20.4 is `G_k′ = H_{k+1}`. -/
theorem hasDerivAt_gauG (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) :
    HasDerivAt (gauG k l) (gauH (k + 1) l t) t := by
  have hu : l * t + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => l * t) l t := by simpa using (hasDerivAt_id t).const_mul l
  have h2 : HasDerivAt (fun t : ℝ => (gauA k).eval (l * t))
      ((derivative (gauA k)).eval (l * t) * l) t :=
    ((gauA k).hasDerivAt (l * t)).comp t h1
  have h3 : HasDerivAt (fun t : ℝ => (l * t + 1) ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * (l * t + 1) ^ (2 * k) * l) t := by
    simpa using (h1.add_const 1).fun_pow (2 * k + 1)
  have h4 : HasDerivAt (fun t : ℝ => t * (gauA k).eval (l * t))
      (1 * (gauA k).eval (l * t) + t * ((derivative (gauA k)).eval (l * t) * l)) t :=
    (hasDerivAt_id t).mul h2
  have h : HasDerivAt (fun t : ℝ => t * (gauA k).eval (l * t) / (l * t + 1) ^ (2 * k + 1)) _ t :=
    h4.div h3 (pow_ne_zero _ hu)
  have e := gauG_deriv_alg k ((gauA k).eval (l * t)) ((derivative (gauA k)).eval (l * t))
    (l * t) l t hu rfl
  rw [e, ← dlmf_8_20_4] at h
  exact h

theorem hasDerivAt_gauW (l p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gauW l p) (-(p * (l + 1 / t)) * gauW l p t) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(l * p * t)))
      (Real.exp (-(l * p * t)) * -(l * p)) t := by
    have : HasDerivAt (fun t : ℝ => -(l * p * t)) (-(l * p)) t := by
      simpa using ((hasDerivAt_id t).const_mul (l * p)).fun_neg
    exact this.exp
  have h2 := Real.hasDerivAt_rpow_const (x := t) (p := -p) (Or.inl ht.ne')
  have h : HasDerivAt (fun t : ℝ => Real.exp (-(l * p * t)) * t ^ (-p)) _ t := h1.mul h2
  refine h.congr_deriv ?_
  rw [gauW, Real.rpow_sub_one ht.ne']
  field_simp
  ring

theorem gauW_nonneg {l p t : ℝ} (ht : 0 ≤ t) : 0 ≤ gauW l p t :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht _)

theorem gauW_le {l p t : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) (ht : 0 < t) : gauW l p t ≤ t ^ (-p) := by
  rw [gauW]
  refine mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) ?_
  rw [Real.exp_le_one_iff]
  have : 0 ≤ l * p * t := by positivity
  linarith

theorem integrableOn_gauW {l p : ℝ} (hl : 0 ≤ l) (hp : 1 < p) :
    IntegrableOn (gauW l p) (Ioi 1) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuousOn_id.rpow_const fun t ht => Or.inl (lt_trans one_pos ht).ne'
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [Real.norm_of_nonneg (gauW_nonneg ht0.le)]
    exact gauW_le hl (by linarith) ht0

/-- `|H_k(t)| ≤ K/(λ + 1)ᵏ` for `t ≥ 1`. -/
theorem gauH_abs_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l t : ℝ, 0 ≤ l → 1 ≤ t → |gauH k l t| ≤ K / (l + 1) ^ k := by
  obtain ⟨K, hK0, hK⟩ := gauA_abs_le k
  refine ⟨K, hK0, fun l t hl ht => ?_⟩
  have hu : 0 ≤ l * t := by positivity
  have hpos : 0 < l * t + 1 := by positivity
  have hle : l + 1 ≤ l * t + 1 := by nlinarith
  rw [gauH, abs_div, abs_of_pos (pow_pos hpos _), pow_mul', sq, ← div_div]
  calc |(gauA k).eval (l * t)| / (l * t + 1) ^ k / (l * t + 1) ^ k
      ≤ K * (1 + l * t) ^ k / (l * t + 1) ^ k / (l * t + 1) ^ k := by
        gcongr; exact hK _ hu
    _ = K / (l * t + 1) ^ k := by
        rw [add_comm 1 (l * t), mul_div_assoc, div_self (pow_ne_zero _ hpos.ne'), mul_one]
    _ ≤ K / (l + 1) ^ k := by gcongr

theorem gauH_abs_le_const (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l t : ℝ, 0 ≤ l → 1 ≤ t → |gauH k l t| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := gauH_abs_le k
  refine ⟨K, hK0, fun l t hl ht => (hK l t hl ht).trans ?_⟩
  exact div_le_self hK0 (one_le_pow₀ (by linarith))

theorem continuousOn_gauH (k : ℕ) {l : ℝ} (hl : 0 ≤ l) : ContinuousOn (gauH k l) (Ioi 1) := by
  have h1 : Continuous fun t : ℝ => (gauA k).eval (l * t) :=
    (gauA k).continuous.comp (continuous_const.mul continuous_id)
  refine ContinuousOn.div h1.continuousOn (by fun_prop) fun t ht => ?_
  have : 0 < l * t + 1 := by
    have := mul_nonneg hl (lt_trans one_pos ht).le
    linarith
  exact pow_ne_zero _ this.ne'

theorem integrableOn_gauW_mul_gauH (k : ℕ) {l p : ℝ} (hl : 0 ≤ l) (hp : 1 < p) :
    IntegrableOn (fun t => gauW l p t * gauH k l t) (Ioi 1) := by
  obtain ⟨K, hK0, hK⟩ := gauH_abs_le_const k
  have hW := integrableOn_gauW hl hp
  refine (hW.const_mul K).mono' ?_ ?_
  · exact hW.aestronglyMeasurable.mul
      ((continuousOn_gauH k hl).aestronglyMeasurable measurableSet_Ioi)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Real.norm_of_nonneg (gauW_nonneg ht0.le), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK l t hl ht.le) (gauW_nonneg ht0.le)

theorem gauG_eq (k : ℕ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) :
    (l + 1 / t) * gauG k l t = gauH k l t := by
  have hu : l * t + 1 ≠ 0 := by positivity
  rw [gauG, gauH, pow_succ]
  field_simp

theorem tendsto_gauW_mul_gauG (k : ℕ) {l p : ℝ} (hl : 0 ≤ l) (hp : 1 < p) :
    Tendsto (fun t => -(gauW l p t * gauG k l t) / p) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := gauH_abs_le_const k
  have h0 : Tendsto (fun t : ℝ => K * t ^ (-(p - 1)) / p) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 hp)).const_mul K).div_const p
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have hu : 0 < l * t + 1 := by positivity
  have hG : |gauG k l t| ≤ K * t := by
    have e : gauG k l t = t / (l * t + 1) * gauH k l t := by
      rw [gauG, gauH, pow_succ]; field_simp
    rw [e, abs_mul, abs_of_nonneg (by positivity), mul_comm K]
    refine mul_le_mul ?_ (hK l t hl ht) (abs_nonneg _) ht0.le
    rw [div_le_iff₀ hu]
    nlinarith [mul_nonneg hl (mul_nonneg ht0.le ht0.le)]
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_nonneg (gauW_nonneg ht0.le),
    abs_of_pos (by linarith : 0 < p)]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  calc gauW l p t * |gauG k l t| ≤ t ^ (-p) * (K * t) :=
        mul_le_mul (gauW_le hl (by linarith) ht0) hG (abs_nonneg _) (Real.rpow_nonneg ht0.le _)
    _ = K * t ^ (-(p - 1)) := by
        rw [show -(p - 1) = -p + 1 by ring, Real.rpow_add_one ht0.ne']; ring

/-- One integration by parts: `J_k = e^{−λp} A_k(λ)/((λ + 1)^{2k+1} p) + J_{k+1}/p`. -/
theorem gau_step (k : ℕ) {l p : ℝ} (hl : 0 ≤ l) (hp : 1 < p) :
    gauJ k l p = Real.exp (-(l * p)) * (gauA k).eval l / ((l + 1) ^ (2 * k + 1) * p) +
      gauJ (k + 1) l p / p := by
  have hp0 : p ≠ 0 := by linarith
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => -(gauW l p t * gauG k l t) / p)
      (gauW l p t * gauH k l t - gauW l p t * gauH (k + 1) l t / p) t := by
    intro t ht
    have h := (((hasDerivAt_gauW l p ht).mul (hasDerivAt_gauG k hl ht)).neg).div_const p
    refine h.congr_deriv ?_
    rw [← gauG_eq k hl ht]
    field_simp
    ring
  have hint1 := integrableOn_gauW_mul_gauH k hl hp
  have hint2 := integrableOn_gauW_mul_gauH (k + 1) hl hp
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 1 one_pos).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (lt_trans one_pos ht)) (hint1.sub (hint2.div_const p))
    (tendsto_gauW_mul_gauG k hl hp)
  rw [integral_sub (f := fun t => gauW l p t * gauH k l t)
    (g := fun t => gauW l p t * gauH (k + 1) l t / p) hint1 (hint2.div_const p),
    integral_div] at key
  have e1 : gauW l p 1 = Real.exp (-(l * p)) := by simp [gauW]
  have e2 : gauG k l 1 = (gauA k).eval l / (l + 1) ^ (2 * k + 1) := by simp [gauG]
  rw [e1, e2] at key
  rw [gauJ, gauJ]
  have hl1 : (l + 1) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have : Real.exp (-(l * p)) * (gauA k).eval l / ((l + 1) ^ (2 * k + 1) * p) =
      0 - -(Real.exp (-(l * p)) * ((gauA k).eval l / (l + 1) ^ (2 * k + 1))) / p := by
    field_simp; ring
  rw [this, ← key]; ring

theorem gauJ_zero (l p : ℝ) : gauJ 0 l p = genExpIntR p (l * p) := by
  rw [gauJ, genExpIntR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [gauH, gauW, gauA]

/-- The exact expansion with remainder. -/
theorem gau_expansion (n : ℕ) {l p : ℝ} (hl : 0 ≤ l) (hp : 1 < p) :
    genExpIntR p (l * p) = Real.exp (-(l * p)) / ((l + 1) * p) *
        ∑ k ∈ Finset.range n, (gauA k).eval l / ((l + 1) ^ (2 * k) * p ^ k) +
      gauJ n l p / p ^ n := by
  have hp0 : p ≠ 0 := by linarith
  have hl1 : l + 1 ≠ 0 := by linarith
  rw [← gauJ_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, gau_step n hl hp, Finset.sum_range_succ]
    field_simp
    ring

theorem gauJ_abs_le (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l p : ℝ, 0 ≤ l → 1 < p →
      |gauJ k l p| ≤ K / (l + 1) ^ k * genExpIntR p (l * p) := by
  obtain ⟨K, hK0, hK⟩ := gauH_abs_le k
  refine ⟨K, hK0, fun l p hl hp => ?_⟩
  have hW := integrableOn_gauW hl hp
  have hW' : IntegrableOn (fun t => K / (l + 1) ^ k * gauW l p t) (Ioi 1) := hW.const_mul _
  have h := norm_integral_le_of_norm_le hW'
    (f := fun t => gauW l p t * gauH k l t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, Real.norm_of_nonneg (gauW_nonneg ht0.le), mul_comm (K / (l + 1) ^ k)]
      exact mul_le_mul_of_nonneg_left (hK l t hl ht.le) (gauW_nonneg ht0.le))
  rw [integral_const_mul, Real.norm_eq_abs] at h
  have e : ∫ t in Ioi (1 : ℝ), gauW l p t = genExpIntR p (l * p) := rfl
  rw [← e]
  exact h

/-- `E_p(λp) ≤ 2e^{−λp}/((λ + 1)p)` for `p ≥ 2`. -/
theorem genExpIntR_mul_le {l p : ℝ} (hl : 0 ≤ l) (hp : 2 ≤ p) :
    genExpIntR p (l * p) ≤ 2 * (Real.exp (-(l * p)) / ((l + 1) * p)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have h := gau_expansion 1 hl hp1
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, mul_one, pow_one] at h
  have hA0 : (gauA 0).eval l = 1 := by simp [gauA]
  rw [hA0, div_one, mul_one] at h
  have hJ0 : 0 ≤ genExpIntR p (l * p) := by
    rw [← gauJ_zero]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      refine mul_nonneg (gauW_nonneg ht0.le) ?_
      rw [gauH]; simp [gauA]
  have hJ1 : gauJ 1 l p ≤ genExpIntR p (l * p) := by
    rw [← gauJ_zero]
    refine setIntegral_mono_on (integrableOn_gauW_mul_gauH 1 hl hp1)
      (integrableOn_gauW_mul_gauH 0 hl hp1) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    refine mul_le_mul_of_nonneg_left ?_ (gauW_nonneg ht0.le)
    have hu : 1 ≤ l * t + 1 := by
      have := mul_nonneg hl ht0.le
      linarith
    have e0 : gauH 0 l t = 1 := by simp [gauH, gauA]
    rw [e0, gauH, gauA_one]
    simp only [eval_one, mul_one]
    exact div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity)
  have h2 : gauJ 1 l p / p ≤ genExpIntR p (l * p) / 2 := by
    calc gauJ 1 l p / p ≤ genExpIntR p (l * p) / p := by gcongr
      _ ≤ genExpIntR p (l * p) / 2 := by gcongr
  linarith

/-- **DLMF 8.20.6**: `E_p(λp) ∼ (e^{−λp}/((λ + 1)p)) ∑_{k=0}^∞ A_k(λ)/((λ + 1)^{2k} pᵏ)` as
`p → ∞`, uniformly for `λ ∈ [0, ∞)`: after `n` terms the relative error is at most
`C/((λ + 1)ⁿ pⁿ)`, for all `p ≥ 2` and `λ ≥ 0`. -/
theorem dlmf_8_20_6 (n : ℕ) :
    ∃ C : ℝ, ∀ l p : ℝ, 0 ≤ l → 2 ≤ p →
      |genExpIntR p (l * p) - Real.exp (-(l * p)) / ((l + 1) * p) *
          ∑ k ∈ Finset.range n, (gauA k).eval l / ((l + 1) ^ (2 * k) * p ^ k)| ≤
        C * (Real.exp (-(l * p)) / ((l + 1) * p)) / ((l + 1) ^ n * p ^ n) := by
  obtain ⟨K, hK0, hK⟩ := gauJ_abs_le n
  refine ⟨2 * K, fun l p hl hp => ?_⟩
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hl1 : 0 < l + 1 := by linarith
  rw [gau_expansion n hl hp1, add_sub_cancel_left, abs_div, abs_of_pos (pow_pos hp0 n)]
  have h1 := hK l p hl hp1
  have h2 := genExpIntR_mul_le hl hp
  have h3 : K / (l + 1) ^ n * genExpIntR p (l * p) ≤
      K / (l + 1) ^ n * (2 * (Real.exp (-(l * p)) / ((l + 1) * p))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc |gauJ n l p| / p ^ n
      ≤ K / (l + 1) ^ n * (2 * (Real.exp (-(l * p)) / ((l + 1) * p))) / p ^ n := by
        gcongr; exact h1.trans h3
    _ = _ := by field_simp

/-- **DLMF 8.20.6** for the principal `E_p` (`λ > 0`). -/
theorem dlmf_8_20_6_complex (n : ℕ) :
    ∃ C : ℝ, ∀ l p : ℝ, 0 < l → 2 ≤ p →
      ‖genExpIntE (p : ℂ) ((l * p : ℝ) : ℂ) - ((Real.exp (-(l * p)) / ((l + 1) * p) *
          ∑ k ∈ Finset.range n, (gauA k).eval l / ((l + 1) ^ (2 * k) * p ^ k) : ℝ) : ℂ)‖ ≤
        C * (Real.exp (-(l * p)) / ((l + 1) * p)) / ((l + 1) ^ n * p ^ n) := by
  obtain ⟨C, hC⟩ := dlmf_8_20_6 n
  refine ⟨C, fun l p hl hp => ?_⟩
  rw [genExpIntE_ofReal p (mul_pos hl (by linarith)), ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact hC l p hl.le hp

end Azurite.DLMF
