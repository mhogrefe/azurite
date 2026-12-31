/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer
public import Azurite.Texts.DLMF.Chapter10.Section74

@[expose] public section

/-!
# DLMF §10.74(iv): Miller's algorithm for `J_{ν+n}(z)`, `ν > 0`

For orders that are not integers the normalizing condition 10.12.4 is replaced by 10.23.15,
`∑_k(ν + 2k)Γ(ν + k)/k!·J_{ν+2k}(z) = (½z)^ν` (`besselJWeightNu`). The weights grow at most geometrically and `J_{ν+n}(z)` decreases like `1/n!`,
so that backward recurrence from `y_{N+1} = 0`, `y_N = 1`, normalized by this condition, converges to `J_{ν+n}(z)` (`dlmf_10_74_iv_J_nu`).
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- The weights of 10.23.15, divided by `(½z)^ν`. -/
noncomputable def besselJWeightNu (ν : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  if Even n then (ν + n) * Gamma (ν + (n / 2 : ℕ)) / ((n / 2)! : ℂ) / (1 / 2 * z) ^ (ν : ℂ) else 0

theorem besselJWeightNu_even (ν : ℝ) (z : ℂ) (k : ℕ) :
    besselJWeightNu ν z (2 * k) = (ν + 2 * k) * Gamma (ν + k) / (k ! : ℂ) / (1 / 2 * z) ^ (ν : ℂ) := by
  have h : 2 * k / 2 = k := Nat.mul_div_cancel_left k two_pos
  rw [besselJWeightNu, ite_eq_left (even_two_mul k), h]; push_cast; rfl

theorem besselJWeightNu_odd (ν : ℝ) (z : ℂ) (k : ℕ) : besselJWeightNu ν z (2 * k + 1) = 0 := by
  rw [besselJWeightNu, ite_eq_right (Nat.not_even_two_mul_add_one k)]

theorem hasSum_besselJWeightNu {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ => besselJWeightNu ν z n * besselJ (ν + n) z) 1 := by
  have hq : (1 / 2 * z) ^ (ν : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) hz))
  have hν' : ∀ n : ℕ, (ν : ℂ) ≠ -n := fun n h => by
    have h1 : ν = -(n : ℝ) := by exact_mod_cast h
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have h := (dlmf_10_23_15 hν' hz).div_const ((1 / 2 * z) ^ (ν : ℂ))
  rw [div_self hq] at h
  set f : ℕ → ℂ := fun n => besselJWeightNu ν z n * besselJ (ν + n) z with hf
  have h1 : HasSum (fun k : ℕ => f (2 * k)) 1 := by
    refine h.congr_fun fun k => ?_
    have e : (ν : ℂ) + (2 * k : ℕ) = ν + 2 * k := by push_cast; rfl
    simp only [hf]
    rw [besselJWeightNu_even, e]
    ring
  have h2 : HasSum (fun k : ℕ => f (2 * k + 1)) 0 := by
    refine hasSum_zero.congr_fun fun k => ?_
    simp only [hf]
    rw [besselJWeightNu_odd, zero_mul]
  have h3 := h1.even_add_odd h2
  rwa [add_zero] at h3

/-- The weights grow at most geometrically. -/
theorem exists_besselJWeightNu_le {ν : ℝ} (hν : 0 < ν) (z : ℂ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ n, ‖besselJWeightNu ν z n‖ ≤ C * R ^ n := by
  have hG := Real.Gamma_pos_of_pos hν
  have hΓ (j : ℕ) : Real.Gamma (ν + j) / j ! ≤ Real.Gamma ν * (ν + 1) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj : (0 : ℝ) ≤ j := j.cast_nonneg
      have e : Real.Gamma (ν + (j + 1 : ℕ)) = (ν + j) * Real.Gamma (ν + j) := by
        rw [← Real.Gamma_add_one (by positivity)]; congr 1; push_cast; ring
      rw [e, Nat.factorial_succ]; push_cast
      have h1 : (ν + j) / (j + 1) ≤ ν + 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      calc (ν + j) * Real.Gamma (ν + j) / ((j + 1) * j !) = (ν + j) / (j + 1) * (Real.Gamma (ν + j) / j !) := by field_simp
        _ ≤ (ν + 1) * (Real.Gamma ν * (ν + 1) ^ j) := by
          have : 0 < Real.Gamma (ν + j) := Real.Gamma_pos_of_pos (by positivity)
          gcongr
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(ν + 1) * Real.Gamma ν * ‖(1 / 2 * z) ^ (ν : ℂ)‖⁻¹, 2 * (ν + 1), by positivity, by linarith, fun n => ?_⟩
  rw [besselJWeightNu]
  split_ifs with hn
  · obtain ⟨j, hj⟩ := hn
    have hj' : n / 2 = j := by omega
    rw [hj', norm_div, norm_div, norm_mul, norm_natCast, show ((ν : ℂ) + n) = ((ν + n : ℝ) : ℂ) by push_cast; rfl,
      show ((ν : ℂ) + j) = ((ν + j : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
    have h1 : ν + n ≤ (ν + 1) * 2 ^ n := by
      have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h3 : (ν + 1) ^ j ≤ (ν + 1) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    calc (ν + n) * Real.Gamma (ν + j) / j ! / ‖(1 / 2 * z) ^ (ν : ℂ)‖ = (ν + n) * (Real.Gamma (ν + j) / j !) * ‖(1 / 2 * z) ^ (ν : ℂ)‖⁻¹ := by
          rw [div_eq_mul_inv _ ‖_‖, mul_div_assoc]
      _ ≤ (ν + 1) * 2 ^ n * (Real.Gamma ν * (ν + 1) ^ n) * ‖(1 / 2 * z) ^ (ν : ℂ)‖⁻¹ := by
          have := Real.Gamma_pos_of_pos (show 0 < ν + j by positivity)
          have := (hΓ j).trans (mul_le_mul_of_nonneg_left h3 hG.le)
          gcongr
      _ = _ := by rw [mul_pow]; ring
  · rw [norm_zero]; positivity

/-- The coefficients of 10.6.1 for the orders `ν + n`. -/
noncomputable def besselRecBNu (ν : ℝ) (z : ℂ) (n : ℕ) : ℂ := 2 * (ν + n) / z

theorem besselJ_nu_isRec3 (ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    IsRec3 (fun _ => 1) (besselRecBNu ν z) (fun _ => 1) (fun n => besselJ (ν + n) z) ∧
    IsRec3 (fun _ => 1) (besselRecBNu ν z) (fun _ => 1) (fun n => besselY (ν + n) z) := by
  constructor <;> intro n hn <;> simp only [besselRecBNu]
  · have h := besselJ_rec (ν + n) hz
    rw [show (ν : ℂ) + (n + 1 : ℕ) = ν + n + 1 by push_cast; ring, show (ν : ℂ) + (n - 1 : ℕ) = ν + n - 1 by push_cast [Nat.cast_sub hn]; ring]
    linear_combination h
  · have h := besselY_rec (ν + n) hz
    rw [show (ν : ℂ) + (n + 1 : ℕ) = ν + n + 1 by push_cast; ring, show (ν : ℂ) + (n - 1 : ℕ) = ν + n - 1 by push_cast [Nat.cast_sub hn]; ring]
    linear_combination h

/-- `R^{n}J_{ν+n}(z) → 0` for every `R`. -/
theorem tendsto_pow_mul_besselJ_nu {ν : ℝ} (hν : 0 < ν) (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => R ^ (n + 1) * ‖besselJ (ν + (n + 1 : ℕ)) z‖) atTop (𝓝 0) := by
  set q := ‖1 / 2 * z‖
  have h := ((tendsto_add_atTop_iff_nat 1).2 (FloorSemiring.tendsto_pow_div_factorial_atTop (R * q))).const_mul (q ^ ν * Real.exp |z.im|)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := dlmf_10_14_4 (ν := ν + (n + 1 : ℕ)) (by push_cast; linarith) z
  rw [show ((ν + (n + 1 : ℕ) : ℝ) : ℂ) = ν + (n + 1 : ℕ) by push_cast; ring] at h1
  have h2 : ((n + 1)! : ℝ) ≤ Real.Gamma (ν + (n + 1 : ℕ) + 1) := by
    have := Real.Gamma_strictMonoOn_Ici.monotoneOn (show ((n + 1 : ℕ) + 1 : ℝ) ∈ Set.Ici 2 from by
      simp only [Set.mem_Ici]; push_cast; linarith) (show (ν + (n + 1 : ℕ) + 1 : ℝ) ∈ Set.Ici 2 from by
      simp only [Set.mem_Ici]; push_cast; linarith) (by linarith)
    rwa [Real.Gamma_nat_eq_factorial] at this
  have hf : (0 : ℝ) < (n + 1)! := by positivity
  have hp : q ^ (ν + (n + 1 : ℕ)) = q ^ ν * q ^ (n + 1) := by
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) hν.le (Nat.cast_nonneg _), Real.rpow_natCast]
  calc _ ≤ R ^ (n + 1) * (q ^ (ν + (n + 1 : ℕ)) * Real.exp |z.im| / Real.Gamma (ν + (n + 1 : ℕ) + 1)) := by gcongr
    _ ≤ R ^ (n + 1) * (q ^ (ν + (n + 1 : ℕ)) * Real.exp |z.im| / (n + 1)!) := by gcongr
    _ = _ := by rw [hp, mul_pow]; ring

/-- **§10.74(iv)**, `ν > 0`: Miller's algorithm with the normalizing condition 10.23.15 converges to `J_{ν+n}(z)`, `n = 0, 1, 2, …`, for every complex
`z ≠ 0`. -/
theorem dlmf_10_74_iv_J_nu {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    Tendsto (fun N => millerSumNorm (fun _ => 1) (besselRecBNu ν z) (fun _ => 1) (besselJWeightNu ν z) N n) atTop (𝓝 (besselJ (ν + n) z)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨hJ, hY⟩ := besselJ_nu_isRec3 ν hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hg (n : ℕ) (hn : 1 ≤ n) : ‖besselY (ν + (n + 1 : ℕ)) z‖ ≥ 2 * n / ‖z‖ * ‖besselY (ν + n) z‖ - ‖besselY (ν + (n - 1 : ℕ)) z‖ := by
    have h1 := hY n hn
    have e : besselRecBNu ν z n * besselY (ν + n) z = besselY (ν + (n + 1 : ℕ)) z + besselY (ν + (n - 1 : ℕ)) z := by linear_combination -h1
    have h2 : 2 * n / ‖z‖ ≤ ‖besselRecBNu ν z n‖ := by
      rw [besselRecBNu, norm_div, norm_mul, Complex.norm_ofNat, show (ν : ℂ) + n = ((ν + n : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by positivity)]
      gcongr; linarith
    have h3 := norm_add_le (besselY (ν + (n + 1 : ℕ)) z) (besselY (ν + (n - 1 : ℕ)) z)
    rw [← e, norm_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (besselY (ν + n) z))
    linarith
  have hw0 : Tendsto (fun n : ℕ => ‖besselJ (ν + n) z‖) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa using tendsto_pow_mul_besselJ_nu hν z zero_le_one
  obtain ⟨C, R, hC, hR, hb⟩ := exists_besselJWeightNu_le hν z
  have hbw : Tendsto (fun N : ℕ => ‖besselJ (ν + (N + 1 : ℕ)) z‖ * ∑ k ∈ Finset.range (N + 1), ‖besselJWeightNu ν z k‖) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_besselJ_nu hν z (R := 2 * R) (by linarith)).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (fun N => ?_) h
    have h1 : ∑ k ∈ Finset.range (N + 1), ‖besselJWeightNu ν z k‖ ≤ ((N + 1 : ℕ) : ℝ) * (C * R ^ (N + 1)) := by
      refine (Finset.sum_le_card_nsmul _ _ (C * R ^ (N + 1)) fun k hk => (hb k).trans ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
      have : k ≤ N + 1 := (Finset.mem_range.1 hk).le
      gcongr
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ (N + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le
    calc _ ≤ ‖besselJ (ν + (N + 1 : ℕ)) z‖ * (2 ^ (N + 1) * (C * R ^ (N + 1))) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨a, b, c⟩ := miller_conditions_weights (w := fun n : ℕ => besselJ (ν + n) z) (g := fun n : ℕ => besselY (ν + n) z)
    (b := besselJWeightNu ν z) (δ := 2 / (π * z)) hg hz (div_ne_zero two_ne_zero (mul_ne_zero hπ hz)) (fun n => by
      have h := dlmf_10_5_2_cross (ν + n) hz
      rw [show (ν : ℂ) + (n + 1 : ℕ) = ν + n + 1 by push_cast; ring, h]) hw0 hbw
  have hs := hasSum_besselJWeightNu hν hz
  refine dlmf_3_6_iii_miller_sum (w := fun n : ℕ => besselJ (ν + n) z) (fun _ _ => one_ne_zero) (fun _ _ => one_ne_zero) hJ (fun h => ?_) hY
    ⟨a, b⟩ hs c n
  simp only [show ∀ n : ℕ, besselJ (ν + n) z = 0 from fun n => congrFun h n, mul_zero] at hs
  exact one_ne_zero (hs.unique hasSum_zero)

end Azurite.DLMF
