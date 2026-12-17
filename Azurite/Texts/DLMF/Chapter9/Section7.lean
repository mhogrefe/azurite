/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2
public import Azurite.Texts.DLMF.Chapter5.Section6
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

@[expose] public section

/-!
# DLMF §9.7(i): notation for the asymptotic expansions

* **9.7.1** (`airyZeta`): `ζ = (2/3) z^{3/2}`.
* **9.7.2** (`airyU`, `airyV`, `dlmf_9_7_2`): `u₀ = v₀ = 1`,
  `u_k = (2k + 1)(2k + 3)⋯(6k − 1)/(216^k k!) = (6k − 5)(6k − 3)(6k − 1)/((2k − 1)216k) u_{k−1}`,
  `v_k = (6k + 1)/(1 − 6k) u_k`; also `u_k = Γ(3k + 1/2)/(√π (2k)! (27/2)^k)` (`airyU_eq_Gamma`),
  the form in which the coefficients arise in §9.7(ii).
* **9.7.3** (`airyChi`): `χ(x) = π^{1/2} Γ(x/2 + 1)/Γ(x/2 + 1/2)`; **9.7.4** (`dlmf_9_7_4`):
  `χ(x) ∼ (πx/2)^{1/2}` (from Gautschi's inequality 5.6.4).
* **Table 9.7.1** (`dlmf_table_9_7_1`): `χ(n)`, `n = 1, …, 20`, to 2D.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 9.7.1**: `ζ = (2/3) z^{3/2}`. -/
noncomputable def airyZeta (z : ℂ) : ℂ := 2 / 3 * z ^ (3 / 2 : ℂ)

/-- **DLMF 9.7.2**: `u₀ = 1`, `u_k = (6k − 5)(6k − 3)(6k − 1)/((2k − 1)216k) u_{k−1}`. -/
noncomputable def airyU : ℕ → ℝ
  | 0 => 1
  | k + 1 => (6 * k + 1) * (6 * k + 3) * (6 * k + 5) / ((2 * k + 1) * 216 * (k + 1)) * airyU k

/-- **DLMF 9.7.2**: `v_k = (6k + 1)/(1 − 6k) u_k` (`v₀ = 1`). -/
noncomputable def airyV (k : ℕ) : ℝ := (6 * k + 1) / (1 - 6 * k) * airyU k

theorem airyV_zero : airyV 0 = 1 := by simp [airyV, airyU]

/-- **DLMF 9.7.2**: for `k ≥ 1`, `u_k = (2k + 1)(2k + 3)⋯(6k − 1)/(216^k k!)` (the odd numbers from
`2k + 1` to `6k − 1`, i.e. `(6k − 1)‼/(2k − 1)‼`), and the recurrence. -/
theorem dlmf_9_7_2 (k : ℕ) :
    airyU (k + 1) = ((6 * k + 5)‼ : ℝ) / ((2 * k + 1)‼ : ℝ) / (216 ^ (k + 1) * ((k + 1)! : ℝ)) ∧
      airyU (k + 1) = (6 * (k + 1 : ℝ) - 5) * (6 * (k + 1) - 3) * (6 * (k + 1) - 1) /
        ((2 * (k + 1 : ℝ) - 1) * 216 * (k + 1)) * airyU k := by
  refine ⟨?_, ?_⟩
  · induction k with
    | zero => simp [airyU, Nat.doubleFactorial]; norm_num
    | succ k ih =>
      have h1 : (6 * (k + 1) + 5)‼ = (6 * k + 11) * ((6 * k + 9) * ((6 * k + 7) * (6 * k + 5)‼)) := by
        rw [show 6 * (k + 1) + 5 = (6 * k + 9) + 2 by ring, Nat.doubleFactorial_add_two,
          show 6 * k + 9 = (6 * k + 7) + 2 by ring, Nat.doubleFactorial_add_two,
          show 6 * k + 7 = (6 * k + 5) + 2 by ring, Nat.doubleFactorial_add_two]
      have h2 : (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.doubleFactorial_add_two]
      have hd : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
      have hf : (0 : ℝ) < ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [airyU, ih, h1, h2, Nat.factorial_succ (k + 1)]
      push_cast
      field_simp
      ring
  · rw [airyU]; ring_nf

/-- `u_k = Γ(3k + 1/2)/(√π (2k)! (27/2)^k)`. -/
theorem airyU_eq_Gamma (k : ℕ) :
    airyU k = Real.Gamma (3 * k + 1 / 2) / (Real.sqrt π * ((2 * k)! : ℝ) * (27 / 2) ^ k) := by
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  induction k with
  | zero =>
    simp only [airyU, Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      pow_zero, mul_one, Real.Gamma_one_half_eq]
    field_simp
  | succ k ih =>
    have hG : Real.Gamma (3 * ((k + 1 : ℕ) : ℝ) + 1 / 2) =
        (3 * k + 5 / 2) * ((3 * k + 3 / 2) * ((3 * k + 1 / 2) * Real.Gamma (3 * k + 1 / 2))) := by
      set a : ℝ := 3 * k + 1 / 2 with ha
      have ha0 : 0 < a := by positivity
      rw [show 3 * ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((a + 1) + 1) + 1 by rw [ha]; push_cast; ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
        Real.Gamma_add_one ha0.ne']
      ring
    have hf : ((2 * (k + 1))! : ℝ) = (2 * k + 2) * ((2 * k + 1) * ((2 * k)! : ℝ)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf0 : (0 : ℝ) < ((2 * k)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [airyU, ih, hG, hf]
    field_simp
    ring

theorem airyU_pos (k : ℕ) : 0 < airyU k := by
  induction k with
  | zero => simp [airyU]
  | succ k ih => rw [airyU]; positivity

/-! ### `χ` -/

/-- **DLMF 9.7.3**: `χ(x) = π^{1/2} Γ(x/2 + 1)/Γ(x/2 + 1/2)`. -/
noncomputable def airyChi (x : ℝ) : ℝ := Real.sqrt π * Real.Gamma (x / 2 + 1) / Real.Gamma (x / 2 + 1 / 2)

/-- `(πx/2)^{1/2} < χ(x) < (π(x + 2)/2)^{1/2}` for `x > 0` (Gautschi). -/
theorem airyChi_bounds {x : ℝ} (hx : 0 < x) :
    Real.sqrt (π * x / 2) < airyChi x ∧ airyChi x < Real.sqrt (π * (x + 2) / 2) := by
  have h := dlmf_5_6_4 (x := x / 2) (s := 1 / 2) (by positivity) (by norm_num) (by norm_num)
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have e1 : Real.sqrt (π * x / 2) = Real.sqrt π * Real.sqrt (x / 2) := by
    rw [mul_div_assoc, Real.sqrt_mul Real.pi_pos.le]
  have e2 : Real.sqrt (π * (x + 2) / 2) = Real.sqrt π * Real.sqrt (x / 2 + 1) := by
    rw [mul_div_assoc, Real.sqrt_mul Real.pi_pos.le]; congr 2; ring
  rw [e1, e2, airyChi, mul_div_assoc]
  exact ⟨mul_lt_mul_of_pos_left h.1 hsp, mul_lt_mul_of_pos_left h.2 hsp⟩

/-- **DLMF 9.7.4**: `χ(x) ∼ (πx/2)^{1/2}` as `x → ∞`. -/
theorem dlmf_9_7_4 : Tendsto (fun x => airyChi x / Real.sqrt (π * x / 2)) atTop (𝓝 1) := by
  have hup : Tendsto (fun x : ℝ => Real.sqrt (π * (x + 2) / 2) / Real.sqrt (π * x / 2)) atTop
      (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => Real.sqrt (1 + 2 / x)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add h2).sqrt
      simpa using this
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ π * x / 2)]
    congr 1
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have := (airyChi_bounds hx).1
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (airyChi_bounds hx).2.le (Real.sqrt_nonneg _)

/-! ### Table 9.7.1 -/

/-- `χ(x + 2) = χ(x)(x + 2)/(x + 1)`. -/
theorem airyChi_add_two {x : ℝ} (hx : 0 < x) : airyChi (x + 2) = airyChi x * (x + 2) / (x + 1) := by
  have h1 : (x + 2) / 2 + 1 = (x / 2 + 1) + 1 := by ring
  have h2 : (x + 2) / 2 + 1 / 2 = (x / 2 + 1 / 2) + 1 := by ring
  have g1 := Real.Gamma_pos_of_pos (show 0 < x / 2 + 1 by positivity)
  have g2 := Real.Gamma_pos_of_pos (show 0 < x / 2 + 1 / 2 by positivity)
  have e1 : Real.Gamma ((x + 2) / 2 + 1) = (x / 2 + 1) * Real.Gamma (x / 2 + 1) := by
    rw [h1, Real.Gamma_add_one (by positivity)]
  have e2 : Real.Gamma ((x + 2) / 2 + 1 / 2) = (x / 2 + 1 / 2) * Real.Gamma (x / 2 + 1 / 2) := by
    rw [h2, Real.Gamma_add_one (by positivity)]
  rw [airyChi, airyChi, e1, e2]
  field_simp

theorem airyChi_one : airyChi 1 = π / 2 := by
  rw [airyChi, show (1 : ℝ) / 2 + 1 = 1 / 2 + 1 by norm_num, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_one]
  have := Real.mul_self_sqrt Real.pi_pos.le
  linarith [this]

theorem airyChi_two : airyChi 2 = 2 := by
  rw [airyChi, show (2 : ℝ) / 2 + 1 = 2 by norm_num, show (2 : ℝ) / 2 + 1 / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_two]
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- **Table 9.7.1**: `χ(n)` for `n = 1, …, 20`, to 2D. -/
theorem dlmf_table_9_7_1 :
    |airyChi 1 - 1.57| < 0.005 ∧
      |airyChi 2 - 2.00| < 0.005 ∧
      |airyChi 3 - 2.36| < 0.005 ∧
      |airyChi 4 - 2.67| < 0.005 ∧
      |airyChi 5 - 2.95| < 0.005 ∧
      |airyChi 6 - 3.20| < 0.005 ∧
      |airyChi 7 - 3.44| < 0.005 ∧
      |airyChi 8 - 3.66| < 0.005 ∧
      |airyChi 9 - 3.87| < 0.005 ∧
      |airyChi 10 - 4.06| < 0.005 ∧
      |airyChi 11 - 4.25| < 0.005 ∧
      |airyChi 12 - 4.43| < 0.005 ∧
      |airyChi 13 - 4.61| < 0.005 ∧
      |airyChi 14 - 4.77| < 0.005 ∧
      |airyChi 15 - 4.94| < 0.005 ∧
      |airyChi 16 - 5.09| < 0.005 ∧
      |airyChi 17 - 5.24| < 0.005 ∧
      |airyChi 18 - 5.39| < 0.005 ∧
      |airyChi 19 - 5.54| < 0.005 ∧
      |airyChi 20 - 5.68| < 0.005 := by
  have c1 : airyChi 1 = 1 / 2 * π := by rw [airyChi_one]; ring
  have c2 : airyChi 2 = 2 := by rw [airyChi_two]
  have c3 : airyChi 3 = 3 / 4 * π := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num, airyChi_add_two (by norm_num), c1]; ring
  have c4 : airyChi 4 = 8 / 3 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, airyChi_add_two (by norm_num), c2]; ring
  have c5 : airyChi 5 = 15 / 16 * π := by
    rw [show (5 : ℝ) = 3 + 2 by norm_num, airyChi_add_two (by norm_num), c3]; ring
  have c6 : airyChi 6 = 16 / 5 := by
    rw [show (6 : ℝ) = 4 + 2 by norm_num, airyChi_add_two (by norm_num), c4]; ring
  have c7 : airyChi 7 = 35 / 32 * π := by
    rw [show (7 : ℝ) = 5 + 2 by norm_num, airyChi_add_two (by norm_num), c5]; ring
  have c8 : airyChi 8 = 128 / 35 := by
    rw [show (8 : ℝ) = 6 + 2 by norm_num, airyChi_add_two (by norm_num), c6]; ring
  have c9 : airyChi 9 = 315 / 256 * π := by
    rw [show (9 : ℝ) = 7 + 2 by norm_num, airyChi_add_two (by norm_num), c7]; ring
  have c10 : airyChi 10 = 256 / 63 := by
    rw [show (10 : ℝ) = 8 + 2 by norm_num, airyChi_add_two (by norm_num), c8]; ring
  have c11 : airyChi 11 = 693 / 512 * π := by
    rw [show (11 : ℝ) = 9 + 2 by norm_num, airyChi_add_two (by norm_num), c9]; ring
  have c12 : airyChi 12 = 1024 / 231 := by
    rw [show (12 : ℝ) = 10 + 2 by norm_num, airyChi_add_two (by norm_num), c10]; ring
  have c13 : airyChi 13 = 3003 / 2048 * π := by
    rw [show (13 : ℝ) = 11 + 2 by norm_num, airyChi_add_two (by norm_num), c11]; ring
  have c14 : airyChi 14 = 2048 / 429 := by
    rw [show (14 : ℝ) = 12 + 2 by norm_num, airyChi_add_two (by norm_num), c12]; ring
  have c15 : airyChi 15 = 6435 / 4096 * π := by
    rw [show (15 : ℝ) = 13 + 2 by norm_num, airyChi_add_two (by norm_num), c13]; ring
  have c16 : airyChi 16 = 32768 / 6435 := by
    rw [show (16 : ℝ) = 14 + 2 by norm_num, airyChi_add_two (by norm_num), c14]; ring
  have c17 : airyChi 17 = 109395 / 65536 * π := by
    rw [show (17 : ℝ) = 15 + 2 by norm_num, airyChi_add_two (by norm_num), c15]; ring
  have c18 : airyChi 18 = 65536 / 12155 := by
    rw [show (18 : ℝ) = 16 + 2 by norm_num, airyChi_add_two (by norm_num), c16]; ring
  have c19 : airyChi 19 = 230945 / 131072 * π := by
    rw [show (19 : ℝ) = 17 + 2 by norm_num, airyChi_add_two (by norm_num), c17]; ring
  have c20 : airyChi 20 = 262144 / 46189 := by
    rw [show (20 : ℝ) = 18 + 2 by norm_num, airyChi_add_two (by norm_num), c18]; ring
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

end Azurite.DLMF
