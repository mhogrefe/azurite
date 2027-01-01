/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Apery.Casoratian
public import Azurite.Theory.Apery.Integrality
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Apéry's theorem: `ζ(3)` is irrational

`zeta3 = Σ_{m≥1} 1/m³`.

* `tendsto_ratio`: `bN n / aN n → ζ(3)` (`abs_bN_sub_le`), increasingly (`ratio_succ`), so
  **`apery_bounds`**: `0 < aN n·ζ(3) − bN n ≤ 12 / aN n`;
* `eventually_lcm_cube_le`: `lcm(1, …, n)³ ≤ 24ⁿ` for large `n` — the prime number theorem
  `ψ(x)/x → 1` (Mathlib's `Chebyshev.tendsto_psi_div_atTop`), `ψ(n) = log lcm(1, …, n)` and
  `e^{63/20} ≤ 24`;
* **`irrational_zeta3`**: if `ζ(3) = p/q`, then `2q·d_n³(aN n·ζ(3) − bN n)` is a positive integer
  (`isInt_aN`, `isInt_bN`) that is at most `24q·24ⁿ/25^(n−5) → 0` (`pow_le_aN`);
* `riemannZeta_three`: `riemannZeta 3 = zeta3`, so **`irrational_riemannZeta_three`**.
-/

namespace Azurite.Apery

open Finset Filter Topology

/-- `ζ(3) = Σ_{m≥1} 1/m³`. -/
noncomputable def zeta3 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3

theorem summable_zeta3 : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3 := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  refine h.congr fun m => ?_
  push_cast
  rfl

/-- The partial sums `H_n⁽³⁾`. -/
theorem cast_c_zero (n : ℕ) : ((c n 0 : ℚ) : ℝ) = ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3 := by
  unfold c
  simp

theorem tendsto_c_zero : Tendsto (fun n : ℕ => ((c n 0 : ℚ) : ℝ)) atTop (𝓝 zeta3) := by
  simp only [cast_c_zero]
  exact summable_zeta3.hasSum.tendsto_sum_nat

/-- The approximations `bN n / aN n`. -/
noncomputable def ratio (n : ℕ) : ℝ := ((bN n / aN n : ℚ) : ℝ)

theorem abs_ratio_sub_le (n : ℕ) : |ratio n - ((c n 0 : ℚ) : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  have h := abs_bN_sub_le n
  have ha := aN_pos n
  have hq : |bN n / aN n - c n 0| ≤ 1 / ((n : ℚ) + 1) := by
    have e : bN n / aN n - c n 0 = (bN n - c n 0 * aN n) / aN n := by
      field_simp
    rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |bN n - c n 0 * aN n| ≤ aN n / ((n : ℚ) + 1) := h
      _ = 1 / ((n : ℚ) + 1) * aN n := by ring
  have : ((|bN n / aN n - c n 0| : ℚ) : ℝ) ≤ ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) := by exact_mod_cast hq
  unfold ratio
  push_cast at this ⊢
  exact this

/-- **Apéry's approximations converge to `ζ(3)`.** -/
theorem tendsto_ratio : Tendsto ratio atTop (𝓝 zeta3) := by
  have h0 : Tendsto (fun n : ℕ => ratio n - ((c n 0 : ℚ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.norm_eq_abs]
    exact abs_ratio_sub_le n
  have := h0.add tendsto_c_zero
  simpa using this

theorem ratio_lt_succ (n : ℕ) : ratio n < ratio (n + 1) := by
  have h := ratio_succ n
  have hpos : (0 : ℚ) < 6 / (((n : ℚ) + 1) ^ 3 * aN n * aN (n + 1)) := by
    have := aN_pos n
    have := aN_pos (n + 1)
    positivity
  have : bN n / aN n < bN (n + 1) / aN (n + 1) := by linarith
  unfold ratio
  exact_mod_cast this

theorem strictMono_ratio : StrictMono ratio := strictMono_nat_of_lt_succ ratio_lt_succ

theorem ratio_lt_zeta3 (n : ℕ) : ratio n < zeta3 :=
  lt_of_lt_of_le (ratio_lt_succ n) (strictMono_ratio.monotone.ge_of_tendsto tendsto_ratio _)

/-- The increments of the approximations, summed. -/
theorem ratio_add_sub_le (n j : ℕ) :
    bN (n + j) / aN (n + j) - bN n / aN n
      ≤ 6 / aN n ^ 2 * (∑ m ∈ range (n + j), 1 / ((m : ℚ) + 1) ^ 3
        - ∑ m ∈ range n, 1 / ((m : ℚ) + 1) ^ 3) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ratio_succ (n + j)
    have ha := aN_pos n
    have hmono : ∀ i, aN n ≤ aN (n + i) := by
      intro i
      induction i with
      | zero => exact le_rfl
      | succ i ihi => exact ihi.trans (aN_mono (n + i))
    have h1 := hmono j
    have h2 := hmono (j + 1)
    have hstep : 6 / ((((n + j : ℕ) : ℚ) + 1) ^ 3 * aN (n + j) * aN (n + j + 1))
        ≤ 6 / aN n ^ 2 * (1 / (((n + j : ℕ) : ℚ) + 1) ^ 3) := by
      rw [div_mul_div_comm, mul_one]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hk : (0 : ℚ) < (((n + j : ℕ) : ℚ) + 1) ^ 3 := by positivity
      have : aN n ^ 2 ≤ aN (n + j) * aN (n + j + 1) := by
        rw [pow_two]
        exact mul_le_mul h1 h2 ha.le (ha.le.trans h1)
      calc aN n ^ 2 * (((n + j : ℕ) : ℚ) + 1) ^ 3
          ≤ aN (n + j) * aN (n + j + 1) * (((n + j : ℕ) : ℚ) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_right this hk.le
        _ = _ := by ring
    rw [show n + (j + 1) = n + j + 1 by ring, sum_range_succ]
    linarith

/-- **Apéry's linear forms are positive and small**: `0 < aN n·ζ(3) − bN n ≤ 12 / aN n`. -/
theorem apery_bounds (n : ℕ) :
    0 < (aN n : ℝ) * zeta3 - bN n ∧ (aN n : ℝ) * zeta3 - bN n ≤ 12 / (aN n : ℝ) := by
  have ha : (0 : ℝ) < aN n := by exact_mod_cast aN_pos n
  have hr : ratio n = (bN n : ℝ) / aN n := by unfold ratio; push_cast; rfl
  have hlt := ratio_lt_zeta3 n
  have hup : zeta3 - ratio n ≤ 12 / (aN n : ℝ) ^ 2 := by
    have hlim : Tendsto (fun j : ℕ => ratio (n + j) - ratio n) atTop (𝓝 (zeta3 - ratio n)) := by
      have h := tendsto_ratio.comp (tendsto_add_atTop_nat n)
      have h' : Tendsto (fun j : ℕ => ratio (n + j)) atTop (𝓝 zeta3) := by
        refine h.congr fun j => ?_
        simp [add_comm]
      exact h'.sub_const _
    refine le_of_tendsto' hlim fun j => ?_
    have hq := ratio_add_sub_le n j
    have h2 := sum_inv_cube_le_two (n + j)
    have h0 : (0 : ℚ) ≤ ∑ m ∈ range n, 1 / ((m : ℚ) + 1) ^ 3 :=
      sum_nonneg fun m _ => by positivity
    have haq := aN_pos n
    have hq' : bN (n + j) / aN (n + j) - bN n / aN n ≤ 12 / aN n ^ 2 := by
      refine hq.trans ?_
      have : (6 : ℚ) / aN n ^ 2 * (∑ m ∈ range (n + j), 1 / ((m : ℚ) + 1) ^ 3
          - ∑ m ∈ range n, 1 / ((m : ℚ) + 1) ^ 3) ≤ 6 / aN n ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ 6 / aN n ^ 2 * 2 := this
        _ = 12 / aN n ^ 2 := by ring
    have : ((bN (n + j) / aN (n + j) - bN n / aN n : ℚ) : ℝ) ≤ ((12 / aN n ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast hq'
    unfold ratio
    push_cast at this ⊢
    exact this
  rw [hr] at hlt hup
  constructor
  · rw [div_lt_iff₀ ha] at hlt
    linarith
  · have e : (aN n : ℝ) * zeta3 - bN n = (zeta3 - (bN n : ℝ) / aN n) * aN n := by
      field_simp
    rw [e]
    calc (zeta3 - (bN n : ℝ) / aN n) * aN n ≤ 12 / (aN n : ℝ) ^ 2 * aN n :=
          mul_le_mul_of_nonneg_right hup ha.le
      _ = 12 / (aN n : ℝ) := by
          field_simp

/-! ### The growth of `lcm(1, …, n)` -/

theorem exp_le_twenty_four : Real.exp (63 / 20) ≤ 24 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := 3 / 20) (by norm_num) (by norm_num)
  have e : Real.exp (63 / 20) = Real.exp 1 ^ 3 * Real.exp (3 / 20) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  rw [e]
  have h3 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 3
  calc Real.exp 1 ^ 3 * Real.exp (3 / 20) ≤ 2.7182818286 ^ 3 * (1 / (1 - 3 / 20)) :=
        mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ 24 := by norm_num

/-- **`lcm(1, …, n)³ ≤ 24ⁿ` for large `n`** (the prime number theorem). -/
theorem eventually_lcm_cube_le : ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ^ 3 ≤ 24 ^ n := by
  have hpnt := Chebyshev.tendsto_psi_div_atTop
  have hev : ∀ᶠ x : ℝ in atTop, Chebyshev.psi x / x < 21 / 20 :=
    hpnt.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 21 / 20))
  have hev' := tendsto_natCast_atTop_atTop.eventually hev
  filter_upwards [hev', eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn0', Chebyshev.psi_eq_log_lcmUpto] at hn
  have hd : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  calc (Nat.lcmUpto n : ℝ) ^ 3 = Real.exp (3 * Real.log (Nat.lcmUpto n)) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hd]
        norm_cast
    _ ≤ Real.exp ((n : ℝ) * (63 / 20)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (63 / 20) ^ n := by rw [Real.exp_natCast_mul]
    _ ≤ 24 ^ n := pow_le_pow_left₀ (Real.exp_pos _).le exp_le_twenty_four n

/-! ### The theorem -/

/-- **Apéry's theorem: `ζ(3)` is irrational.** -/
theorem irrational_zeta3 : Irrational zeta3 := by
  rintro ⟨q, hq⟩
  have hqd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  -- the integers
  have hint : ∀ n : ℕ, ∃ z : ℤ,
      (q.den : ℝ) * (2 * (Nat.lcmUpto n : ℝ) ^ 3 * ((aN n : ℝ) * zeta3 - bN n)) = z := by
    intro n
    obtain ⟨za, hza⟩ := isInt_aN n
    obtain ⟨zb, hzb⟩ := isInt_bN n
    refine ⟨2 * (Nat.lcmUpto n : ℤ) ^ 3 * za * q.num - q.den * zb, ?_⟩
    have hqq : (q.den : ℚ) * q = q.num := by
      have := Rat.mul_den_eq_num q
      rw [mul_comm]
      exact this
    have e : (q.den : ℚ) * (2 * (Nat.lcmUpto n : ℚ) ^ 3 * (aN n * q - bN n))
        = ((2 * (Nat.lcmUpto n : ℤ) ^ 3 * za * q.num - q.den * zb : ℤ) : ℚ) := by
      push_cast
      rw [← hza, ← hzb]
      linear_combination (2 * (Nat.lcmUpto n : ℚ) ^ 3 * aN n) * hqq
    have e' := congrArg (Rat.cast : ℚ → ℝ) e
    push_cast at e'
    rw [← hq]
    push_cast
    exact e'
  -- the upper bound
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (q.den : ℝ) * (2 * (Nat.lcmUpto (n + 5) : ℝ) ^ 3
        * ((aN (n + 5) : ℝ) * zeta3 - bN (n + 5))) < 1 := by
    have hgeo : Tendsto (fun n : ℕ => (q.den : ℝ) * 24 * 24 ^ 5 * ((24 : ℝ) / 25) ^ n) atTop
        (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25)
        (by norm_num : (24 : ℝ) / 25 < 1)).const_mul ((q.den : ℝ) * 24 * 24 ^ 5)
      simpa using this
    have hlcm := (tendsto_add_atTop_nat 5).eventually eventually_lcm_cube_le
    filter_upwards [hgeo.eventually (gt_mem_nhds one_pos), hlcm] with n hn hl
    obtain ⟨hpos, hle⟩ := apery_bounds (n + 5)
    have ha25 : (25 : ℝ) ^ n ≤ aN (n + 5) := by exact_mod_cast pow_le_aN n
    have ha : (0 : ℝ) < aN (n + 5) := by exact_mod_cast aN_pos (n + 5)
    have h25 : (0 : ℝ) < 25 ^ n := by positivity
    have hd0 : (0 : ℝ) ≤ (Nat.lcmUpto (n + 5) : ℝ) ^ 3 := by positivity
    calc (q.den : ℝ) * (2 * (Nat.lcmUpto (n + 5) : ℝ) ^ 3
          * ((aN (n + 5) : ℝ) * zeta3 - bN (n + 5)))
        ≤ (q.den : ℝ) * (2 * (24 : ℝ) ^ (n + 5) * (12 / (25 : ℝ) ^ n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hqd.le
          refine mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
            (hle.trans (div_le_div_of_nonneg_left (by norm_num) h25 ha25)) hpos.le
            (by positivity)
      _ = (q.den : ℝ) * 24 * 24 ^ 5 * ((24 : ℝ) / 25) ^ n := by
          rw [div_pow, pow_add]
          field_simp
          ring
      _ < 1 := hn
  obtain ⟨n, hn⟩ := hsmall.exists
  obtain ⟨z, hz⟩ := hint (n + 5)
  obtain ⟨hpos, -⟩ := apery_bounds (n + 5)
  have hd : (0 : ℝ) < (Nat.lcmUpto (n + 5) : ℝ) ^ 3 := by
    have : (0 : ℝ) < Nat.lcmUpto (n + 5) := by exact_mod_cast Nat.lcmUpto_pos (n + 5)
    positivity
  have hzpos : (0 : ℝ) < z := by
    rw [← hz]
    positivity
  have hz1 : (1 : ℝ) ≤ z := by
    have : (0 : ℤ) < z := by exact_mod_cast hzpos
    exact_mod_cast this
  rw [hz] at hn
  linarith

/-- `riemannZeta 3` is the real number `ζ(3)`. -/
theorem riemannZeta_three : riemannZeta 3 = (zeta3 : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have hs : Summable fun n : ℕ => 1 / (n : ℂ) ^ 3 := by
    have := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    have h' := Complex.ofRealCLM.summable this
    refine h'.congr fun n => ?_
    simp
  have e : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [e, h, hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_add]
  unfold zeta3
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  push_cast
  rfl

/-- **`ζ(3)` is irrational** (in terms of Mathlib's `riemannZeta`). -/
theorem irrational_riemannZeta_three :
    ∃ x : ℝ, riemannZeta 3 = (x : ℂ) ∧ Irrational x :=
  ⟨zeta3, riemannZeta_three, irrational_zeta3⟩

end Azurite.Apery
