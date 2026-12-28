/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# The constants of Liouville, Champernowne, and Copeland and Erdős

For a base `b ≥ 2`:

* `liouvilleReal b = Σ_{n ≥ 1} b^(−n!)`, with a digit `1` at the factorial positions and `0` elsewhere;
* `concatReal b a = 0.a₀a₁a₂…`, the digits of the positive integers `a₀, a₁, …` in base `b` one after the other;
  `champernowneReal b` for `1, 2, 3, …` and `copelandErdosReal b` for the primes.

**Truncations.**  `concatReal_bounds`: after `k` words, which are the digits of the integer `concatNum b a k`, the rest is in `(0, 1]` units of
the last digit.  `liouvilleReal_bounds`: after `n!` digits, the rest is at most `2 b^(−(n+1)!)`.

`champernowneReal_near`: in a large base, Champernowne's constant is extremely close to `Σ_{n ≥ 1} n b^(−n) = b/(b − 1)²`, since the numbers below `b`
have one digit.  This is a short binary number for `b = 2^k + 1`.

**Irrationality.**  `irrational_of_small_fract`: a real number `x` is irrational if there are integers with `0 < x bᵉ − M < ε` for every `ε > 0`.
A concatenation has this property if some words contain long blocks `0…0` or `0…01` (`irrational_concatReal`): `bʲ` for Champernowne's constant, and
the primes `≡ 1 (mod bʲ)` for that of Copeland and Erdős.  (Their normality is not needed.)  Liouville's constant is transcendental by Mathlib's
theorem.
-/

namespace Azurite

/-- `x` is irrational if `x bᵉ` can be arbitrarily little above an integer. -/
theorem irrational_of_small_fract {x : ℝ} {b : ℕ} (h : ∀ ε : ℝ, 0 < ε → ∃ (e : ℕ) (M : ℤ), 0 < x * b ^ e - M ∧ x * b ^ e - M < ε) :
    Irrational x := by
  rintro ⟨q, rfl⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  obtain ⟨e, M, h1, h2⟩ := h (1 / q.den) (by positivity)
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have e1 : ((q : ℝ) * b ^ e - M) * q.den = ((q.num * b ^ e - M * q.den : ℤ) : ℝ) := by
    push_cast; rw [← hq]; ring
  have h3 : (0 : ℝ) < ((q.num * b ^ e - M * q.den : ℤ) : ℝ) := by rw [← e1]; positivity
  have h4 : ((q.num * b ^ e - M * q.den : ℤ) : ℝ) < 1 := by
    rw [← e1]; rwa [lt_div_iff₀ hd] at h2
  have h5 : 0 < q.num * (b : ℤ) ^ e - M * q.den := by exact_mod_cast h3
  have h6 : q.num * (b : ℤ) ^ e - M * q.den < 1 := by exact_mod_cast h4
  omega

/-! ### Concatenations -/

/-- The number of digits of `m > 0` in base `b`. -/
def digitLen (b m : ℕ) : ℕ := Nat.log b m + 1

/-- The number of digits of the first `k` words. -/
def concatExp (b : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => concatExp b a k + digitLen b (a k)

/-- The integer with the digits of the first `k` words. -/
def concatNum (b : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => concatNum b a k * b ^ digitLen b (a k) + a k

/-- `0.a₀a₁a₂…` in base `b`. -/
noncomputable def concatReal (b : ℕ) (a : ℕ → ℕ) : ℝ := ∑' i, (a i : ℝ) / (b : ℝ) ^ concatExp b a (i + 1)

section

variable {b : ℕ} {a : ℕ → ℕ}

theorem le_concatExp (b : ℕ) (a : ℕ → ℕ) (k : ℕ) : k ≤ concatExp b a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => unfold concatExp digitLen; omega

variable (hb : 2 ≤ b)

include hb

theorem concat_sum (k : ℕ) : ∑ i ∈ Finset.range k, (a i : ℝ) / (b : ℝ) ^ concatExp b a (i + 1)
    = (concatNum b a k : ℝ) / (b : ℝ) ^ concatExp b a k := by
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  induction k with
  | zero => simp [concatNum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, concatNum, concatExp, pow_add]
    push_cast
    field_simp

/-- The words after the `k`-th one contribute less than one unit. -/
theorem concat_tail (k n : ℕ) : ∑ i ∈ Finset.range n, (a (i + k) : ℝ) / (b : ℝ) ^ concatExp b a (i + k + 1)
    ≤ 1 / (b : ℝ) ^ concatExp b a k - 1 / (b : ℝ) ^ concatExp b a (n + k) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : a (n + k) + 1 ≤ b ^ digitLen b (a (n + k)) := Nat.lt_pow_succ_log_self (by omega) _
    have h2 : ((a (n + k) : ℝ) + 1) ≤ (b : ℝ) ^ digitLen b (a (n + k)) := by exact_mod_cast h1
    have h3 : (a (n + k) : ℝ) / (b : ℝ) ^ concatExp b a (n + k + 1)
        ≤ 1 / (b : ℝ) ^ concatExp b a (n + k) - 1 / (b : ℝ) ^ concatExp b a (n + k + 1) := by
      rw [concatExp, pow_add, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (0 : ℝ) < (b : ℝ) ^ concatExp b a (n + k) := by positivity
      have h5 : (0 : ℝ) < (b : ℝ) ^ digitLen b (a (n + k)) := by positivity
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (b : ℝ) ^ concatExp b a (n + k) * ((b : ℝ) ^ concatExp b a (n + k)
        * (b : ℝ) ^ digitLen b (a (n + k))) by positivity)
      linarith
    rw [show n + 1 + k = n + k + 1 by ring]
    linarith

theorem summable_concat : Summable fun i => (a i : ℝ) / (b : ℝ) ^ concatExp b a (i + 1) := by
  refine summable_of_sum_range_le (c := 1) (fun i => by positivity) fun n => ?_
  have := concat_tail (a := a) hb 0 n
  simp only [add_zero] at this
  refine this.trans ?_
  have h2 : (0 : ℝ) ≤ 1 / (b : ℝ) ^ concatExp b a n := by positivity
  have h3 : (1 : ℝ) / (b : ℝ) ^ concatExp b a 0 = 1 := by simp [concatExp]
  linarith

/-- **The truncations.** -/
theorem concatReal_bounds (ha : ∀ i, 0 < a i) (k : ℕ) : (concatNum b a k : ℝ) / (b : ℝ) ^ concatExp b a k < concatReal b a ∧
    concatReal b a ≤ ((concatNum b a k : ℝ) + 1) / (b : ℝ) ^ concatExp b a k := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hs := summable_concat (a := a) hb
  have e := hs.sum_add_tsum_nat_add k
  have hs' := (summable_nat_add_iff k).mpr hs
  rw [concat_sum hb] at e
  have h1 : 0 < ∑' i, (a (i + k) : ℝ) / (b : ℝ) ^ concatExp b a (i + k + 1) := by
    refine hs'.tsum_pos (fun i => by positivity) 0 ?_
    have : (0 : ℝ) < a (0 + k) := by exact_mod_cast ha _
    positivity
  have h2 : ∑' i, (a (i + k) : ℝ) / (b : ℝ) ^ concatExp b a (i + k + 1) ≤ 1 / (b : ℝ) ^ concatExp b a k := by
    refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun n => (concat_tail hb k n).trans ?_
    have : (0 : ℝ) ≤ 1 / (b : ℝ) ^ concatExp b a (n + k) := by positivity
    linarith
  unfold concatReal
  rw [add_div]
  constructor <;> linarith

/-- A concatenation is irrational if there are words `c bʲ + r` with `c > 0`, `r ≤ 1` for every `j`. -/
theorem irrational_concatReal (ha : ∀ i, 0 < a i) (h : ∀ j : ℕ, ∃ k c r : ℕ, a k = c * b ^ j + r ∧ 0 < c ∧ r ≤ 1) :
    Irrational (concatReal b a) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  refine irrational_of_small_fract (b := b) fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, c, r, hk, hc, hr⟩ := h j
  -- the word has at least `j` digits
  have hl : j ≤ digitLen b (a k) := by
    refine (Nat.le_log_of_pow_le (by omega) ?_).trans (Nat.le_succ _)
    rw [hk]
    exact (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨h1, h2⟩ := concatReal_bounds hb ha (k + 1)
  set x := concatReal b a
  have e1 : (b : ℝ) ^ concatExp b a (k + 1) = (b : ℝ) ^ (concatExp b a k + l) * (b : ℝ) ^ j := by
    rw [concatExp, hl, ← pow_add]; congr 1; omega
  have e2 : (concatNum b a (k + 1) : ℝ) = ((concatNum b a k * b ^ l + c : ℕ) : ℝ) * (b : ℝ) ^ j + r := by
    rw [concatNum, hl]
    push_cast
    rw [show (a k : ℝ) = c * (b : ℝ) ^ j + r by exact_mod_cast hk]
    ring
  have hP : (0 : ℝ) < (b : ℝ) ^ (concatExp b a k + l) := by positivity
  have hJ : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  rw [div_lt_iff₀ (by positivity), e1, e2] at h1
  rw [le_div_iff₀ (by positivity), e1, e2] at h2
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hj2 : 1 / (b : ℝ) ^ j < ε / 2 := by
    refine lt_of_le_of_lt ?_ hj
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast hb)) _
  refine ⟨concatExp b a k + l, ((concatNum b a k * b ^ l + c : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast]
    refine pos_of_mul_pos_left (b := (b : ℝ) ^ j) ?_ hJ.le
    linarith
  · rw [Int.cast_natCast]
    rw [div_lt_iff₀ hJ] at hj2
    refine lt_of_mul_lt_mul_right (a := (b : ℝ) ^ j) ?_ hJ.le
    linarith

end

/-- **Champernowne's constant** `0.123456789101112…` in base `b`. -/
noncomputable def champernowneReal (b : ℕ) : ℝ := concatReal b fun i => i + 1

/-- **The Copeland–Erdős constant** `0.235711131719…` in base `b`. -/
noncomputable def copelandErdosReal (b : ℕ) : ℝ := concatReal b (Nat.nth Nat.Prime)

theorem irrational_champernowneReal {b : ℕ} (hb : 2 ≤ b) : Irrational (champernowneReal b) :=
  irrational_concatReal hb (fun _ => Nat.succ_pos _) fun j =>
    ⟨b ^ j - 1, 1, 0, by have := Nat.one_le_pow j b (by omega); omega, one_pos, zero_le_one⟩

/-- While all words have one digit. -/
theorem champernowne_one_digit {b : ℕ} (k : ℕ) (hk : k + 1 ≤ b) : concatExp b (fun i => i + 1) k = k ∧
    (concatNum b (fun i => i + 1) k : ℤ) * (b - 1) ^ 2 = b ^ (k + 1) - (k + 1) * (b - 1) - 1 := by
  induction k with
  | zero => exact ⟨rfl, by simp [concatNum]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hl : digitLen b (k + 1) = 1 := by unfold digitLen; rw [Nat.log_of_lt (by omega)]
    rw [concatExp, concatNum, hl, h1, pow_one]
    refine ⟨rfl, ?_⟩
    push_cast
    linear_combination (b : ℤ) * h2

/-- **Champernowne's constant is next to `b/(b − 1)²`.** -/
theorem champernowneReal_near {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ^ 2 - 3 / (b : ℝ) ^ (b - 1) < champernowneReal b ∧
      champernowneReal b ≤ (b : ℝ) / ((b : ℝ) - 1) ^ 2 - 1 / (b : ℝ) ^ b := by
  obtain ⟨h1, h2⟩ := champernowne_one_digit (b := b) (b - 1) (by omega)
  obtain ⟨h3, h4⟩ := concatReal_bounds hb (a := fun i => i + 1) (fun _ => Nat.succ_pos _) (b - 1)
  rw [h1] at h3 h4
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hc : (0 : ℝ) < ((b : ℝ) - 1) ^ 2 := by have : (0 : ℝ) < b - 1 := by linarith
                                              positivity
  set P := (b : ℝ) ^ (b - 1) with hP
  have hP0 : 0 < P := by positivity
  have hPb : (b : ℝ) ^ b = P * b := by rw [hP, ← pow_succ]; congr 1; omega
  set N := (concatNum b (fun i => i + 1) (b - 1) : ℝ) with hN
  have e : N * ((b : ℝ) - 1) ^ 2 = P * b - b * (b - 1) - 1 := by
    have h5 := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at h5
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b), hPb] at h5
    linarith
  -- `b/(b − 1)²` is `(N + 1 + b/(b − 1)²)/P`
  have e2 : (b : ℝ) / ((b : ℝ) - 1) ^ 2 = (N + 1 + b / ((b : ℝ) - 1) ^ 2) / P := by
    have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [eq_div_iff hP0.ne']
    field_simp
    linear_combination -e
  have h6 : (b : ℝ) / ((b : ℝ) - 1) ^ 2 ≤ 2 := by rw [div_le_iff₀ hc]; nlinarith
  have h7 : 1 / (b : ℝ) ≤ (b : ℝ) / ((b : ℝ) - 1) ^ 2 := by rw [div_le_div_iff₀ (by linarith) hc]; nlinarith
  have h8 : 1 / (b : ℝ) ^ b = 1 / (b : ℝ) / P := by rw [hPb, div_div, mul_comm]
  unfold champernowneReal
  rw [h8]
  constructor
  · refine lt_of_le_of_lt ?_ h3
    rw [e2, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  · refine h4.trans ?_
    rw [e2, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le

theorem irrational_copelandErdosReal {b : ℕ} (hb : 2 ≤ b) : Irrational (copelandErdosReal b) := by
  refine irrational_concatReal hb (fun i => (Nat.prime_nth_prime i).pos) fun j => ?_
  have h0 : b ^ j ≠ 0 := pow_ne_zero _ (by omega)
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_gt_modEq_one (b ^ j) h0
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp h2.symm
  have hp1 := hp.one_lt
  refine ⟨Nat.count Nat.Prime p, c, 1, ?_, ?_, le_rfl⟩
  · rw [Nat.nth_count hp, mul_comm]; omega
  · rcases Nat.eq_zero_or_pos c with rfl | h
    · rw [mul_zero] at hc; omega
    · exact h

/-! ### Liouville's constant -/

open Nat (factorial)

/-- **Liouville's constant** `Σ_{n ≥ 1} b^(−n!)` in base `b`. -/
noncomputable def liouvilleReal (b : ℕ) : ℝ := ∑' n : ℕ, 1 / (b : ℝ) ^ (n + 1).factorial

/-- The integer with the first `n!` digits. -/
def liouvilleNum (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => liouvilleNum b n * b ^ ((n + 1).factorial - n.factorial) + 1

section

variable {b : ℕ} (hb : 2 ≤ b)

include hb

/-- Mathlib's number also has the term for `n = 0`. -/
theorem liouvilleReal_eq : liouvilleReal b = liouvilleNumber b - 1 / b := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h := (LiouvilleNumber.summable hb1).tsum_eq_zero_add
  unfold liouvilleReal liouvilleNumber
  rw [h, Nat.factorial_zero, pow_one]
  ring

theorem transcendental_liouvilleReal : Transcendental ℚ (liouvilleReal b) := fun h => by
  have h1 := transcendental_liouvilleNumber hb
  refine h1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ?_)
  have h2 : IsAlgebraic ℚ ((1 / b : ℚ) : ℝ) := isAlgebraic_algebraMap (1 / b : ℚ)
  have := h.add h2
  rw [liouvilleReal_eq hb] at this
  push_cast at this
  rwa [sub_add_cancel] at this

theorem irrational_liouvilleReal : Irrational (liouvilleReal b) := (transcendental_liouvilleReal hb).irrational

theorem liouville_sum (n : ℕ) : LiouvilleNumber.partialSum b n - 1 / b = (liouvilleNum b n : ℝ) / (b : ℝ) ^ n.factorial := by
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  induction n with
  | zero => simp [LiouvilleNumber.partialSum, liouvilleNum]
  | succ n ih =>
    rw [LiouvilleNumber.partialSum_succ, add_sub_right_comm, ih, liouvilleNum]
    have hf : n.factorial ≤ (n + 1).factorial := Nat.factorial_le (Nat.le_succ n)
    have e : (b : ℝ) ^ (n + 1).factorial = (b : ℝ) ^ ((n + 1).factorial - n.factorial) * (b : ℝ) ^ n.factorial := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    push_cast
    field_simp

/-- **The truncations.** -/
theorem liouvilleReal_bounds (n : ℕ) : (liouvilleNum b n : ℝ) / (b : ℝ) ^ n.factorial < liouvilleReal b ∧
    liouvilleReal b ≤ (liouvilleNum b n : ℝ) / (b : ℝ) ^ n.factorial + 2 / (b : ℝ) ^ (n + 1).factorial := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have h1 := LiouvilleNumber.partialSum_add_remainder hb1 n
  have h2 := LiouvilleNumber.remainder_pos hb1 n
  have h3 := LiouvilleNumber.remainder_lt' n hb1
  have h4 : (1 - 1 / (b : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by rw [sub_pos, div_lt_one (by linarith)]; exact hb1) two_pos]
    have : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hb2
    norm_num at this ⊢
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 / (b : ℝ) ^ (n + 1).factorial by positivity)
  rw [← liouville_sum hb n, liouvilleReal_eq hb]
  rw [show 2 / (b : ℝ) ^ (n + 1).factorial = 2 * (1 / (b : ℝ) ^ (n + 1).factorial) by ring]
  constructor <;> linarith

end

end Azurite
