/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformBits

@[expose] public section

/-!
# The striped distribution on `n`-bit numbers

`stripedBits n m` is the distribution of Malachite's `striped_random_unsigned_bit_chunks` with
chunk size `n` and mean run length `m > 1`: the bits are produced from the most significant one
down; the first is `0` or `1` with probability `1/2`, and each later bit differs from the one
before it with probability `1/m`. So a number `x < 2^n` whose `n`-bit representation has `k`
transitions (adjacent unequal bits) has probability

  `P(x) = (1/2) (1/m)^k (1 − 1/m)^(n − 1 − k)` (`weight_eq_transitions`).

`stripedWeight m n x` is this probability, defined by the generator's recursion: appending a low
bit multiplies the weight by `1 − 1/m` if it repeats the previous bit and by `1/m` if not. With
`X` the identity (as a real) and `β = 1 − 2/m` the correlation of adjacent bits (`stripedCorr`):

* `P(x) = P(2^n − 1 − x)` (`weight_compl`): the distribution is symmetric about `(2^n − 1)/2`;
* `P(0) = P(2^n − 1) = (1/2)(1 − 1/m)^(n−1)` (`weight_at_zero`, `weight_at_ones`) and
  `P(⌊2^n/3⌋) = P(⌊2^(n+1)/3⌋) = (1/2)(1/m)^(n−1)` (`weight_alternating`);
* `m = 2` gives the uniform distribution `uniformBits n` (`eq_uniformBits`);
* the modes are `0` and `2^n − 1` for `m > 2` (`isMode_iff_of_two_lt`, with probability
  `(1/2)(1 − 1/m)^(n−1)`), and the alternating numbers `⌊2^n/3⌋` and `⌊2^(n+1)/3⌋` for `m < 2`
  (`isMode_iff_of_lt_two`, with probability `(1/2)(1/m)^(n−1)`);
* the medians are exactly the reals in `[2^(n−1) − 1, 2^(n−1)]` (`isMedian_iff`);
* the mean is `(2^n − 1)/2` (`mean_eq`), and the third central moment and the skewness are `0`
  (`centralMoment_three_eq`, `skewness_eq`);
* with `c = 2X − (2^n − 1)` and `Y = ±c` (the sign of the low bit), `Y` satisfies
  `Y ↦ 1 ± 2Y` when a bit is appended, so the moments `M_p(n) = E[Y^p]` obey the triangular
  recursion `M_p(n + 1) = ∑_j C(p, j) 2^j e_j M_j(n)`, `e_j = 1` for even `j` and `β` for odd `j`
  (`stripedMoment`, `expect_folded_pow`); the variance is `M_2(n)/4` (`variance_eq_moment`), the
  fourth central moment `M_4(n)/16` (`centralMoment_four_eq_moment`), and the excess kurtosis
  `M_4(n)/M_2(n)² − 3` (`excessKurtosis_eq_moment`). Their closed forms are in
  `Azurite.Probability.StripedMoments`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The probability of the `n`-bit number `x` under the striped distribution with mean run length
`m`: the first bit is fair, and each further (lower) bit repeats the one above it with
probability `1 − 1/m`. For `n = 0` the only value is `0`. -/
noncomputable def stripedWeight (m : ℝ) : ℕ → ℕ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | 1, x => if x < 2 then 1 / 2 else 0
  | n + 2, x =>
    stripedWeight m (n + 1) (x / 2) * (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m)

/-- The distribution of Malachite's `striped_random_unsigned_bit_chunks` with chunk size `n` and
mean run length `m`. -/
noncomputable def stripedBits (n : ℕ) (m : ℝ) : Measure ℤ :=
  ∑ x ∈ range (2 ^ n), ENNReal.ofReal (stripedWeight m n x) • Measure.dirac (x : ℤ)

/-- The correlation `β = 1 − 2/m` of adjacent bits (as signs `±1`). -/
noncomputable def stripedCorr (m : ℝ) : ℝ := 1 - 2 / m

/-- The moments `M_p(n) = E[Y^p]` of the folded centred value, by the triangular recursion
`M_p(n + 1) = ∑_{j ≤ p} C(p, j) 2^j e_j M_j(n)` with `e_j = 1` for even `j` and `β` for odd `j`. -/
noncomputable def stripedMoment (β : ℝ) : ℕ → ℕ → ℝ
  | 0, p => if p = 0 then 1 else 0
  | n + 1, p => ∑ j ∈ range (p + 1),
      (p.choose j : ℝ) * 2 ^ j * (if Even j then 1 else β) * stripedMoment β n j

namespace StripedBits

variable {m : ℝ} {n : ℕ}

/-! ### The weights -/

theorem weight_zero (x : ℕ) : stripedWeight m 0 x = if x = 0 then 1 else 0 := by
  rw [stripedWeight]

theorem weight_one (x : ℕ) : stripedWeight m 1 x = if x < 2 then 1 / 2 else 0 := by
  rw [stripedWeight]

theorem weight_add_two (n x : ℕ) :
    stripedWeight m (n + 2) x
      = stripedWeight m (n + 1) (x / 2) * (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) := by
  rw [stripedWeight]

theorem one_div_pos' (hm : 1 < m) : 0 < 1 / m := by
  have : 0 < m := by linarith
  positivity

theorem one_div_lt_one (hm : 1 < m) : 1 / m < 1 := by
  rw [div_lt_one (by linarith)]; exact hm

theorem weight_nonneg (hm : 1 < m) : ∀ n x, 0 ≤ stripedWeight m n x
  | 0, x => by rw [weight_zero]; split_ifs <;> norm_num
  | 1, x => by rw [weight_one]; split_ifs <;> norm_num
  | n + 2, x => by
    rw [weight_add_two]
    have h1 := one_div_pos' hm
    have h2 := one_div_lt_one hm
    exact mul_nonneg (weight_nonneg hm (n + 1) _) (by split_ifs <;> linarith)

/-- The weights vanish outside `[0, 2^n)`. -/
theorem weight_eq_zero : ∀ (n x : ℕ), 2 ^ n ≤ x → stripedWeight m n x = 0
  | 0, x, h => by rw [weight_zero, ite_eq_right (by simp at h; omega)]
  | 1, x, h => by rw [weight_one, ite_eq_right (by simp at h; omega)]
  | n + 2, x, h => by
    rw [weight_add_two, weight_eq_zero (n + 1) (x / 2) (by rw [pow_succ] at h; omega), zero_mul]

/-- The weights are positive on `[0, 2^n)`. -/
theorem weight_pos (hm : 1 < m) : ∀ (n x : ℕ), x < 2 ^ n → 0 < stripedWeight m n x
  | 0, x, h => by rw [weight_zero, ite_eq_left (by simp at h; omega)]; norm_num
  | 1, x, h => by rw [weight_one, ite_eq_left (by simp at h; omega)]; norm_num
  | n + 2, x, h => by
    rw [weight_add_two]
    have h1 := one_div_pos' hm
    have h2 := one_div_lt_one hm
    exact mul_pos (weight_pos hm (n + 1) (x / 2) (by rw [pow_succ] at h; omega))
      (by split_ifs <;> linarith)

/-- **Symmetry**: `P(2^n − 1 − x) = P(x)`. -/
theorem weight_compl : ∀ (n x : ℕ), x < 2 ^ n →
    stripedWeight m n (2 ^ n - 1 - x) = stripedWeight m n x
  | 0, x, h => by
    have : x = 0 := by simp at h; omega
    subst this; simp
  | 1, x, h => by
    rw [weight_one, weight_one, ite_eq_left (by simp at h; omega),
      ite_eq_left (by simp at h; omega)]
  | n + 2, x, h => by
    have hP : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have hQ : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have e1 : (2 ^ (n + 2) - 1 - x) / 2 = 2 ^ (n + 1) - 1 - x / 2 := by omega
    have e2 : (2 ^ (n + 2) - 1 - x) % 2 = 1 - x % 2 := by omega
    have e3 : (2 ^ (n + 1) - 1 - x / 2) % 2 = 1 - x / 2 % 2 := by omega
    have e4 : (1 - x % 2 = 1 - x / 2 % 2) ↔ (x % 2 = x / 2 % 2) := by omega
    rw [weight_add_two, weight_add_two, e1, e2, e3, weight_compl (n + 1) (x / 2) (by omega)]
    simp only [e4]

/-- For `m = 2` every `n`-bit number has probability `2^(−n)`. -/
theorem weight_two : ∀ (n x : ℕ), stripedWeight 2 n x = if x < 2 ^ n then (1 / 2) ^ n else 0
  | 0, x => by rw [weight_zero]; simp
  | 1, x => by rw [weight_one]; simp
  | n + 2, x => by
    have hf : (if x % 2 = x / 2 % 2 then (1 : ℝ) - 1 / 2 else 1 / 2) = 1 / 2 := by
      split_ifs <;> norm_num
    rw [weight_add_two, weight_two (n + 1), hf]
    by_cases hx : x < 2 ^ (n + 2)
    · rw [ite_eq_left hx, ite_eq_left (by rw [pow_succ] at hx; omega)]; ring
    · rw [ite_eq_right hx, ite_eq_right (by rw [pow_succ] at hx; omega), zero_mul]

/-! ### Transitions -/

/-- The number of transitions (adjacent unequal bits) among the low `n` bits of `x`. -/
def transitions (n x : ℕ) : ℕ := #{j ∈ range (n - 1) | x.testBit j ≠ x.testBit (j + 1)}

theorem transitions_le (n x : ℕ) : transitions n x ≤ n - 1 :=
  (card_filter_le _ _).trans (by simp)

theorem transitions_add_two (n x : ℕ) :
    transitions (n + 2) x = transitions (n + 1) (x / 2) + (if x % 2 = x / 2 % 2 then 0 else 1) := by
  unfold transitions
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, card_filter, card_filter,
    sum_range_succ']
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_succ, Nat.testBit_succ]
  · rw [show (0 : ℕ) + 1 = 1 from rfl,
      show x.testBit 1 = (x / 2).testBit 0 from Nat.testBit_succ x 0,
      Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (x / 2) with h2 | h2 <;> simp [h1, h2]

/-- **The point probabilities**: a number with `k` transitions has probability
`(1/2)(1/m)^k (1 − 1/m)^(n − 1 − k)`. -/
theorem weight_eq_transitions : ∀ (n x : ℕ), x < 2 ^ (n + 1) →
    stripedWeight m (n + 1) x
      = 1 / 2 * (1 / m) ^ transitions (n + 1) x * (1 - 1 / m) ^ (n - transitions (n + 1) x)
  | 0, x, h => by
    have ht : transitions 1 x = 0 := by simp [transitions]
    rw [weight_one, ite_eq_left (by simpa using h), ht]; simp
  | n + 1, x, h => by
    have hle := transitions_le (n + 1) (x / 2)
    rw [weight_add_two, weight_eq_transitions n (x / 2) (by rw [pow_succ] at h; omega),
      transitions_add_two]
    split_ifs
    · rw [add_zero, show n + 1 - transitions (n + 1) (x / 2)
        = n - transitions (n + 1) (x / 2) + 1 by omega, pow_succ]
      ring
    · rw [show n + 1 - (transitions (n + 1) (x / 2) + 1) = n - transitions (n + 1) (x / 2) by omega,
        pow_succ]
      ring

/-! ### Expectations -/

theorem sum_range_two_mul (g : ℕ → ℝ) : ∀ N : ℕ,
    ∑ x ∈ range (2 * N), g x = ∑ y ∈ range N, (g (2 * y) + g (2 * y + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_two_mul g N, sum_range_succ]
    ring

/-- **Appending a bit**: sums against the weights of `n + 2` bits reduce to `n + 1` bits; the new
low bit repeats the old one (`2y + y mod 2`) with weight `1 − 1/m` and flips it with weight
`1/m`. -/
theorem sum_step (n : ℕ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ x ∈ range (2 * N), stripedWeight m (n + 2) x * f x
      = ∑ y ∈ range N, stripedWeight m (n + 1) y
          * ((1 - 1 / m) * f (2 * y + y % 2) + 1 / m * f (2 * y + 1 - y % 2)) := by
  rw [sum_range_two_mul]
  refine sum_congr rfl fun y _ => ?_
  have h1 : 2 * y / 2 = y := by omega
  have h2 : (2 * y + 1) / 2 = y := by omega
  have h3 : 2 * y % 2 = 0 := by omega
  have h4 : (2 * y + 1) % 2 = 1 := by omega
  rw [weight_add_two, weight_add_two, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h]; simp only [↓reduceIte, add_zero, Nat.sub_zero]
    rw [ite_eq_right (by norm_num)]; ring
  · rw [h]; simp only [↓reduceIte, Nat.add_sub_cancel]
    rw [ite_eq_right (by norm_num)]; ring

/-- The expectation `∑_{x < 2^n} P(x) f(x)` of a function of the value. -/
noncomputable def expect (m : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (2 ^ n), stripedWeight m n x * f x

theorem expect_zero (f : ℕ → ℝ) : expect m 0 f = f 0 := by
  simp [expect, weight_zero]

theorem expect_one (f : ℕ → ℝ) : expect m 1 f = (f 0 + f 1) / 2 := by
  simp [expect, weight_one, sum_range_succ]; ring

theorem expect_add_two (n : ℕ) (f : ℕ → ℝ) :
    expect m (n + 2) f
      = expect m (n + 1) fun y =>
          (1 - 1 / m) * f (2 * y + y % 2) + 1 / m * f (2 * y + 1 - y % 2) := by
  unfold expect
  rw [show 2 ^ (n + 2) = 2 * 2 ^ (n + 1) by ring]
  exact sum_step n f _

/-- The probabilities sum to `1`. -/
theorem expect_const (c : ℝ) : ∀ n : ℕ, expect m n (fun _ => c) = c
  | 0 => expect_zero _
  | 1 => by rw [expect_one]; ring
  | n + 2 => by
    rw [expect_add_two, show (fun _ : ℕ => (1 - 1 / m) * c + 1 / m * c) = fun _ => c by
      funext; ring]
    exact expect_const c (n + 1)

instance (x : ℝ) (y : ℤ) : IsFiniteMeasure (ENNReal.ofReal x • Measure.dirac y) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

instance : IsFiniteMeasure (stripedBits n m) := by
  unfold stripedBits; infer_instance

/-- Integrals are expectations against the weights. -/
theorem integral_eq (hm : 1 < m) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedBits n m) = expect m n fun x => g x := by
  unfold stripedBits expect
  rw [integral_finsetSum_measure (fun x _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight_nonneg hm n x),
    smul_eq_mul]

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedBits n m) := by
  constructor
  rw [← ofReal_measureReal, ← integral_indicator_one MeasurableSet.univ, integral_eq hm]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [expect_const, ENNReal.ofReal_one]

/-- **The point probabilities** are the weights. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedBits n m).real {x} = if 0 ≤ x then stripedWeight m n x.toNat else 0 := by
  rw [← integral_indicator_one (measurableSet_singleton x), integral_eq hm]
  unfold expect
  beta_reduce
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have : ∀ y ∈ range (2 ^ n), stripedWeight m n y * ({x} : Set ℤ).indicator 1 (y : ℤ)
        = if y = x.toNat then stripedWeight m n y else 0 := by
      intro y _
      by_cases hy : (y : ℤ) = x
      · rw [Set.indicator_of_mem (by simp [hy]), ite_eq_left (by omega)]; simp
      · rw [Set.indicator_of_notMem (by simpa using hy), ite_eq_right (by omega), mul_zero]
    rw [sum_congr rfl this, sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [weight_eq_zero _ _ (by rw [mem_range] at h; omega)]
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun y _ => ?_
    rw [Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega), mul_zero]

/-- **`m = 2` is the uniform distribution** on `n`-bit numbers. -/
theorem eq_uniformBits (n : ℕ) : stripedBits n 2 = uniformBits n := by
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  have e : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  rw [UniformBits.measure_singleton, ← ofReal_measureReal, measureReal_singleton (by norm_num)]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, weight_two]
    by_cases h2 : x < 2 ^ n
    · rw [ite_eq_left (show 0 ≤ x ∧ x < 2 ^ n from ⟨hx, h2⟩),
        ite_eq_left (show x.toNat < 2 ^ n by omega), ENNReal.ofReal_pow (by norm_num), one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    · rw [ite_eq_right (show ¬(0 ≤ x ∧ x < 2 ^ n) by tauto),
        ite_eq_right (show ¬x.toNat < 2 ^ n by omega), ENNReal.ofReal_zero]
  · rw [ite_eq_right hx, ite_eq_right (show ¬(0 ≤ x ∧ x < 2 ^ n) by tauto), ENNReal.ofReal_zero]

/-! ### Modes -/

theorem isMode_iff_real (x : ℤ) :
    IsMode (stripedBits n m) x
      ↔ ∀ y, (stripedBits n m).real {y} ≤ (stripedBits n m).real {x} := by
  unfold IsMode
  refine forall_congr' fun y => ?_
  rw [← ofReal_measureReal (μ := stripedBits n m) (s := {y}),
    ← ofReal_measureReal (μ := stripedBits n m) (s := {x}),
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- If `V` is the largest weight, the modes are the points of weight `V`. -/
theorem isMode_iff_weight (hm : 1 < m) {V : ℝ} (hV : 0 < V)
    (hle : ∀ k, stripedWeight m n k ≤ V) {k₀ : ℕ} (hk₀ : stripedWeight m n k₀ = V) (x : ℤ) :
    IsMode (stripedBits n m) x ↔ 0 ≤ x ∧ stripedWeight m n x.toNat = V := by
  rw [isMode_iff_real]
  constructor
  · intro h
    have h0 := h (k₀ : ℤ)
    rw [measureReal_singleton hm, measureReal_singleton hm,
      ite_eq_left (Int.natCast_nonneg k₀), Int.toNat_natCast, hk₀] at h0
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx] at h0; exact ⟨hx, le_antisymm (hle _) h0⟩
    · rw [ite_eq_right hx] at h0; linarith
  · rintro ⟨hx, hv⟩ y
    rw [measureReal_singleton hm, measureReal_singleton hm, ite_eq_left hx, hv]
    split_ifs
    · exact hle _
    · exact hV.le

/-- A product of two bounded nonnegative factors attains the product of the bounds exactly when
both factors attain theirs. -/
theorem mul_eq_mul_iff_of_le {a A f F : ℝ} (ha : 0 ≤ a) (hf : 0 < f) (haA : a ≤ A) (hfF : f ≤ F)
    (hA : 0 < A) : a * f = A * F ↔ a = A ∧ f = F := by
  constructor
  · intro h
    by_contra hne
    rcases not_and_or.mp hne with h1 | h1
    · have : a < A := lt_of_le_of_ne haA h1
      nlinarith
    · have : f < F := lt_of_le_of_ne hfF h1
      nlinarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- For `m > 2` the largest probability is `(1/2)(1 − 1/m)^(n−1)`, attained exactly at `0` and
`2^n − 1`. -/
theorem weight_max_long (hm : 2 < m) : ∀ (n x : ℕ),
    stripedWeight m (n + 1) x ≤ 1 / 2 * (1 - 1 / m) ^ n ∧
      (stripedWeight m (n + 1) x = 1 / 2 * (1 - 1 / m) ^ n ↔ x = 0 ∨ x = 2 ^ (n + 1) - 1)
  | 0, x => by
    rw [weight_one]
    by_cases hx : x < 2
    · rw [ite_eq_left hx]; simp; omega
    · rw [ite_eq_right hx]; simp; omega
  | n + 1, x => by
    have hm1 : 1 < m := by linarith
    have h1 := one_div_pos' hm1
    have hlt : 1 / m < 1 - 1 / m := by
      have : 1 / m < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hm
      linarith
    have hF : 0 < 1 - 1 / m := by linarith
    have hA : 0 < 1 / 2 * (1 - 1 / m) ^ n := by positivity
    obtain ⟨ih1, ih2⟩ := weight_max_long hm n (x / 2)
    have hf0 : 0 < (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) := by split_ifs <;> linarith
    have hfF : (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) ≤ 1 - 1 / m := by
      split_ifs <;> linarith
    have hfeq : (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) = 1 - 1 / m
        ↔ x % 2 = x / 2 % 2 := by
      split_ifs with h
      · simp [h]
      · constructor
        · intro h'; linarith
        · intro h'; exact absurd h' h
    rw [weight_add_two, pow_succ, ← mul_assoc]
    refine ⟨mul_le_mul ih1 hfF hf0.le hA.le, ?_⟩
    rw [mul_eq_mul_iff_of_le (weight_nonneg hm1 _ _) hf0 ih1 hfF hA, ih2, hfeq]
    have hP : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    have hQ : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have : 0 < 2 ^ n := by positivity
    omega

/-- For `k ≥ 1`, `2^k = 3q + r` with `r = 2` and `q` even, or `r = 1` and `q` odd. -/
theorem two_pow_mod_three : ∀ k : ℕ, (2 ^ (k + 1) % 3 = 2 ∧ 2 ^ (k + 1) / 3 % 2 = 0)
    ∨ (2 ^ (k + 1) % 3 = 1 ∧ 2 ^ (k + 1) / 3 % 2 = 1)
  | 0 => by norm_num
  | k + 1 => by
    have ih := two_pow_mod_three k
    have hP : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

/-- For `1 < m < 2` the largest probability is `(1/2)(1/m)^(n−1)`, attained exactly at the
alternating numbers `⌊2^n/3⌋` and `⌊2^(n+1)/3⌋`. -/
theorem weight_max_short (hm1 : 1 < m) (hm2 : m < 2) : ∀ (n x : ℕ),
    stripedWeight m (n + 1) x ≤ 1 / 2 * (1 / m) ^ n ∧
      (stripedWeight m (n + 1) x = 1 / 2 * (1 / m) ^ n
        ↔ x = 2 ^ (n + 1) / 3 ∨ x = 2 ^ (n + 2) / 3)
  | 0, x => by
    rw [weight_one]
    by_cases hx : x < 2
    · rw [ite_eq_left hx]; simp; omega
    · rw [ite_eq_right hx]; simp; omega
  | n + 1, x => by
    have h1 := one_div_pos' hm1
    have hlt : 1 - 1 / m < 1 / m := by
      have : 1 / 2 < 1 / m := one_div_lt_one_div_of_lt (by linarith) hm2
      linarith
    have hF : 0 < 1 - 1 / m := by have := one_div_lt_one hm1; linarith
    have hA : 0 < 1 / 2 * (1 / m) ^ n := by positivity
    obtain ⟨ih1, ih2⟩ := weight_max_short hm1 hm2 n (x / 2)
    have hf0 : 0 < (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) := by split_ifs <;> linarith
    have hfF : (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) ≤ 1 / m := by
      split_ifs <;> linarith
    have hfeq : (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m) = 1 / m
        ↔ x % 2 ≠ x / 2 % 2 := by
      split_ifs with h
      · constructor
        · intro h'; linarith
        · intro h'; exact absurd h h'
      · simp [h]
    rw [weight_add_two, pow_succ, ← mul_assoc]
    refine ⟨mul_le_mul ih1 hfF hf0.le hA.le, ?_⟩
    rw [mul_eq_mul_iff_of_le (weight_nonneg hm1 _ _) hf0 ih1 hfF hA, ih2, hfeq]
    have h3 := two_pow_mod_three n
    have hP : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have hQ : 2 ^ (n + 1 + 2) = 4 * 2 ^ (n + 1) := by ring
    omega

/-- `P(0) = (1/2)(1 − 1/m)^(n−1)`, for every `m`. -/
theorem weight_at_zero : ∀ n : ℕ, stripedWeight m (n + 1) 0 = 1 / 2 * (1 - 1 / m) ^ n
  | 0 => by simp [weight_one]
  | n + 1 => by
    rw [weight_add_two]
    simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte]
    rw [weight_at_zero n, pow_succ, mul_assoc]

/-- `P(2^n − 1) = (1/2)(1 − 1/m)^(n−1)`, for every `m`. -/
theorem weight_at_ones (n : ℕ) :
    stripedWeight m (n + 1) (2 ^ (n + 1) - 1) = 1 / 2 * (1 - 1 / m) ^ n := by
  have h := weight_compl (m := m) (n + 1) 0 (by positivity)
  rw [Nat.sub_zero] at h
  rw [h, weight_at_zero]

/-- `P(⌊2^n/3⌋) = P(⌊2^(n+1)/3⌋) = (1/2)(1/m)^(n−1)`, for every `m`: the alternating numbers. -/
theorem weight_alternating : ∀ (n x : ℕ), x = 2 ^ (n + 1) / 3 ∨ x = 2 ^ (n + 2) / 3 →
    stripedWeight m (n + 1) x = 1 / 2 * (1 / m) ^ n
  | 0, x, h => by
    have hx : x < 2 := by norm_num at h; omega
    rw [weight_one, ite_eq_left hx]; simp
  | n + 1, x, h => by
    have h3 := two_pow_mod_three n
    have hP : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have hQ : 2 ^ (n + 1 + 2) = 4 * 2 ^ (n + 1) := by ring
    have hx : (x / 2 = 2 ^ (n + 1) / 3 ∨ x / 2 = 2 ^ (n + 2) / 3) ∧ x % 2 ≠ x / 2 % 2 := by omega
    rw [weight_add_two, weight_alternating n (x / 2) hx.1, ite_eq_right hx.2, pow_succ,
      mul_assoc]

/-- **The modes for `m > 2`** are `0` and `2^n − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hn : 1 ≤ n) (x : ℤ) :
    IsMode (stripedBits n m) x ↔ x = 0 ∨ x = 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 < m := by linarith
  have hF : 0 < 1 - 1 / m := by have := one_div_lt_one hm1; linarith
  rw [isMode_iff_weight hm1 (by positivity : (0 : ℝ) < 1 / 2 * (1 - 1 / m) ^ k)
    (fun j => (weight_max_long hm k j).1) ((weight_max_long hm k 0).2.mpr (Or.inl rfl)),
    (weight_max_long hm k _).2]
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) := by push_cast; rfl
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

/-- **The modes for `1 < m < 2`** are the alternating numbers `⌊2^n/3⌋` and `⌊2^(n+1)/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hn : 1 ≤ n) (x : ℤ) :
    IsMode (stripedBits n m) x ↔ x = 2 ^ n / 3 ∨ x = 2 ^ (n + 1) / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := one_div_pos' hm1
  rw [isMode_iff_weight hm1 (by positivity : (0 : ℝ) < 1 / 2 * (1 / m) ^ k)
    (fun j => (weight_max_short hm1 hm2 k j).1)
    ((weight_max_short hm1 hm2 k _).2.mpr (Or.inl rfl)), (weight_max_short hm1 hm2 k _).2]
  have e0 : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) := by push_cast; rfl
  have e' : ((2 ^ (k + 2) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1 + 1) := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (n : ℕ) (x : ℤ) :
    IsMode (stripedBits n 2) x ↔ 0 ≤ x ∧ x < 2 ^ n := by
  rw [eq_uniformBits]; exact UniformBits.isMode_iff n x

/-! ### Medians -/

/-- The numbers with top bit `0` have total probability `1/2`. -/
theorem sum_weight_lower_half : ∀ n : ℕ, ∑ x ∈ range (2 ^ n), stripedWeight m (n + 1) x = 1 / 2
  | 0 => by simp [weight_one]
  | n + 1 => by
    have h := sum_step (m := m) n (fun _ => 1) (2 ^ n)
    simp only [mul_one] at h
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, h]
    simp only [show (1 : ℝ) - 1 / m + 1 / m = 1 by ring, mul_one]
    exact sum_weight_lower_half n

/-- **The medians** are exactly the reals in `[2^(n−1) − 1, 2^(n−1)]`. -/
theorem isMedian_iff (hm : 1 < m) (hn : 1 ≤ n) (t : ℝ) :
    IsMedian intVal (stripedBits n m) t ↔ 2 ^ (n - 1) - 1 ≤ t ∧ t ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := isProbabilityMeasure (n := k + 1) hm
  set μ := stripedBits (k + 1) m
  have e : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlow : μ.real {y | y < 2 ^ k} = 1 / 2 := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq hm]
    unfold expect
    beta_reduce
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, sum_range_add, ← sum_weight_lower_half (m := m) k]
    have h2 : ∑ x ∈ range (2 ^ k), stripedWeight m (k + 1) (2 ^ k + x)
        * ({y : ℤ | y < 2 ^ k} : Set ℤ).indicator 1 ((2 ^ k + x : ℕ) : ℤ) = 0 :=
      sum_eq_zero fun x _ => by
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; push_cast; omega), mul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => ?_
    have := mem_range.mp hx
    rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one]
  have hhigh : μ.real {y | 2 ^ k ≤ y} = 1 / 2 := by
    rw [show {y : ℤ | 2 ^ k ≤ y} = {y | y < 2 ^ k}ᶜ by ext y; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, hlow]
    norm_num
  have hp1 : 0 < μ.real {2 ^ k - 1} := by
    rw [measureReal_singleton hm, ite_eq_left (by omega)]
    exact weight_pos hm _ _ (by rw [pow_succ]; omega)
  have hp2 : 0 < μ.real {2 ^ k} := by
    rw [measureReal_singleton hm, ite_eq_left (by omega)]
    exact weight_pos hm _ _ (by rw [pow_succ]; omega)
  have h2inv : ∀ s : Set ℤ, (2⁻¹ : ℝ≥0∞) ≤ μ s ↔ 1 / 2 ≤ μ.real s := by
    intro s
    rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
  rw [IsMedian, h2inv, h2inv]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases not_and_or.mp hx with hx | hx <;> push Not at hx
    · have hu := measureReal_union (μ := μ) (s₁ := {y | intVal y ≤ t}) (s₂ := {2 ^ k - 1})
        (by
          rw [Set.disjoint_singleton_right]
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast; exact hx)
        (measurableSet_singleton _)
      have hmono := measureReal_mono (μ := μ)
        (s₁ := {y | intVal y ≤ t} ∪ {2 ^ k - 1}) (s₂ := {y | y < 2 ^ k}) (by
          rintro y (hy | hy)
          · simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
            have : (y : ℝ) < 2 ^ k - 1 := hy.trans_lt hx
            have : (y : ℝ) < ((2 ^ k : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          · simp only [Set.mem_singleton_iff] at hy; simp only [Set.mem_ofPred_eq]; omega)
      rw [hu, hlow] at hmono
      linarith
    · have hu := measureReal_union (μ := μ) (s₁ := {y | t ≤ intVal y}) (s₂ := {2 ^ k})
        (by
          rw [Set.disjoint_singleton_right]
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast; exact hx)
        (measurableSet_singleton _)
      have hmono := measureReal_mono (μ := μ)
        (s₁ := {y | t ≤ intVal y} ∪ {2 ^ k}) (s₂ := {y | 2 ^ k ≤ y}) (by
          rintro y (hy | hy)
          · simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
            have : ((2 ^ k : ℤ) : ℝ) < y := by push_cast; linarith
            exact_mod_cast this.le
          · simp only [Set.mem_singleton_iff] at hy; simp only [Set.mem_ofPred_eq]; omega)
      rw [hu, hhigh] at hmono
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | y < 2 ^ k})
        (s₂ := {y | intVal y ≤ t}) (by
          intro y hy
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : y ≤ 2 ^ k - 1 := by omega
          have : (y : ℝ) ≤ ((2 ^ k - 1 : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith)
      rw [hlow] at hmono; exact hmono
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | 2 ^ k ≤ y})
        (s₂ := {y | t ≤ intVal y}) (by
          intro y hy
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : ((2 ^ k : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
          push_cast at this; linarith)
      rw [hhigh] at hmono; exact hmono

/-! ### The folded centred value and its moments -/

/-- The sign `±1` of the low bit. -/
def lowSign (x : ℕ) : ℝ := if x % 2 = 1 then 1 else -1

/-- The centred value `c = 2x − (2^n − 1)`. -/
noncomputable def centered (n x : ℕ) : ℝ := 2 * x - (2 ^ n - 1)

/-- The folded centred value `Y = ±c`, with the sign of the low bit. -/
noncomputable def folded (n x : ℕ) : ℝ := lowSign x * centered n x

theorem lowSign_mul_self (x : ℕ) : lowSign x * lowSign x = 1 := by
  unfold lowSign; split_ifs <;> norm_num

theorem centered_eq (n x : ℕ) : centered n x = lowSign x * folded n x := by
  rw [folded, ← mul_assoc, lowSign_mul_self, one_mul]

theorem lowSign_same (y : ℕ) : lowSign (2 * y + y % 2) = lowSign y := by
  unfold lowSign
  rw [show (2 * y + y % 2) % 2 = y % 2 by omega]

theorem lowSign_flip (y : ℕ) : lowSign (2 * y + 1 - y % 2) = -lowSign y := by
  unfold lowSign
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [show (2 * y + 1 - y % 2) % 2 = 1 by omega, h]; norm_num
  · rw [show (2 * y + 1 - y % 2) % 2 = 0 by omega, h]; norm_num

theorem centered_same (n y : ℕ) :
    centered (n + 1) (2 * y + y % 2) = 2 * centered n y + lowSign y := by
  unfold centered lowSign
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h]; push_cast; rw [pow_succ]; norm_num; ring
  · rw [h]; push_cast; rw [pow_succ]; ring

theorem centered_flip (n y : ℕ) :
    centered (n + 1) (2 * y + 1 - y % 2) = 2 * centered n y - lowSign y := by
  unfold centered lowSign
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h, Nat.sub_zero]; push_cast; rw [pow_succ]; norm_num; ring
  · rw [h, Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring

/-- Repeating the low bit sends `Y` to `1 + 2Y`. -/
theorem folded_same (n y : ℕ) : folded (n + 1) (2 * y + y % 2) = 1 + 2 * folded n y := by
  rw [folded, lowSign_same, centered_same, folded, mul_add, lowSign_mul_self]; ring

/-- Flipping the low bit sends `Y` to `1 − 2Y`. -/
theorem folded_flip (n y : ℕ) : folded (n + 1) (2 * y + 1 - y % 2) = 1 - 2 * folded n y := by
  rw [folded, lowSign_flip, centered_flip, folded]
  have := lowSign_mul_self y
  linear_combination this

/-- The low bit's sign is independent of `Y`: `E[ε g(Y)] = 0`. -/
theorem expect_sign_folded : ∀ (n : ℕ) (g : ℝ → ℝ),
    expect m (n + 1) (fun x => lowSign x * g (folded (n + 1) x)) = 0
  | 0, g => by
    rw [expect_one]
    norm_num [lowSign, folded, centered]
  | n + 1, g => by
    rw [expect_add_two, show (fun y => (1 - 1 / m) * (lowSign (2 * y + y % 2)
          * g (folded (n + 1 + 1) (2 * y + y % 2)))
        + 1 / m * (lowSign (2 * y + 1 - y % 2) * g (folded (n + 1 + 1) (2 * y + 1 - y % 2))))
        = fun y => lowSign y * ((1 - 1 / m) * g (1 + 2 * folded (n + 1) y)
          - 1 / m * g (1 - 2 * folded (n + 1) y)) by
      funext y; rw [lowSign_same, lowSign_flip, folded_same, folded_flip]; ring]
    exact expect_sign_folded n fun t => (1 - 1 / m) * g (1 + 2 * t) - 1 / m * g (1 - 2 * t)

/-- The binomial expansion behind the moment recursion. -/
theorem pow_step (θ Y : ℝ) (p : ℕ) :
    (1 - θ) * (1 + 2 * Y) ^ p + θ * (1 - 2 * Y) ^ p
      = ∑ j ∈ range (p + 1),
          (p.choose j : ℝ) * 2 ^ j * (if Even j then 1 else 1 - 2 * θ) * Y ^ j := by
  rw [show 1 + 2 * Y = 2 * Y + 1 by ring, show 1 - 2 * Y = -(2 * Y) + 1 by ring, add_pow, add_pow,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_one, neg_pow, mul_pow]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

/-- **The moments of `Y`** follow the triangular recursion `stripedMoment`. -/
theorem expect_folded_pow : ∀ (n p : ℕ),
    expect m n (fun x => folded n x ^ p) = stripedMoment (stripedCorr m) n p
  | 0, p => by
    rw [expect_zero, stripedMoment]
    rcases p with _ | p <;> simp [folded, centered]
  | 1, p => by
    rw [expect_one, stripedMoment, sum_eq_single 0]
    · norm_num [folded, centered, lowSign, stripedMoment]
    · intro j _ hj; rw [stripedMoment, ite_eq_right hj, mul_zero]
    · simp
  | n + 2, p => by
    rw [expect_add_two]
    simp only [folded_same, folded_flip, pow_step]
    rw [stripedMoment]
    unfold expect
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← expect_folded_pow (n + 1) j, expect, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show stripedCorr m = 1 - 2 * (1 / m) by unfold stripedCorr; ring]
    ring

/-! ### Mean and central moments -/

theorem expect_centered : ∀ n : ℕ, expect m (n + 1) (centered (n + 1)) = 0 := by
  intro n
  have h := expect_sign_folded (m := m) n id
  simp only [id] at h
  rw [← h]
  congr 1; funext x; exact centered_eq _ _

theorem expect_centered_cube (n : ℕ) : expect m (n + 1) (fun x => centered (n + 1) x ^ 3) = 0 := by
  have h := expect_sign_folded (m := m) n (fun t => t ^ 3)
  rw [← h]
  congr 1; funext x
  rw [centered_eq, mul_pow, show lowSign x ^ 3 = lowSign x * lowSign x * lowSign x by ring,
    lowSign_mul_self, one_mul]

theorem centered_sq (n x : ℕ) : centered n x ^ 2 = folded n x ^ 2 := by
  rw [centered_eq, mul_pow, sq (lowSign x), lowSign_mul_self, one_mul]

theorem centered_pow_four (n x : ℕ) : centered n x ^ 4 = folded n x ^ 4 := by
  rw [show centered n x ^ 4 = (centered n x ^ 2) ^ 2 by ring, centered_sq]; ring

/-- **The mean** is `(2^n − 1)/2`. -/
theorem mean_eq (hm : 1 < m) (hn : 1 ≤ n) :
    ∫ x, intVal x ∂(stripedBits n m) = (2 ^ n - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h0 := expect_centered (m := m) k
  have h1 := expect_const (m := m) 1 (k + 1)
  rw [integral_eq hm]
  unfold expect at *
  have e : ∀ x : ℕ, stripedWeight m (k + 1) x * intVal (x : ℤ)
      = (stripedWeight m (k + 1) x * centered (k + 1) x
        + (2 ^ (k + 1) - 1) * (stripedWeight m (k + 1) x * 1)) / 2 := by
    intro x; simp only [intVal, centered, Int.cast_natCast]; ring
  simp only [e]
  rw [← sum_div, sum_add_distrib, ← mul_sum, h0, h1]
  ring

/-- The central moments are those of `c/2`. -/
theorem centralMoment_eq (hm : 1 < m) (hn : 1 ≤ n) (p : ℕ) :
    centralMoment intVal p (stripedBits n m)
      = expect m n (fun x => centered n x ^ p) / 2 ^ p := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm hn, integral_eq hm]
  unfold expect
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [intVal, centered, Int.cast_natCast]
  rw [show (x : ℝ) - (2 ^ n - 1) / 2 = (2 * x - (2 ^ n - 1)) / 2 by ring, div_pow]
  ring

/-- **The variance** is `M_2(n)/4`. -/
theorem variance_eq_moment (hm : 1 < m) (hn : 1 ≤ n) :
    variance intVal (stripedBits n m) = stripedMoment (stripedCorr m) n 2 / 4 := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm hn, ← expect_folded_pow]
  simp only [centered_sq]
  norm_num

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hm : 1 < m) (hn : 1 ≤ n) :
    centralMoment intVal 3 (stripedBits n m) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [centralMoment_eq hm hn, expect_centered_cube, zero_div]

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hn : 1 ≤ n) : skewness intVal (stripedBits n m) = 0 := by
  rw [skewness, centralMoment_three_eq hm hn, zero_div]

/-- The fourth central moment is `M_4(n)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hn : 1 ≤ n) :
    centralMoment intVal 4 (stripedBits n m) = stripedMoment (stripedCorr m) n 4 / 16 := by
  rw [centralMoment_eq hm hn, ← expect_folded_pow]
  simp only [centered_pow_four]
  norm_num

/-- **The excess kurtosis** is `M_4(n)/M_2(n)² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hn : 1 ≤ n) :
    excessKurtosis intVal (stripedBits n m)
      = stripedMoment (stripedCorr m) n 4 / stripedMoment (stripedCorr m) n 2 ^ 2 - 3 := by
  have hσ : stdDev intVal (stripedBits n m) ^ 4 = variance intVal (stripedBits n m) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
  rw [excessKurtosis, hσ, centralMoment_four_eq_moment hm hn, variance_eq_moment hm hn, div_pow,
    div_div_div_comm]
  norm_num

end StripedBits

end Azurite.Probability
