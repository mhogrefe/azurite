/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformBits
public import Azurite.Probability.UniformSigned

@[expose] public section

/-!
# More uniform generators as special cases of `uniformIcc`

`uniformBlock a j = uniformIcc a (a + 2^j − 1)` is the uniform distribution on the `2^j`
consecutive integers from `a`. With `K = 2^j` and `X` the identity (as a real):

* each value has probability `2^(−j)` (`measure_singleton`), and every value is a mode
  (`isMode_iff`);
* for `j ≥ 1` the medians are exactly `[a + 2^(j−1) − 1, a + 2^(j−1)]` (`isMedian_iff`);
* the mean is `a + (K − 1)/2` (`mean_eq`), the variance `(4^j − 1)/12` (`variance_eq`), the
  skewness `0` (`skewness_eq`), the fourth central moment `(4^j − 1)(3 · 4^j − 7)/240`
  (`centralMoment_four_eq`) and the excess kurtosis `−6(4^j + 1)/(5(4^j − 1))` for `j ≥ 1`
  (`excessKurtosis_eq`).

Malachite's generators on a type of width `W`:

* `random_negative_signeds`: `negativeSigneds W = uniformIcc (−2^(W−1)) (−1)`, the block
  `uniformBlock (−2^(W−1)) (W − 1)` (`negativeSigneds_eq`);
* `random_natural_signeds`: `naturalSigneds W`, `uniformBits (W − 1)` seen on the integers;
* `random_signed_bit_chunks` with chunk size `c`: `signedBitChunks W c`, which is
  `uniformBits c` seen on the integers for `c < W` and `uniformSigned W` for `c = W`;
* `random_highest_bit_set_unsigneds`: `highestBitSetUnsigneds W`, the uniform distribution on
  the naturals `2^(W−1), …, 2^W − 1`; seen on the integers it is the block
  `uniformBlock (2^(W−1)) (W − 1)` (`highestBitSetUnsigneds_map`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the `2^j` integers `a, …, a + 2^j − 1`. -/
noncomputable def uniformBlock (a : ℤ) (j : ℕ) : Measure ℤ := uniformIcc a (a + 2 ^ j - 1)

/-- Malachite's `random_negative_signeds` on a type of width `W`. -/
noncomputable def negativeSigneds (W : ℕ) : Measure ℤ := uniformIcc (-2 ^ (W - 1)) (-1)

/-- Malachite's `random_natural_signeds` on a type of width `W`. -/
noncomputable def naturalSigneds (W : ℕ) : Measure ℤ :=
  (uniformBits (W - 1)).map (Nat.cast : ℕ → ℤ)

/-- Malachite's `random_signed_bit_chunks` with chunk size `c ≤ W` on a type of width `W`. -/
noncomputable def signedBitChunks (W c : ℕ) : Measure ℤ :=
  if c < W then (uniformBits c).map (Nat.cast : ℕ → ℤ) else uniformSigned W

/-- Malachite's `random_highest_bit_set_unsigneds` on a type of width `W`. -/
noncomputable def highestBitSetUnsigneds (W : ℕ) : Measure ℕ :=
  uniformNatIcc (2 ^ (W - 1)) (2 ^ W - 1)

namespace UniformBlock

variable {a : ℤ} {j : ℕ}

theorem le (a : ℤ) (j : ℕ) : a ≤ a + 2 ^ j - 1 := by
  have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  linarith

theorem count_eq (a : ℤ) (j : ℕ) : UniformIcc.count a (a + 2 ^ j - 1) = 2 ^ j := by
  unfold UniformIcc.count
  rw [show a + 2 ^ j - 1 + 1 - a = ((2 ^ j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem count_sq (a : ℤ) (j : ℕ) :
    ((UniformIcc.count a (a + 2 ^ j - 1) : ℕ) : ℝ) ^ 2 = 4 ^ j := by
  rw [count_eq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Each value has probability `2^(−j)`**. -/
theorem measure_singleton (x : ℤ) :
    uniformBlock a j {x} = if a ≤ x ∧ x < a + 2 ^ j then ((2 : ℝ≥0∞) ^ j)⁻¹ else 0 := by
  rw [uniformBlock, UniformIcc.measure_singleton, count_eq]
  push_cast
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The modes** are exactly the values. -/
theorem isMode_iff (x : ℤ) : IsMode (uniformBlock a j) x ↔ a ≤ x ∧ x < a + 2 ^ j := by
  rw [uniformBlock, UniformIcc.isMode_iff (le a j)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The mean** is `a + (2^j − 1)/2`. -/
theorem mean_eq : ∫ x, intVal x ∂(uniformBlock a j) = a + (2 ^ j - 1) / 2 := by
  rw [uniformBlock, UniformIcc.mean_eq (le a j)]
  push_cast
  ring

/-- **The variance** is `(4^j − 1)/12`. -/
theorem variance_eq : variance intVal (uniformBlock a j) = (4 ^ j - 1) / 12 := by
  rw [uniformBlock, UniformIcc.variance_eq (le a j), count_sq]

/-- **The skewness** is `0`. -/
theorem skewness_eq : skewness intVal (uniformBlock a j) = 0 :=
  UniformIcc.skewness_eq (le a j)

/-- The fourth central moment is `(4^j − 1)(3 · 4^j − 7)/240`. -/
theorem centralMoment_four_eq :
    centralMoment intVal 4 (uniformBlock a j) = (4 ^ j - 1) * (3 * 4 ^ j - 7) / 240 := by
  rw [uniformBlock, UniformIcc.centralMoment_four_eq (le a j), count_sq]

/-- **The excess kurtosis** is `−6(4^j + 1)/(5(4^j − 1))` for `j ≥ 1`. -/
theorem excessKurtosis_eq (hj : 1 ≤ j) :
    excessKurtosis intVal (uniformBlock a j) = -6 * (4 ^ j + 1) / (5 * (4 ^ j - 1)) := by
  have : (2 : ℤ) ≤ 2 ^ j :=
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  rw [uniformBlock, UniformIcc.excessKurtosis_eq (by linarith), count_sq]

/-- **The medians** for `j ≥ 1` are exactly the reals in `[a + 2^(j−1) − 1, a + 2^(j−1)]`. -/
theorem isMedian_iff (hj : 1 ≤ j) (t : ℝ) :
    IsMedian intVal (uniformBlock a j) t ↔
      (a : ℝ) + 2 ^ (j - 1) - 1 ≤ t ∧ t ≤ (a : ℝ) + 2 ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [uniformBlock, UniformIcc.isMedian_iff (le a _), count_eq, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have e1 : (2 ^ (i + 1) - 1) / 2 = 2 ^ i - 1 := by rw [pow_succ]; omega
  have e2 : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast [Nat.cast_sub hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end UniformBlock

theorem negativeSigneds_eq (W : ℕ) :
    negativeSigneds W = uniformBlock (-2 ^ (W - 1)) (W - 1) := by
  rw [negativeSigneds, uniformBlock]; congr 1; ring

theorem highestBitSetUnsigneds_map {W : ℕ} (hW : 1 ≤ W) :
    (highestBitSetUnsigneds W).map (Nat.cast : ℕ → ℤ) = uniformBlock (2 ^ (W - 1)) (W - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, W = i + 1 := ⟨W - 1, by omega⟩
  rw [highestBitSetUnsigneds, UniformNatIcc.map_cast, uniformBlock, Nat.add_sub_cancel,
    Nat.cast_sub Nat.one_le_two_pow, pow_succ]
  push_cast
  congr 1; ring

theorem signedBitChunks_of_lt {W c : ℕ} (h : c < W) :
    signedBitChunks W c = (uniformBits c).map (Nat.cast : ℕ → ℤ) := by
  rw [signedBitChunks, ite_eq_left h]

theorem signedBitChunks_self (W : ℕ) : signedBitChunks W W = uniformSigned W := by
  rw [signedBitChunks, ite_eq_right (lt_irrefl W)]

namespace NegativeSigneds

variable {W : ℕ}

/-- `random_negative_signeds`: each of `−2^(W−1), …, −1` has probability `2^(1−W)`. -/
theorem measure_singleton (x : ℤ) :
    negativeSigneds W {x} = if -2 ^ (W - 1) ≤ x ∧ x ≤ -1 then ((2 : ℝ≥0∞) ^ (W - 1))⁻¹ else 0 := by
  rw [negativeSigneds_eq, UniformBlock.measure_singleton]
  congr 1; apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The mean is `−(2^(W−1) + 1)/2`. -/
theorem mean_eq : ∫ x, intVal x ∂(negativeSigneds W) = -(2 ^ (W - 1) + 1) / 2 := by
  rw [negativeSigneds_eq, UniformBlock.mean_eq]; push_cast; ring

/-- The variance is `(4^(W−1) − 1)/12`. -/
theorem variance_eq : variance intVal (negativeSigneds W) = (4 ^ (W - 1) - 1) / 12 := by
  rw [negativeSigneds_eq, UniformBlock.variance_eq]

/-- For `W ≥ 2` the medians are exactly `[−2^(W−2) − 1, −2^(W−2)]`. -/
theorem isMedian_iff (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (negativeSigneds W) t ↔ -2 ^ (W - 2) - 1 ≤ t ∧ t ≤ -2 ^ (W - 2) := by
  rw [negativeSigneds_eq, UniformBlock.isMedian_iff (by omega)]
  obtain ⟨i, rfl⟩ : ∃ i, W = i + 2 := ⟨W - 2, by omega⟩
  simp only [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega]
  push_cast
  rw [pow_succ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end NegativeSigneds

namespace HighestBitSetUnsigneds

variable {W : ℕ}

/-- `random_highest_bit_set_unsigneds`: each of `2^(W−1), …, 2^W − 1` has probability
`2^(1−W)`. -/
theorem measure_singleton (hW : 1 ≤ W) (x : ℕ) :
    highestBitSetUnsigneds W {x}
      = if 2 ^ (W - 1) ≤ x ∧ x < 2 ^ W then ((2 : ℝ≥0∞) ^ (W - 1))⁻¹ else 0 := by
  rw [← NatCast.map_singleton, highestBitSetUnsigneds_map hW, UniformBlock.measure_singleton]
  obtain ⟨i, rfl⟩ : ∃ i, W = i + 1 := ⟨W - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  congr 1; apply propext
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by exact_mod_cast h1, by have : (x : ℤ) < 2 ^ i * 2 := by linarith
                                    exact_mod_cast this⟩
  · have h1' : ((2 ^ i : ℕ) : ℤ) ≤ x := by exact_mod_cast h1
    have h2' : (x : ℤ) < ((2 ^ i * 2 : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h1' h2'
    exact ⟨h1', by linarith⟩

/-- The mean is `(3 · 2^(W−1) − 1)/2`. -/
theorem mean_eq (hW : 1 ≤ W) :
    ∫ x, natVal x ∂(highestBitSetUnsigneds W) = (3 * 2 ^ (W - 1) - 1) / 2 := by
  rw [← NatCast.mean_map, highestBitSetUnsigneds_map hW, UniformBlock.mean_eq]; push_cast; ring

/-- The variance is `(4^(W−1) − 1)/12`. -/
theorem variance_eq (hW : 1 ≤ W) :
    variance natVal (highestBitSetUnsigneds W) = (4 ^ (W - 1) - 1) / 12 := by
  rw [← NatCast.variance_map, highestBitSetUnsigneds_map hW, UniformBlock.variance_eq]

/-- For `W ≥ 2` the medians are exactly `[3 · 2^(W−2) − 1, 3 · 2^(W−2)]`. -/
theorem isMedian_iff (hW : 2 ≤ W) (t : ℝ) :
    IsMedian natVal (highestBitSetUnsigneds W) t
      ↔ 3 * 2 ^ (W - 2) - 1 ≤ t ∧ t ≤ 3 * 2 ^ (W - 2) := by
  rw [← NatCast.isMedian_map, highestBitSetUnsigneds_map (by omega),
    UniformBlock.isMedian_iff (by omega)]
  obtain ⟨i, rfl⟩ : ∃ i, W = i + 2 := ⟨W - 2, by omega⟩
  simp only [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega]
  push_cast
  rw [pow_succ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end HighestBitSetUnsigneds

namespace NaturalSigneds

variable {W : ℕ}

/-- `random_natural_signeds` is `uniformBits (W − 1)`; its mean is `(2^(W−1) − 1)/2`. -/
theorem mean_eq : ∫ x, intVal x ∂(naturalSigneds W) = (2 ^ (W - 1) - 1) / 2 := by
  rw [naturalSigneds, NatCast.mean_map, UniformBits.mean_eq]

/-- The variance is `(4^(W−1) − 1)/12`. -/
theorem variance_eq : variance intVal (naturalSigneds W) = (4 ^ (W - 1) - 1) / 12 := by
  rw [naturalSigneds, NatCast.variance_map, UniformBits.variance_eq]

end NaturalSigneds

end Azurite.Probability
