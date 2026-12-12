/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Striped
public import Azurite.Probability.StripedNonzeroSigneds
public import Azurite.Probability.StripedSignedSpecialCases

@[expose] public section

/-!
# CDFs of the striped signed distributions

With `F_n(c) = 1 − stripedTail m n c` the striped CDF of `n` bits (`Cdf/Striped.lean`):

* `stripedSignBits n m` (a fair sign bit above `n` striped bits): `F_n(c + 2^n)/2` on
  `[−2^n, 0)`, `(1 + F_n(c))/2` from `0` on; `stripedSigneds W m` is `n = W − 1`;
* `stripedNonzeroSigneds W m`: the signed CDF conditioned on a nonzero value, `F(c)/(1 − z)` below
  `0` and `(F(c) − z)/(1 − z)` from `0` on, `z = stripedSignedZeroProb m W`;
* `stripedNaturalSigneds`, `stripedPositiveSigneds`, `stripedNegativeSigneds`: the unsigned CDFs
  cast, and shifted by `−2^(W−1)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

namespace Cdf

variable {m : ℝ}

/-- The striped `n`-bit CDF is `1` from `2^n − 1` on. -/
theorem natCdf_stripedBits_top (hm : 1 < m) {n k : ℕ} (hk : 2 ^ n - 1 ≤ k) :
    natCdf (stripedBits n m) k = 1 := by
  rw [natCdf_stripedBits hm, stripedTail, sum_eq_zero fun i hi => ?_, sub_zero]
  have hi' := mem_range.1 hi
  have hp : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  have h1 : 2 ^ (n - i) - 1 ≤ k / 2 ^ i := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos i), Nat.sub_mul, one_mul, ← hp]
    have := Nat.one_le_two_pow (n := i)
    omega
  have h2 := Nat.one_le_two_pow (n := n - i)
  rw [StripedBits.weight_eq_zero _ _ (by omega), ite_self]

/-- The CDF of a striped `n`-bit number seen on `ℤ` at an integer `k`. -/
theorem real_stripedBits_le (μ : Measure ℕ) (k : ℤ) :
    μ.real {y : ℕ | (y : ℤ) ≤ k} = if k < 0 then 0 else natCdf μ k.toNat := by
  split_ifs with h
  · have : {y : ℕ | (y : ℤ) ≤ k} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; omega
    rw [this, measureReal_empty]
  · rw [natCdf]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    omega

/-- **`stripedSignBits n m`**: `0` below `−2^n`, `F_n(c + 2^n)/2` on `[−2^n, 0)`, `(1 + F_n(c))/2`
from `0` on. -/
theorem intCdf_stripedSignBits (hm : 1 < m) (n : ℕ) (c : ℤ) :
    intCdf (stripedSignBits n m) c =
      if c < -2 ^ n then 0
      else if c < 0 then (1 - stripedTail m n (c + 2 ^ n).toNat) / 2
      else (2 - stripedTail m n c.toNat) / 2 := by
  rw [intCdf, StripedSignBits.measureReal_eq hm,
    show {y : ℕ | (y : ℤ) ∈ Set.Iic c} = {y : ℕ | (y : ℤ) ≤ c} from rfl,
    show {y : ℕ | (y : ℤ) - 2 ^ n ∈ Set.Iic c} = {y : ℕ | (y : ℤ) ≤ c + 2 ^ n} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega,
    real_stripedBits_le, real_stripedBits_le]
  have hp : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · ring
  · rw [natCdf_stripedBits hm]
    ring
  · rw [natCdf_stripedBits hm, natCdf_stripedBits_top hm (by
      have e : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      omega)]
    ring

/-- **`stripedSigneds W m`** (`striped_random_signeds`): `stripedSignBits (W − 1) m`. -/
theorem intCdf_stripedSigneds (hm : 1 < m) (W : ℕ) (c : ℤ) :
    intCdf (stripedSigneds W m) c =
      if c < -2 ^ (W - 1) then 0
      else if c < 0 then (1 - stripedTail m (W - 1) (c + 2 ^ (W - 1)).toNat) / 2
      else (2 - stripedTail m (W - 1) c.toNat) / 2 :=
  intCdf_stripedSignBits hm (W - 1) c

/-- **Conditioning on a nonzero value** (`condNonzero`, Malachite's `nonzero_values`):
`F(c)/(1 − p₀)` below `0` and `(F(c) − p₀)/(1 − p₀)` from `0` on, `p₀ = P(X = 0)`. -/
theorem intCdf_condNonzero (μ : Measure ℤ) [IsProbabilityMeasure μ] (c : ℤ) :
    intCdf (condNonzero μ) c =
      if c < 0 then intCdf μ c / (1 - μ.real {0})
      else (intCdf μ c - μ.real {0}) / (1 - μ.real {0}) := by
  rw [intCdf, CondNonzero.measureReal_eq, ← intCdf]
  split_ifs with h
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; exact h), mul_zero, sub_zero]
  · rw [Set.indicator_of_mem (by simp only [Set.mem_Iic]; omega), Pi.one_apply, mul_one]

/-- **`stripedNonzeroSigneds W m`** (`striped_random_nonzero_signeds`): the signed CDF `F`
conditioned on a nonzero value, `F(c)/(1 − z)` below `0`, `(F(c) − z)/(1 − z)` from `0` on,
`z = stripedSignedZeroProb m W`. -/
theorem intCdf_stripedNonzeroSigneds (hm : 1 < m) (W : ℕ) (c : ℤ) :
    intCdf (stripedNonzeroSigneds W m) c =
      if c < 0 then intCdf (stripedSigneds W m) c / (1 - stripedSignedZeroProb m W)
      else (intCdf (stripedSigneds W m) c - stripedSignedZeroProb m W) /
        (1 - stripedSignedZeroProb m W) := by
  rw [intCdf, StripedNonzeroSigneds.measureReal_eq hm, ← intCdf]
  split_ifs with h
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; exact h), mul_zero, sub_zero]
  · rw [Set.indicator_of_mem (by simp only [Set.mem_Iic]; omega), Pi.one_apply, mul_one]

/-- **`stripedNaturalSigneds W m`**: the striped `W − 1`-bit CDF from `0` on. -/
theorem intCdf_stripedNaturalSigneds (hm : 1 < m) (W : ℕ) (c : ℤ) :
    intCdf (stripedNaturalSigneds W m) c =
      if c < 0 then 0 else 1 - stripedTail m (W - 1) c.toNat := by
  rw [stripedNaturalSigneds, intCdf_map_natCast, natCdf_stripedBits hm]

/-- **`stripedPositiveSigneds W m`** (`W ≥ 2`): the positive unsigned CDF of `W − 1` bits from
`0` on. -/
theorem intCdf_stripedPositiveSigneds (hm : 1 < m) {W : ℕ} (hW : 2 ≤ W) (c : ℤ) :
    intCdf (stripedPositiveSigneds W m) c =
      if c < 0 then 0
      else (1 - stripedTail m (W - 1) c.toNat - stripedZeroProb m (W - 1)) /
        (1 - stripedZeroProb m (W - 1)) := by
  rw [stripedPositiveSigneds, intCdf_map_natCast, natCdf_stripedPositiveUnsigneds hm (by omega)]

/-- **`stripedNegativeSigneds W m`** (`K = 2^(W−1)`): the striped `W − 1`-bit CDF at `c + K`, from
`−K` on. -/
theorem intCdf_stripedNegativeSigneds (hm : 1 < m) (W : ℕ) (c : ℤ) :
    intCdf (stripedNegativeSigneds W m) c =
      if c < -2 ^ (W - 1) then 0 else 1 - stripedTail m (W - 1) (c + 2 ^ (W - 1)).toNat := by
  rw [stripedNegativeSigneds, show (fun y : ℤ => y - 2 ^ (W - 1)) = (· + -2 ^ (W - 1)) by
      funext y; ring,
    intCdf_map_add, intCdf_stripedNaturalSigneds hm, sub_neg_eq_add]
  split_ifs <;> first | rfl | omega

end Cdf

end Azurite.Probability
