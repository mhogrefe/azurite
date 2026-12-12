/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Basic
public import Azurite.Probability.StripedPositiveUnsigneds
public import Azurite.Probability.StripedUnsigneds

@[expose] public section

/-!
# CDFs of the striped distributions

**The striped CDF.**  Under `stripedBits n m` the top `n − i` bits of `X` are themselves striped
(`stripedWeight m (n − i)`), and `X > c` exactly when, at some bit `i` where `c` has a `0`, `X`
agrees with `c` above `i` and has a `1` at `i`, i.e. `⌊X/2^i⌋ = ⌊c/2^i⌋ + 1`.  So

  `P(X ≤ c) = 1 − ∑_{i < n, bit i of c is 0} w(n − i, ⌊c/2^i⌋ + 1)`  (`natCdf_stripedBits`),

with `w = stripedWeight m` (`w(k, y) = (1/2)(1/m)^t (1 − 1/m)^(k−1−t)` for `y < 2^k` with `t`
transitions, `weight_eq_transitions`; `0` for `y ≥ 2^k`).  The sum is `stripedTail m n c`; it has
at most `n` terms, and the formula holds for every `c` (`1` from `2^n − 1` on).  The proof is the
one-bit recursion `F_{n+2}(c) = F_{n+1}(⌊c/2⌋) − [c even] w(n + 2, c + 1)` (`sum_weight_step`).

The other striped generators reduce to it: `stripedUnsigneds`, `stripedPositiveUnsigneds`
(`(F(c) − p)/(1 − p)`, `p = stripedZeroProb`), and the signed, natural and range generators in
`Cdf/StripedSigned.lean` and `Cdf/StripedNaturals.lean`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- `∑_{i < n, bit i of c is 0} w(n − i, ⌊c/2^i⌋ + 1)`: the probability that the striped `n`-bit
number exceeds `c`. -/
noncomputable def stripedTail (m : ℝ) (n c : ℕ) : ℝ :=
  ∑ i ∈ range n, if c / 2 ^ i % 2 = 0 then stripedWeight m (n - i) (c / 2 ^ i + 1) else 0

namespace StripedBits

variable {m : ℝ}

/-- The two values `2y`, `2y + 1` of `n + 2` bits carry the weight of `y` with `n + 1` bits. -/
theorem weight_pair (n y : ℕ) :
    stripedWeight m (n + 2) (2 * y) + stripedWeight m (n + 2) (2 * y + 1) =
      stripedWeight m (n + 1) y := by
  rw [weight_add_two, weight_add_two, show 2 * y / 2 = y by omega,
    show (2 * y + 1) / 2 = y by omega, show 2 * y % 2 = 0 by omega,
    show (2 * y + 1) % 2 = 1 by omega]
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false (by norm_num))]
    ring
  · rw [h, ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    ring

/-- **The one-bit recursion** of the cumulative weights. -/
theorem sum_weight_step (n c : ℕ) :
    ∑ x ∈ range (c + 1), stripedWeight m (n + 2) x =
      ∑ y ∈ range (c / 2 + 1), stripedWeight m (n + 1) y -
        if c % 2 = 0 then stripedWeight m (n + 2) (c + 1) else 0 := by
  have key : ∑ x ∈ range (2 * (c / 2 + 1)), stripedWeight m (n + 2) x =
      ∑ y ∈ range (c / 2 + 1), stripedWeight m (n + 1) y := by
    rw [sum_range_two_mul]
    exact sum_congr rfl fun y _ => weight_pair n y
  rw [← key]
  split_ifs with h
  · rw [show 2 * (c / 2 + 1) = c + 1 + 1 by omega, sum_range_succ _ (c + 1)]
    ring
  · rw [show 2 * (c / 2 + 1) = c + 1 by omega]
    ring

theorem sum_weight_one (c : ℕ) :
    ∑ x ∈ range (c + 1), stripedWeight m 1 x = if c = 0 then 1 / 2 else 1 := by
  induction c with
  | zero => simp [weight_one]
  | succ c ih =>
    rw [sum_range_succ, ih, weight_one]
    by_cases hc : c = 0
    · subst hc; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      ring

/-- **The cumulative weights**: `∑_{x ≤ c} w(n, x) = 1 − stripedTail m n c`. -/
theorem sum_weight_eq : ∀ n c : ℕ,
    ∑ x ∈ range (c + 1), stripedWeight m n x = 1 - stripedTail m n c
  | 0, c => by
    simp only [weight_zero, stripedTail, range_zero, sum_empty, sub_zero]
    rw [sum_ite_eq' (range (c + 1)) 0 fun _ => (1 : ℝ),
      ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
  | 1, c => by
    rw [sum_weight_one, stripedTail, sum_range_one, pow_zero, Nat.div_one, Nat.sub_zero,
      weight_one]
    split_ifs <;> first | omega | norm_num
  | n + 2, c => by
    have e := Finset.sum_range_succ' (fun i => if c / 2 ^ i % 2 = 0 then
      stripedWeight m (n + 2 - i) (c / 2 ^ i + 1) else 0) (n + 1)
    rw [sum_weight_step, sum_weight_eq (n + 1) (c / 2), stripedTail, stripedTail]
    rw [show n + 1 + 1 = n + 2 from rfl] at e
    rw [e, pow_zero, Nat.div_one, Nat.sub_zero]
    have : ∀ i ∈ range (n + 1),
        (if c / 2 ^ (i + 1) % 2 = 0 then stripedWeight m (n + 2 - (i + 1)) (c / 2 ^ (i + 1) + 1)
          else 0) =
        if c / 2 / 2 ^ i % 2 = 0 then stripedWeight m (n + 1 - i) (c / 2 / 2 ^ i + 1) else 0 := by
      intro i _
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 2 - (i + 1) = n + 1 - i by omega]
    rw [sum_congr rfl this]
    ring

end StripedBits

namespace Cdf

open StripedBits

variable {m : ℝ}

/-- **The CDF of `stripedBits n m`** (`striped_random_unsigned_bit_chunks`):
`P(X ≤ c) = 1 − ∑_{i < n, bit i of c is 0} w(n − i, ⌊c/2^i⌋ + 1)`. -/
theorem natCdf_stripedBits (hm : 1 < m) (n c : ℕ) :
    natCdf (stripedBits n m) c = 1 - stripedTail m n c := by
  have := isProbabilityMeasure (n := n) hm
  rw [natCdf_eq_sum, ← sum_weight_eq]
  exact sum_congr rfl fun x _ => measureReal_singleton hm x

/-- The cumulative striped probability of `StripedPositiveUnsigneds` is the striped CDF. -/
theorem stripedCdf_eq (n c : ℕ) : stripedCdf m n c = 1 - stripedTail m n c :=
  sum_weight_eq n c

/-- **`stripedUnsigneds W m`** (`striped_random_unsigneds`). -/
theorem natCdf_stripedUnsigneds (hm : 1 < m) (W c : ℕ) :
    natCdf (stripedUnsigneds W m) c = 1 - stripedTail m W c :=
  natCdf_stripedBits hm W c

/-- **`stripedPositiveUnsigneds W m`** (`striped_random_positive_unsigneds`, `W ≥ 1`): the
striped CDF conditioned on a nonzero value, `(F(c) − p)/(1 − p)` with
`F(c) = 1 − stripedTail m W c` and `p = (1/2)(1 − 1/m)^(W−1)`. -/
theorem natCdf_stripedPositiveUnsigneds (hm : 1 < m) {W : ℕ} (hW : 1 ≤ W) (c : ℕ) :
    natCdf (stripedPositiveUnsigneds W m) c =
      (1 - stripedTail m W c - stripedZeroProb m W) / (1 - stripedZeroProb m W) := by
  have := StripedPositiveUnsigneds.isProbabilityMeasure hm hW
  rw [natCdf_eq_sum, ← sum_weight_eq, ← StripedPositiveUnsigneds.weight_zero_eq hW,
    Finset.sum_range_succ' (fun x => (stripedPositiveUnsigneds W m).real {x}) c,
    Finset.sum_range_succ' (fun x => stripedWeight m W x) c, add_sub_cancel_right, sum_div,
    StripedPositiveUnsigneds.measureReal_singleton hm hW 0,
    ite_eq_right_of_eq_false _ _ (eq_false (by norm_num)), add_zero]
  exact sum_congr rfl fun x _ => by
    rw [StripedPositiveUnsigneds.measureReal_singleton hm hW,
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), StripedPositiveUnsigneds.weight_zero_eq hW]

end Cdf

end Azurite.Probability
