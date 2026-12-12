/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Basic
public import Azurite.Probability.UniformSpecialCases
public import Azurite.Probability.UniformPositive
public import Azurite.Probability.UniformNonzeroSigned

@[expose] public section

/-!
# CDFs of the uniform distributions

* `uniformIcc a b` (`intCdf_uniformIcc`, no hypotheses): `P(X ≤ n) = #[a, min n b] / #[a, b]`,
  i.e. `0` below `a`, `(n − a + 1)/(b − a + 1)` on `[a, b)`, `1` from `b` on
  (`intCdf_uniformIcc_of_le`); the same for `uniformNatIcc` on `ℕ`;
* `uniformTwoRanges a b c d` (`b < c`): `(#[a, min n b] + #[c, min n d]) / (n₁ + n₂)`, piecewise
  linear with a flat stretch over the gap (`intCdf_uniformTwoRanges_of_le`);
* the named generators: `uniformBits`, `uniformPositiveBits` (`positiveUnsigneds`),
  `positiveSigneds`, `uniformSigned`, `uniformNonzeroSigned`, `uniformBlock`, `negativeSigneds`,
  `naturalSigneds`, `signedBitChunks`, `highestBitSetUnsigneds`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

namespace Cdf

/-- The mass of a set under a uniform distribution on a finite set, as a real number. -/
theorem real_uniformOfFinset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (t : Set α) (u : Finset α) (hu : ∀ x, x ∈ u ↔ x ∈ s ∧ x ∈ t) :
    (Measure.uniformOfFinset s).real t = (#u : ℝ) / #s := by
  classical
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  have : {x ∈ s | x ∈ t} = u := by
    ext x
    rw [Finset.mem_filter, hu]
  rw [this, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- **The CDF of `uniformIcc a b`**: `#[a, min n b] / #[a, b]` (for any `a`, `b`). -/
theorem intCdf_uniformIcc (a b n : ℤ) :
    intCdf (uniformIcc a b) n = ((min n b + 1 - a).toNat : ℝ) / UniformIcc.count a b := by
  rw [intCdf, uniformIcc, real_uniformOfFinset _ _ (Icc a (min n b)), Int.card_Icc,
    UniformIcc.card_Icc]
  intro x
  simp only [mem_Icc, Set.mem_Iic, le_min_iff]
  omega

/-- **The CDF of `uniformIcc a b`, piecewise** (`a ≤ b`): `0` below `a`, `(n − a + 1)/(b − a + 1)`
on `[a, b)`, `1` from `b` on. -/
theorem intCdf_uniformIcc_of_le {a b : ℤ} (h : a ≤ b) (n : ℤ) :
    intCdf (uniformIcc a b) n =
      if n < a then 0 else if b ≤ n then 1 else ((n : ℝ) - a + 1) / (b - a + 1) := by
  rw [intCdf_uniformIcc, ← UniformIcc.count_cast h]
  have hc : (0 : ℝ) < UniformIcc.count a b := by exact_mod_cast UniformIcc.count_pos h
  split_ifs with h1 h2
  · rw [Int.toNat_eq_zero.2 (by omega), Nat.cast_zero, zero_div]
  · rw [min_eq_right h2, UniformIcc.count, div_self (by exact_mod_cast hc.ne' :
      (((b + 1 - a).toNat : ℕ) : ℝ) ≠ 0)]
  · rw [min_eq_left (by omega), UniformIcc.count_cast h]
    have : (((n + 1 - a).toNat : ℕ) : ℝ) = n - a + 1 := by
      rw [show ((n + 1 - a).toNat : ℝ) = (((n + 1 - a).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [this]

/-- **The CDF of `uniformNatIcc a b`**: `#[a, min n b] / #[a, b]` (for any `a`, `b`). -/
theorem natCdf_uniformNatIcc (a b n : ℕ) :
    natCdf (uniformNatIcc a b) n = ((min n b + 1 - a : ℕ) : ℝ) / UniformNatIcc.count a b := by
  rw [natCdf, uniformNatIcc, real_uniformOfFinset _ _ (Icc a (min n b)), Nat.card_Icc,
    Nat.card_Icc, UniformNatIcc.count]
  intro x
  simp only [mem_Icc, Set.mem_Iic, le_min_iff]
  omega

/-- **The CDF of `uniformNatIcc a b`, piecewise** (`a ≤ b`). -/
theorem natCdf_uniformNatIcc_of_le {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    natCdf (uniformNatIcc a b) n =
      if n < a then 0 else if b ≤ n then 1 else ((n : ℝ) - a + 1) / (b - a + 1) := by
  rw [natCdf_uniformNatIcc, UniformNatIcc.count]
  have hc : ((b + 1 - a : ℕ) : ℝ) = b - a + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  split_ifs with h1 h2
  · rw [show min n b + 1 - a = 0 by omega, Nat.cast_zero, zero_div]
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [min_eq_right h2, div_self (by rw [hc]; linarith)]
  · rw [min_eq_left (by omega), hc, Nat.cast_sub (by omega)]
    push_cast
    ring

/-! ### Two ranges -/

/-- **The CDF of `uniformTwoRanges a b c d`** (`b < c`): `(#[a, min n b] + #[c, min n d]) / N`. -/
theorem intCdf_uniformTwoRanges {a b c d : ℤ} (hbc : b < c) (n : ℤ) :
    intCdf (uniformTwoRanges a b c d) n =
      (((min n b + 1 - a).toNat + (min n d + 1 - c).toNat : ℕ) : ℝ) /
        UniformTwoRanges.total a b c d := by
  have hd : Disjoint (Icc a (min n b)) (Icc c (min n d)) :=
    Finset.disjoint_left.2 fun x h1 h2 => by
      simp only [mem_Icc, le_min_iff] at h1 h2
      omega
  have hd' : Disjoint (Icc a b) (Icc c d) :=
    Finset.disjoint_left.2 fun x h1 h2 => by
      simp only [mem_Icc] at h1 h2
      omega
  rw [intCdf, uniformTwoRanges, real_uniformOfFinset _ _ (Icc a (min n b) ∪ Icc c (min n d)),
    card_union_of_disjoint hd, card_union_of_disjoint hd', Int.card_Icc, Int.card_Icc,
    UniformIcc.card_Icc, UniformIcc.card_Icc, UniformTwoRanges.total]
  intro x
  simp only [mem_union, mem_Icc, Set.mem_Iic, le_min_iff]
  omega

/-- `x.toNat` as a real number is `max x 0`. -/
theorem toNat_real (x : ℤ) : ((x.toNat : ℕ) : ℝ) = ((max x 0 : ℤ) : ℝ) := by
  rw [show ((x.toNat : ℕ) : ℝ) = (((x.toNat : ℕ) : ℤ) : ℝ) by norm_cast, Int.toNat_eq_max]

/-- **The CDF of `uniformTwoRanges a b c d`, piecewise** (`a ≤ b < c ≤ d`, `n₁ = b − a + 1`,
`N = n₁ + d − c + 1`): `0` below `a`, `(n − a + 1)/N` on `[a, b]`, `n₁/N` on the gap,
`(n₁ + n − c + 1)/N` on `[c, d)`, `1` from `d` on. -/
theorem intCdf_uniformTwoRanges_of_le {a b c d : ℤ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (n : ℤ) :
    intCdf (uniformTwoRanges a b c d) n =
      if n < a then 0
      else if n ≤ b then ((n : ℝ) - a + 1) / ((b - a + 1) + (d - c + 1))
      else if n < c then ((b : ℝ) - a + 1) / ((b - a + 1) + (d - c + 1))
      else if n < d then ((b : ℝ) - a + 1 + (n - c + 1)) / ((b - a + 1) + (d - c + 1))
      else 1 := by
  rw [intCdf_uniformTwoRanges hbc, UniformTwoRanges.total, Nat.cast_add, Nat.cast_add,
    UniformIcc.count_cast hab, UniformIcc.count_cast hcd, toNat_real, toNat_real]
  have hN : (0 : ℝ) < (b - a + 1) + (d - c + 1) := by
    have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h2 : (c : ℝ) ≤ d := by exact_mod_cast hcd
    linarith
  split_ifs with h1 h2 h3 h4
  · rw [max_eq_right (by omega), max_eq_right (by omega)]
    simp
  · rw [max_eq_left (by omega), max_eq_right (by omega), min_eq_left h2]
    push_cast
    ring
  · rw [max_eq_left (by omega), max_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [max_eq_left (by omega), max_eq_left (by omega), min_eq_right (by omega),
      min_eq_left (by omega)]
    push_cast
    ring
  · rw [max_eq_left (by omega), max_eq_left (by omega), min_eq_right (by omega),
      min_eq_right (by omega)]
    push_cast
    rw [div_eq_one_iff_eq hN.ne']
    ring

/-! ### The named generators -/

/-- `2^k = 2 · 2^(k−1)` in `ℝ` for `k ≥ 1`. -/
theorem two_pow_eq {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- **`uniformBits k`** (`random_unsigned_bit_chunks`): `(n + 1)/2^k` below `2^k`. -/
theorem natCdf_uniformBits (k n : ℕ) :
    natCdf (uniformBits k) n = if n < 2 ^ k then ((n : ℝ) + 1) / 2 ^ k else 1 := by
  have h1 := Nat.one_le_two_pow (n := k)
  rw [uniformBits, natCdf_uniformNatIcc_of_le (Nat.zero_le _), UniformBits.cast_top]
  split_ifs <;> try first | omega | (push_cast; ring1)
  have : (n : ℝ) + 1 = 2 ^ k := by exact_mod_cast (by omega : n + 1 = 2 ^ k)
  rw [this, div_self (by positivity)]

/-- **`uniformPositiveBits k`** (`k ≥ 1`): `n/(2^k − 1)` below `2^k`. -/
theorem natCdf_uniformPositiveBits {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    natCdf (uniformPositiveBits k) n = if n < 2 ^ k then (n : ℝ) / (2 ^ k - 1) else 1 := by
  have h2 : 2 ≤ 2 ^ k := UniformPositiveBits.two_le hk
  rw [uniformPositiveBits, natCdf_uniformNatIcc_of_le (by omega), UniformBits.cast_top]
  split_ifs <;> try first | omega | (push_cast; ring1)
  · rw [show n = 0 by omega]
    simp
  · have : (n : ℝ) = 2 ^ k - 1 := by
      rw [← UniformBits.cast_top]; exact_mod_cast (by omega : n = 2 ^ k - 1)
    have h2' : (2 : ℝ) ≤ 2 ^ k := by exact_mod_cast h2
    rw [this, div_self (by linarith)]

/-- **`positiveUnsigneds W`** (`W ≥ 1`). -/
theorem natCdf_positiveUnsigneds {W : ℕ} (hW : 1 ≤ W) (n : ℕ) :
    natCdf (positiveUnsigneds W) n = if n < 2 ^ W then (n : ℝ) / (2 ^ W - 1) else 1 :=
  natCdf_uniformPositiveBits hW n

/-- **`positiveSigneds W`** (`W ≥ 2`): `0` below `0`, `n/(2^(W−1) − 1)` below `2^(W−1)`. -/
theorem intCdf_positiveSigneds {W : ℕ} (hW : 2 ≤ W) (n : ℤ) :
    intCdf (positiveSigneds W) n =
      if n < 0 then 0 else if n < 2 ^ (W - 1) then (n : ℝ) / (2 ^ (W - 1) - 1) else 1 := by
  rw [positiveSigneds, intCdf_map_natCast, natCdf_uniformPositiveBits (by omega)]
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  split_ifs with h1 h2 h3 h3 <;> try first | rfl | omega
  · rw [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by
      rw [show ((n.toNat : ℕ) : ℝ) = (((n.toNat : ℕ) : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]]

/-- **`uniformSigned k`** (`k ≥ 1`, `K = 2^(k−1)`): `(n + K + 1)/2^k` on `[−K, K)`. -/
theorem intCdf_uniformSigned {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    intCdf (uniformSigned k) n =
      if n < -2 ^ (k - 1) then 0
      else if n < 2 ^ (k - 1) then ((n : ℝ) + 2 ^ (k - 1) + 1) / 2 ^ k else 1 := by
  rw [uniformSigned, intCdf_uniformIcc_of_le (UniformSigned.le k), two_pow_eq hk]
  split_ifs <;> try first | rfl | omega | (push_cast; ring1)
  have : (n : ℝ) = 2 ^ (k - 1) - 1 := by exact_mod_cast (by omega : n = 2 ^ (k - 1) - 1)
  rw [this]
  field_simp
  ring1

/-- **`uniformNonzeroSigned k`** (`k ≥ 2`, `K = 2^(k−1)`): `(n + K + 1)/(2^k − 1)` on `[−K, 0)`,
`(n + K)/(2^k − 1)` on `[0, K)`. -/
theorem intCdf_uniformNonzeroSigned {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    intCdf (uniformNonzeroSigned k) n =
      if n < -2 ^ (k - 1) then 0
      else if n < 0 then ((n : ℝ) + 2 ^ (k - 1) + 1) / (2 ^ k - 1)
      else if n < 2 ^ (k - 1) then ((n : ℝ) + 2 ^ (k - 1)) / (2 ^ k - 1) else 1 := by
  have h2 := UniformNonzeroSigned.two_le hk
  rw [uniformNonzeroSigned, intCdf_uniformTwoRanges_of_le (UniformNonzeroSigned.hab hk)
    UniformNonzeroSigned.hbc (by omega), two_pow_eq (by omega : 1 ≤ k)]
  split_ifs <;> first
    | rfl | omega | (push_cast; ring1)
    | (rw [show n = 0 by omega]; push_cast; ring1)
    | (have : (n : ℝ) = 2 ^ (k - 1) - 1 := by exact_mod_cast (by omega : n = 2 ^ (k - 1) - 1)
       have h4 : (4 : ℝ) ≤ 2 * 2 ^ (k - 1) := by
         rw [← two_pow_eq (by omega)]; exact UniformNonzeroSigned.four_le hk
       rw [this, eq_div_iff (by linarith)]; ring1)

/-- **`uniformBlock a j`**: `(n − a + 1)/2^j` on `[a, a + 2^j)`. -/
theorem intCdf_uniformBlock (a : ℤ) (j : ℕ) (n : ℤ) :
    intCdf (uniformBlock a j) n =
      if n < a then 0 else if n < a + 2 ^ j then ((n : ℝ) - a + 1) / 2 ^ j else 1 := by
  rw [uniformBlock, intCdf_uniformIcc_of_le (UniformBlock.le a j)]
  split_ifs <;> try first | rfl | omega | (push_cast; ring1)
  have : (n : ℝ) = a + 2 ^ j - 1 := by exact_mod_cast (by omega : n = a + 2 ^ j - 1)
  rw [this]
  field_simp
  ring1

/-- **`negativeSigneds W`** (`W ≥ 1`, `K = 2^(W−1)`): `(n + K + 1)/K` on `[−K, 0)`. -/
theorem intCdf_negativeSigneds {W : ℕ} (n : ℤ) :
    intCdf (negativeSigneds W) n =
      if n < -2 ^ (W - 1) then 0
      else if n < 0 then ((n : ℝ) + 2 ^ (W - 1) + 1) / 2 ^ (W - 1) else 1 := by
  have h1 : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
  rw [negativeSigneds, intCdf_uniformIcc_of_le (by omega)]
  split_ifs <;> try first | rfl | omega | (push_cast; ring1)
  have : (n : ℝ) = -1 := by exact_mod_cast (by omega : n = -1)
  rw [this]
  field_simp
  ring1

/-- **`naturalSigneds W`** (`K = 2^(W−1)`): `(n + 1)/K` on `[0, K)`. -/
theorem intCdf_naturalSigneds (W : ℕ) (n : ℤ) :
    intCdf (naturalSigneds W) n =
      if n < 0 then 0 else if n < 2 ^ (W - 1) then ((n : ℝ) + 1) / 2 ^ (W - 1) else 1 := by
  rw [naturalSigneds, intCdf_map_natCast, natCdf_uniformBits]
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  split_ifs with h1 h2 h3 h3 <;> try first | rfl | omega
  · rw [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by
      rw [show ((n.toNat : ℕ) : ℝ) = (((n.toNat : ℕ) : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]]

/-- **`signedBitChunks W c`** (`1 ≤ W`): the CDF of `uniformBits c` cast for `c < W`, of
`uniformSigned W` otherwise. -/
theorem intCdf_signedBitChunks {W c : ℕ} (hW : 1 ≤ W) (n : ℤ) :
    intCdf (signedBitChunks W c) n =
      if c < W then (if n < 0 then 0 else if n < 2 ^ c then ((n : ℝ) + 1) / 2 ^ c else 1)
      else if n < -2 ^ (W - 1) then 0
      else if n < 2 ^ (W - 1) then ((n : ℝ) + 2 ^ (W - 1) + 1) / 2 ^ W else 1 := by
  unfold signedBitChunks
  by_cases hc : c < W
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have := intCdf_naturalSigneds (c + 1) n
    rwa [naturalSigneds, Nat.add_sub_cancel] at this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact intCdf_uniformSigned hW n

/-- **`highestBitSetUnsigneds W`** (`W ≥ 1`, `K = 2^(W−1)`): `(n − K + 1)/K` on `[K, 2^W)`. -/
theorem natCdf_highestBitSetUnsigneds {W : ℕ} (hW : 1 ≤ W) (n : ℕ) :
    natCdf (highestBitSetUnsigneds W) n =
      if n < 2 ^ (W - 1) then 0
      else if n < 2 ^ W then ((n : ℝ) - 2 ^ (W - 1) + 1) / 2 ^ (W - 1) else 1 := by
  have hp : 2 ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 := Nat.one_le_two_pow (n := W - 1)
  rw [highestBitSetUnsigneds, natCdf_uniformNatIcc_of_le (by omega), UniformBits.cast_top,
    two_pow_eq hW]
  split_ifs <;> try first | omega | (push_cast; ring1)
  have : (n : ℝ) = 2 * 2 ^ (W - 1) - 1 := by
    rw [← two_pow_eq hW, ← UniformBits.cast_top]; exact_mod_cast (by omega : n = 2 ^ W - 1)
  rw [this]
  field_simp
  ring1

end Cdf

end Azurite.Probability
