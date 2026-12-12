/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Basic
public import Azurite.Probability.GeometricNonzeroSigned
public import Azurite.Probability.GeometricSigneds
public import Azurite.Probability.GeometricNonzeroSigneds
public import Azurite.Probability.GeometricSpecialCases

@[expose] public section

/-!
# CDFs of the geometric distributions

With `ρ = ratio μ = μ/(1 + μ)`:

* `geometricZero μ`: `1 − ρ^(n+1)`; `geometricPos μ`: `1 − ρ'^n` (`ρ' = ratio (μ − 1)`), `0` at `0`;
* `geometricSymm u`: `u ρ^(−n−1)/(1 + 2u)` for `n < 0`, `1 − u ρ^n/(1 + 2u)` for `n ≥ 0`;
* `geometricNonzeroSigned m`: `ρ'^(−n−1)/2` for `n < 0`, `1 − ρ'^n/2` for `n ≥ 0`;
* `geometricUnsignedRange a b m` (`a < b`): `(1 − ρₐ^min(n+1−a, b−a))/(1 − Q)` from `a` on,
  `ρₐ = ratio (m − a)`, `Q = ρₐ^(b−a)`; `geometricUnsigneds`, `geometricPositiveUnsigneds`;
* `geometricSignedRange a b m`, in its three forms (`0 ≤ a`: the unsigned range cast;
  `b ≤ 1`: the negated unsigned range on `[1 − b, 1 − a)`; `a < 0 < 1 < b`: two geometric tails
  over the normalizer `D`); `geometricSigneds`, and the natural, positive and negative signeds;
* `geometricNonzeroSignedRange a b m` (`a ≤ −1`, `1 ≤ b`): the negative weight plus a truncated
  geometric CDF on the positive side, a truncated geometric tail on the negative side;
  `geometricNonzeroSigneds`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

namespace Cdf

open GeometricZero

/-- `Iic n` is the complement of `{x | n + 1 ≤ x}`. -/
theorem intCdf_eq_one_sub (η : Measure ℤ) [IsProbabilityMeasure η] (n : ℤ) :
    intCdf η n = 1 - η.real {x | n + 1 ≤ x} := by
  rw [show {x : ℤ | n + 1 ≤ x} = Set.Ioi n by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; omega,
    measureReal_Ioi_int]
  ring

/-- **`geometricZero μ`**: `P(X ≤ n) = 1 − ρ^(n+1)`. -/
theorem natCdf_geometricZero (μ : ℝ≥0) (n : ℕ) :
    natCdf (geometricZero μ) n = 1 - ratio μ ^ (n + 1) :=
  GeometricZero.measureReal_le n

/-- **`geometricPos μ`**: `0` at `0`, `1 − ρ'^n` from `1` on, `ρ' = ratio (μ − 1)`. -/
theorem natCdf_geometricPos (μ : ℝ≥0) (n : ℕ) :
    natCdf (geometricPos μ) n = if n = 0 then 0 else 1 - ratio (μ - 1) ^ n := by
  rw [geometricPos, natCdf_map_add, natCdf_geometricZero]
  split_ifs with h1 h2 h2 <;> try first | rfl | omega
  rw [Nat.sub_add_cancel (by omega)]

/-! ### Symmetric and nonzero symmetric -/

/-- `P(X ≥ j + 1) = u ρ^j/(1 + 2u)` for the symmetric geometric distribution. -/
theorem geometricSymm_ge_succ (u : ℝ≥0) (j : ℕ) :
    (geometricSymm u).real {n | (j : ℤ) + 1 ≤ n} = u * ratio u ^ j / (1 + 2 * u) := by
  have h2 := GeometricSymm.one_add_two_pos u
  have h1 := one_add_pos u
  rw [← integral_indicator_one MeasurableSet.of_discrete, GeometricSymm.integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n => symmProb u n * ({n | (j : ℤ) + 1 ≤ n} : Set ℤ).indicator 1 n with hF
  have hpos : HasSum (fun k : ℕ => F k) (u * ratio u ^ j / (1 + 2 * u)) := by
    refine (hasSum_nat_add_iff' (j + 1)).mp ?_
    have hz : ∑ i ∈ range (j + 1), F i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := mem_range.mp hi
        simp only [hF]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
    rw [hz, sub_zero]
    have hg := (hasSum_geometric_of_lt_one (ratio_nonneg u) (ratio_lt_one u)).mul_left
      (ratio u ^ (j + 1) / (1 + 2 * u))
    convert hg using 1
    · funext k
      simp only [hF, symmProb, Int.natAbs_natCast]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; push_cast; omega), Pi.one_apply,
        pow_add]
      ring
    · have hρ : ratio u * (1 + (u : ℝ)) = u := by unfold ratio; field_simp
      rw [GeometricUnsignedRange.one_sub_ratio, one_div, inv_inv,
        show ratio u ^ (j + 1) / (1 + 2 * (u : ℝ)) * (1 + u) =
          ratio u ^ j * (ratio u * (1 + u)) / (1 + 2 * u) by ring, hρ]
      ring
  have hneg : HasSum (fun k : ℕ => F (-((k : ℤ) + 1))) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [add_zero] at this

/-- `P(X ≤ −(j + 1)) = u ρ^j/(1 + 2u)` for the symmetric geometric distribution. -/
theorem geometricSymm_le_neg_succ (u : ℝ≥0) (j : ℕ) :
    (geometricSymm u).real {n | n ≤ -((j : ℤ) + 1)} = u * ratio u ^ j / (1 + 2 * u) := by
  have h2 := GeometricSymm.one_add_two_pos u
  have h1 := one_add_pos u
  rw [← integral_indicator_one MeasurableSet.of_discrete, GeometricSymm.integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n => symmProb u n * ({n | n ≤ -((j : ℤ) + 1)} : Set ℤ).indicator 1 n
    with hF
  have hpos : HasSum (fun k : ℕ => F k) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have hneg : HasSum (fun k : ℕ => F (-((k : ℤ) + 1))) (u * ratio u ^ j / (1 + 2 * u)) := by
    refine (hasSum_nat_add_iff' j).mp ?_
    have hz : ∑ i ∈ range j, F (-((i : ℤ) + 1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := mem_range.mp hi
        simp only [hF]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
    rw [hz, sub_zero]
    have hg := (hasSum_geometric_of_lt_one (ratio_nonneg u) (ratio_lt_one u)).mul_left
      (ratio u ^ (j + 1) / (1 + 2 * u))
    convert hg using 1
    · funext k
      simp only [hF, symmProb, GeometricSymm.natAbs_neg_succ]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; push_cast; omega), Pi.one_apply,
        show k + j + 1 = k + (j + 1) by ring, pow_add]
      ring
    · have hρ : ratio u * (1 + (u : ℝ)) = u := by unfold ratio; field_simp
      rw [GeometricUnsignedRange.one_sub_ratio, one_div, inv_inv,
        show ratio u ^ (j + 1) / (1 + 2 * (u : ℝ)) * (1 + u) =
          ratio u ^ j * (ratio u * (1 + u)) / (1 + 2 * u) by ring, hρ]
      ring
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [zero_add] at this

/-- **`geometricSymm u`**: `u ρ^(−n−1)/(1 + 2u)` for `n < 0`, `1 − u ρ^n/(1 + 2u)` for `n ≥ 0`. -/
theorem intCdf_geometricSymm (u : ℝ≥0) (n : ℤ) :
    intCdf (geometricSymm u) n =
      if n < 0 then u * ratio u ^ (-n - 1).toNat / (1 + 2 * u)
      else 1 - u * ratio u ^ n.toNat / (1 + 2 * u) := by
  split_ifs with h
  · rw [← geometricSymm_le_neg_succ, intCdf]
    congr 1
    ext x
    change x ≤ n ↔ x ≤ _
    omega
  · rw [intCdf_eq_one_sub, ← geometricSymm_ge_succ]
    congr 3
    ext x
    omega

/-- **`geometricNonzeroSigned m`**: `ρ'^(−n−1)/2` for `n < 0`, `1 − ρ'^n/2` for `n ≥ 0`,
`ρ' = ratio (m − 1)`. -/
theorem intCdf_geometricNonzeroSigned (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricNonzeroSigned m) n =
      if n < 0 then ratio (m - 1) ^ (-n - 1).toNat / 2 else 1 - ratio (m - 1) ^ n.toNat / 2 := by
  split_ifs with h
  · rw [← GeometricNonzeroSigned.measureReal_le, intCdf]
    congr 1
    ext x
    change x ≤ n ↔ x ≤ _
    omega
  · rw [intCdf_eq_one_sub, ← GeometricNonzeroSigned.measureReal_ge]
    congr 3
    ext x
    omega

/-! ### Truncated ranges -/

open GeometricUnsignedRange in
/-- **`geometricUnsignedRange a b m`** (`a < b`): `0` below `a`, then
`(1 − ρₐ^min(n + 1 − a, b − a))/(1 − Q)`, `ρₐ = ratio (m − a)`, `Q = ρₐ^(b−a)`. -/
theorem natCdf_geometricUnsignedRange {a b : ℕ} (h : a < b) (m : ℝ≥0) (n : ℕ) :
    natCdf (geometricUnsignedRange a b m) n =
      if n < a then 0
      else (1 - ratio (rangeOffset a m) ^ min (n + 1 - a) (b - a)) / (1 - wrapRatio a b m) := by
  split_ifs with hn
  · have h0 := GeometricUnsignedRange.measureReal_lt (m := m) h 0
    rw [min_eq_left (Nat.zero_le _), pow_zero, sub_self, zero_div] at h0
    refine le_antisymm ?_ (natCdf_nonneg n)
    rw [natCdf, ← h0]
    exact measureReal_mono fun x hx => by
      change x ≤ n at hx
      change x < a + 0
      omega
  · rw [natCdf, ← GeometricUnsignedRange.measureReal_lt h]
    congr 1
    ext x
    change x ≤ n ↔ x < a + (n + 1 - a)
    omega

open GeometricUnsignedRange GeometricUnsigneds in
/-- **`geometricUnsigneds W m`** (`geometric_random_unsigneds`):
`(1 − ρ^min(n + 1, 2^W))/(1 − ρ^(2^W))`. -/
theorem natCdf_geometricUnsigneds (W : ℕ) (m : ℝ≥0) (n : ℕ) :
    natCdf (geometricUnsigneds W m) n =
      (1 - ratio m ^ min (n + 1) (2 ^ W)) / (1 - ratio m ^ 2 ^ W) := by
  rw [geometricUnsigneds, natCdf_geometricUnsignedRange GeometricUnsigneds.lt,
    ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt_zero n)), rangeOffset_eq', wrapRatio_eq,
    Nat.sub_zero, Nat.sub_zero]

open GeometricUnsignedRange in
/-- **`geometricPositiveUnsigneds W m`** (`W ≥ 1`): `0` at `0`, then
`(1 − ρ'^min(n, 2^W − 1))/(1 − ρ'^(2^W − 1))`, `ρ' = ratio (m − 1)`. -/
theorem natCdf_geometricPositiveUnsigneds {W : ℕ} (hW : 1 ≤ W) (m : ℝ≥0) (n : ℕ) :
    natCdf (geometricPositiveUnsigneds W m) n =
      if n = 0 then 0
      else (1 - ratio (m - 1) ^ min n (2 ^ W - 1)) / (1 - ratio (m - 1) ^ (2 ^ W - 1)) := by
  rw [geometricPositiveUnsigneds, natCdf_geometricUnsignedRange (GeometricPositiveUnsigneds.lt hW),
    wrapRatio, GeometricNonzeroSignedRange.rangeOffset_one]
  split_ifs <;> first | rfl | omega

/-! ### Signed ranges -/

open GeometricUnsignedRange GeometricSignedRange

/-- **`geometricSignedRange a b m` for `0 ≤ a < b`**: the unsigned range on `ℤ`. -/
theorem intCdf_geometricSignedRange_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (m : ℝ≥0)
    (n : ℤ) :
    intCdf (geometricSignedRange a b m) n =
      if n < a then 0
      else (1 - ratio (rangeOffset a.toNat m) ^ min (n + 1 - a).toNat (b - a).toNat) /
        (1 - wrapRatio a.toNat b.toNat m) := by
  rw [nonneg_eq ha, intCdf_map_natCast, natCdf_geometricUnsignedRange (by omega)]
  split_ifs <;> try first | rfl | omega
  rw [show n.toNat + 1 - a.toNat = (n + 1 - a).toNat by omega,
    show b.toNat - a.toNat = (b - a).toNat by omega]

/-- **`geometricSignedRange a b m` for `a < b ≤ 1`, `a < 0`**: the negated unsigned range on
`[1 − b, 1 − a)`: `1` from `b − 1` on, `(ρ^min(b − n − 1, b − a) − Q)/(1 − Q)` below,
`ρ = ratio (m − (1 − b))`, `Q = ρ^(b−a)`. -/
theorem intCdf_geometricSignedRange_of_le_one {a b : ℤ} (ha : a < 0) (hb : b ≤ 1) (hab : a < b)
    (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricSignedRange a b m) n =
      if b - 1 ≤ n then 1
      else (ratio (rangeOffset (1 - b).toNat m) ^ min (b - n - 1).toNat (b - a).toNat -
          wrapRatio (1 - b).toNat (1 - a).toNat m) /
        (1 - wrapRatio (1 - b).toNat (1 - a).toNat m) := by
  have h' : (1 - b).toNat < (1 - a).toNat := by omega
  have := GeometricUnsignedRange.isProbabilityMeasure (m := m) h'
  have hQ := wrapRatio_lt_one (m := m) h'
  rw [nonpos_eq ha hb, intCdf_map_neg_natCast, natCdf_geometricUnsignedRange h']
  split_ifs <;> try first | rfl | omega | ring1
  rw [show (-n - 1).toNat + 1 - (1 - b).toNat = (b - n - 1).toNat by omega,
    show (1 - a).toNat - (1 - b).toNat = (b - a).toNat by omega]
  field_simp
  ring

/-- The normalizer is unchanged by the reflection `[a, b) ↦ [1 − b, 1 − a)`. -/
theorem mixedDen_reflect (a b : ℤ) (m : ℝ≥0) : mixedDen (1 - b) (1 - a) m = mixedDen a b m := by
  rw [mixedDen, mixedDen, show 1 - (1 - b) = b by ring]
  ring

/-- **`geometricSignedRange a b m` for `a < 0 < 1 < b`**: `(ρ^min(−n, 1 − a) − ρ^(1−a))/D` for
`n < 0`, `1 − (ρ^min(n + 1, b) − ρ^b)/D` for `n ≥ 0` (`ρ = ratio m`, `D = mixedDen a b m`). -/
theorem intCdf_geometricSignedRange_mixed {a b : ℤ} (ha : a < 0) (hb : 1 < b) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricSignedRange a b m) n =
      if n < 0 then (ratio m ^ min (-n).toNat (1 - a).toNat - ratio m ^ (1 - a).toNat) /
        mixedDen a b m
      else 1 - (ratio m ^ min (n + 1).toNat b.toNat - ratio m ^ b.toNat) / mixedDen a b m := by
  have := isProbabilityMeasure_mixed (m := m) ha hb
  split_ifs with hn
  · have hmap : intCdf (geometricSignedRange a b m) n =
        ((geometricSignedRange a b m).map fun x => -x).real {x | (((-n).toNat : ℕ) : ℤ) ≤ x} := by
      rw [intCdf, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      congr 2
      ext x
      change x ≤ n ↔ (((-n).toNat : ℕ) : ℤ) ≤ -x
      omega
    rw [hmap, map_neg_mixed ha hb, measureReal_ge_mixed (by omega) (by omega) _ (by omega),
      mixedDen_reflect]
  · rw [intCdf_eq_one_sub, show {x : ℤ | n + 1 ≤ x} = {x | (((n + 1).toNat : ℕ) : ℤ) ≤ x} by
        ext x; change _ ≤ x ↔ _ ≤ x; omega,
      measureReal_ge_mixed ha hb _ (by omega)]

/-- **`geometricSigneds W m`** (`geometric_random_signeds`, `W ≥ 2`, `K = 2^(W−1)`): the mixed
form on `[−K, K)`. -/
theorem intCdf_geometricSigneds {W : ℕ} (hW : 2 ≤ W) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricSigneds W m) n =
      if n < 0 then (ratio m ^ min (-n).toNat (2 ^ (W - 1) + 1) - ratio m ^ (2 ^ (W - 1) + 1)) /
        mixedDen (-2 ^ (W - 1)) (2 ^ (W - 1)) m
      else 1 - (ratio m ^ min (n + 1).toNat (2 ^ (W - 1)) - ratio m ^ 2 ^ (W - 1)) /
        mixedDen (-2 ^ (W - 1)) (2 ^ (W - 1)) m := by
  rw [geometricSigneds, intCdf_geometricSignedRange_mixed (GeometricSigneds.ha hW)
    (GeometricSigneds.hb hW), toNat_pow,
    show (1 - -(2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) + 1 by
      rw [show (1 - -(2 : ℤ) ^ (W - 1)) = ((2 ^ (W - 1) + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]]

/-- **`geometricNaturalSigneds W m`** (`K = 2^(W−1)`): `(1 − ρ^min(n + 1, K))/(1 − ρ^K)` from `0`
on. -/
theorem intCdf_geometricNaturalSigneds (W : ℕ) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricNaturalSigneds W m) n =
      if n < 0 then 0
      else (1 - ratio m ^ min (n + 1).toNat (2 ^ (W - 1))) / (1 - ratio m ^ 2 ^ (W - 1)) := by
  rw [geometricNaturalSigneds_eq, intCdf_map_natCast, natCdf_geometricUnsigneds]
  split_ifs <;> first | rfl | rw [show n.toNat + 1 = (n + 1).toNat by omega]

/-- **`geometricPositiveSigneds W m`** (`W ≥ 2`, `K = 2^(W−1)`, `ρ' = ratio (m − 1)`):
`(1 − ρ'^min(n, K − 1))/(1 − ρ'^(K − 1))` from `1` on. -/
theorem intCdf_geometricPositiveSigneds {W : ℕ} (hW : 2 ≤ W) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricPositiveSigneds W m) n =
      if n < 1 then 0
      else (1 - ratio (m - 1) ^ min n.toNat (2 ^ (W - 1) - 1)) /
        (1 - ratio (m - 1) ^ (2 ^ (W - 1) - 1)) := by
  have h2 := GeometricSigneds.two_le hW
  rw [geometricPositiveSigneds, intCdf_geometricSignedRange_of_nonneg (by norm_num) (by omega),
    wrapRatio, show Int.toNat 1 = 1 from rfl, GeometricNonzeroSignedRange.rangeOffset_one,
    toNat_pow,
    show ((2 : ℤ) ^ (W - 1) - 1).toNat = 2 ^ (W - 1) - 1 by
      rw [show (2 : ℤ) ^ (W - 1) - 1 = ((2 ^ (W - 1) - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl, Int.toNat_natCast]]
  split_ifs <;> first | rfl | rw [show (n + 1 - 1).toNat = n.toNat by omega]

/-- **`geometricNegativeSigneds W m`** (`K = 2^(W−1)`, `ρ' = ratio (m − 1)`): `1` from `−1` on,
`(ρ'^min(−n − 1, K) − ρ'^K)/(1 − ρ'^K)` below. -/
theorem intCdf_geometricNegativeSigneds (W : ℕ) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricNegativeSigneds W m) n =
      if -1 ≤ n then 1
      else (ratio (m - 1) ^ min (-n - 1).toNat (2 ^ (W - 1)) - ratio (m - 1) ^ 2 ^ (W - 1)) /
        (1 - ratio (m - 1) ^ 2 ^ (W - 1)) := by
  have h1 : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
  rw [geometricNegativeSigneds, intCdf_geometricSignedRange_of_le_one (by omega) (by norm_num)
    (by omega), wrapRatio, show (1 - (0 : ℤ)).toNat = 1 by rfl,
    GeometricNonzeroSignedRange.rangeOffset_one,
    show (1 - -(2 : ℤ) ^ (W - 1)).toNat - 1 = 2 ^ (W - 1) by
      rw [show (1 - -(2 : ℤ) ^ (W - 1)) = ((2 ^ (W - 1) + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast, Nat.add_sub_cancel],
    show (0 - -(2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) by
      rw [zero_sub, neg_neg, toNat_pow]]
  split_ifs <;> first | rfl | omega | rw [show (0 - n - 1).toNat = (-n - 1).toNat by omega]

/-! ### Nonzero signed ranges -/

open GeometricNonzeroSignedRange

/-- The normalizer is unchanged by the reflection `[a, b] ↦ [−b, −a]`. -/
theorem nzRangeDen_reflect (a b : ℤ) (m : ℝ≥0) : nzRangeDen (-b) (-a) m = nzRangeDen a b m := by
  rw [nzRangeDen, nzRangeDen, neg_neg]
  ring

/-- **`geometricNonzeroSignedRange a b m`** (`a ≤ −1`, `1 ≤ b`, `ρ' = ratio (m − 1)`,
`D = nzRangeDen a b m`): `(ρ'^min(−n − 1, −a) − ρ'^(−a))/D` for `n < 0`, and
`w₋ + (1 − ρ'^min(n, b))/D` for `n ≥ 0`, `w₋ = (1 − ρ'^(−a))/D`. -/
theorem intCdf_geometricNonzeroSignedRange {a b : ℤ} (ha : a ≤ -1) (hb : 1 ≤ b) (m : ℝ≥0)
    (n : ℤ) :
    intCdf (geometricNonzeroSignedRange a b m) n =
      if n < 0 then (ratio (m - 1) ^ min (-n - 1).toNat (-a).toNat - ratio (m - 1) ^ (-a).toNat) /
        nzRangeDen a b m
      else negWeight a b m + (1 - ratio (m - 1) ^ min n.toNat b.toNat) / nzRangeDen a b m := by
  have := GeometricNonzeroSignedRange.isProbabilityMeasure (m := m) ha hb
  split_ifs with hn
  · have hmap : intCdf (geometricNonzeroSignedRange a b m) n =
        ((geometricNonzeroSignedRange a b m).map fun x => -x).real
          {x | (((-n : ℤ) : ℝ)) ≤ intVal x} := by
      rw [intCdf, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      congr 2
      ext x
      simp only [Set.mem_Iic, Set.mem_preimage, Set.mem_ofPred_eq, intVal, Int.cast_neg]
      constructor
      · intro h; exact_mod_cast (by omega : -n ≤ -x)
      · intro h; have : -n ≤ -x := by exact_mod_cast h
        omega
    have ht : (0 : ℝ) < ((-n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < -n)
    rw [hmap, map_neg ha hb, measureReal_ge_of_pos (by omega) (by omega) ht, nzRangeDen_reflect,
      show ⌈((-n : ℤ) : ℝ)⌉₊ - 1 = (-n - 1).toNat by
        rw [show ((-n : ℤ) : ℝ) = (((-n).toNat : ℕ) : ℝ) by
          rw [show (((-n).toNat : ℕ) : ℝ) = ((((-n).toNat : ℕ) : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)], Nat.ceil_natCast]
        omega]
  · have ht : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (not_lt.1 hn)
    rw [intCdf, ← show {x : ℤ | intVal x ≤ (n : ℝ)} = Set.Iic n by
        ext x; simp only [Set.mem_ofPred_eq, intVal, Set.mem_Iic, Int.cast_le],
      measureReal_le_of_nonneg ha hb ht,
      show ⌊(n : ℝ)⌋₊ = n.toNat by
        rw [show (n : ℝ) = ((n.toNat : ℕ) : ℝ) by
          rw [show ((n.toNat : ℕ) : ℝ) = (((n.toNat : ℕ) : ℤ) : ℝ) by norm_cast,
            Int.toNat_of_nonneg (by omega)], Nat.floor_natCast]]

/-- **`geometricNonzeroSigneds W m`** (`geometric_random_nonzero_signeds`, `W ≥ 2`,
`K = 2^(W−1)`): the nonzero signed range on `[−K, K − 1]`. -/
theorem intCdf_geometricNonzeroSigneds {W : ℕ} (hW : 2 ≤ W) (m : ℝ≥0) (n : ℤ) :
    intCdf (geometricNonzeroSigneds W m) n =
      if n < 0 then (ratio (m - 1) ^ min (-n - 1).toNat (2 ^ (W - 1)) -
          ratio (m - 1) ^ 2 ^ (W - 1)) / nzRangeDen (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
      else negWeight (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m +
        (1 - ratio (m - 1) ^ min n.toNat (2 ^ (W - 1) - 1)) /
          nzRangeDen (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m := by
  rw [geometricNonzeroSigneds, intCdf_geometricNonzeroSignedRange (GeometricNonzeroSigneds.ha hW)
    (GeometricNonzeroSigneds.hb hW), GeometricNonzeroSigneds.toNat_neg_a,
    GeometricNonzeroSigneds.toNat_b]

end Cdf

end Azurite.Probability
