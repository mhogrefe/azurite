/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Geometric
public import Azurite.Probability.RandomPositiveNaturals
public import Azurite.Probability.RandomNaturalRangeToInfinity
public import Azurite.Probability.RandomNaturalRange

@[expose] public section

/-!
# CDFs of the random naturals

All these generators pick a bit length and then a natural uniformly among those allowed, so the
CDF is linear inside each binade.  With `B = Nat.size n`:

* `randomNaturalsWithBits ν` (any bit-length law `ν`): `F_ν(B − 1) + (n + 1 − 2^(B−1)) ν{B}/2^(B−1)`
  (`natCdf_randomNaturalsWithBits`, valid for all `n`, also `n = 0`);
* `randomNaturals m`: `1 − ρ^max(B,1) + (n + 1 − 2^(B−1)) ρ^B/((1 + m) 2^(B−1))`, `ρ = ratio m`;
* `randomPositiveNaturals m`: `1 − ρ'^(B−1) + (n + 1 − 2^(B−1)) ρ'^(B−1)/((1 + (m − 1)) 2^(B−1))`,
  `ρ' = ratio (m − 1)` (`0` at `n = 0`);
* `randomNaturalRangeToInfinity a m` (`A = Nat.size a`, `μ = m − A`, `ρ = ratio μ`): `0` below `a`,
  `(n + 1 − a)/((1 + μ)(2^A − a))` on `[a, 2^A)`, and
  `1 − ρ^(k+1) + (n + 1 − 2^(A+k)) ρ^(k+1)/((1 + μ) 2^(A+k))` with `k = B − A − 1` above;
* `randomNaturalInclusiveRange a b m`: on `[a, b)` the block `j = B − A`, at
  `F_j + (n + 1 − lo_j) p_j/#block_j` (`natRangeBitsCdf`, `natRangeBitsProb`); `randomNaturalRange`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

namespace Cdf

open GeometricZero

/-- `2^(size n − 1) ≤ n < 2^(size n)` for `n ≠ 0`. -/
theorem size_bounds {n : ℕ} (hn : n ≠ 0) :
    2 ^ (Nat.size n - 1) ≤ n ∧ n < 2 ^ (Nat.size n - 1 + 1) := by
  have hs : 0 < Nat.size n := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
  rw [Nat.sub_add_cancel hs]
  exact ⟨Nat.lt_size.1 (by omega), Nat.lt_size_self n⟩

/-- **The CDF of `randomNaturalsWithBits ν`** for any bit-length law `ν`, with `B = size n`:
`P(X ≤ n) = F_ν(B − 1) + (n + 1 − 2^(B−1)) ν{B}/2^(B−1)`. -/
theorem natCdf_randomNaturalsWithBits (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    natCdf (randomNaturalsWithBits ν) n =
      natCdf ν (Nat.size n - 1) +
        ((n : ℝ) + 1 - 2 ^ (Nat.size n - 1)) * (ν.real {Nat.size n} / 2 ^ (Nat.size n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Set.Iic (0 : ℕ) = {0} := by ext x; simp
    rw [natCdf, natCdf, h0, measureReal_def, measureReal_def,
      RandomNaturalsWithBits.measure_singleton, Nat.size_zero, Nat.zero_sub, pow_zero, div_one]
    simp only [h0, Nat.cast_zero, zero_add, pow_zero, sub_self, zero_mul, add_zero]
  obtain ⟨h1, h2⟩ := size_bounds hn.ne'
  set j := Nat.size n - 1 with hj
  have hs : Nat.size n = j + 1 := by have := Nat.size_pos.2 hn; omega
  have h := RandomNaturalsWithBits.measureReal_lt_of_bits (ν := ν) j (n + 1 - 2 ^ j)
    (by rw [pow_succ] at h2; omega)
  rw [show {x : ℕ | x < 2 ^ j + (n + 1 - 2 ^ j)} = Set.Iic n by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega,
    show {b : ℕ | j + 1 ≤ b} = Set.Ioi j by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; omega,
    measureReal_Ioi_nat, Nat.cast_sub (by omega)] at h
  rw [natCdf, h, hs]
  push_cast
  ring

/-- **`randomNaturals m`** (`random_naturals`), `B = size n`, `ρ = ratio m`. -/
theorem natCdf_randomNaturals (m : ℝ≥0) (n : ℕ) :
    natCdf (randomNaturals m) n =
      1 - ratio m ^ (Nat.size n - 1 + 1) +
        ((n : ℝ) + 1 - 2 ^ (Nat.size n - 1)) *
          (ratio m ^ Nat.size n / ((1 + m) * 2 ^ (Nat.size n - 1))) := by
  rw [randomNaturals, natCdf_randomNaturalsWithBits, natCdf_geometricZero, measureReal_def,
    GeometricZero.measure_singleton, ENNReal.toReal_ofReal (by
      have := ratio_nonneg m; have := one_add_pos m; positivity), div_div]

/-- **`randomPositiveNaturals m`** (`random_positive_naturals`), `B = size n`,
`ρ' = ratio (m − 1)`; the value at `n = 0` is `0`. -/
theorem natCdf_randomPositiveNaturals (m : ℝ≥0) (n : ℕ) :
    natCdf (randomPositiveNaturals m) n =
      1 - ratio (m - 1) ^ (Nat.size n - 1) +
        ((n : ℝ) + 1 - 2 ^ (Nat.size n - 1)) *
          (ratio (m - 1) ^ (Nat.size n - 1) /
            ((1 + ((m - 1 : ℝ≥0) : ℝ)) * 2 ^ (Nat.size n - 1))) := by
  rw [randomPositiveNaturals, natCdf_randomNaturalsWithBits, natCdf_geometricPos]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : Nat.size n = Nat.size n - 1 + 1 := by have := Nat.size_pos.2 hn; omega
  rw [hs, RandomPositiveNaturals.bits_real_singleton_succ, Nat.add_sub_cancel, div_div]
  split_ifs with h0
  · rw [h0]
    simp
  · rfl

/-! ### Range to infinity -/

/-- **`randomNaturalRangeToInfinity a m`** (`random_natural_range_to_infinity`), `A = size a`,
`μ = m − A`, `ρ = ratio μ`: `0` below `a`; `(n + 1 − a)/((1 + μ)(2^A − a))` on `[a, 2^A)`; and with
`k = size n − A − 1` above, `1 − ρ^(k+1) + (n + 1 − 2^(A+k)) ρ^(k+1)/((1 + μ) 2^(A+k))`. -/
theorem natCdf_randomNaturalRangeToInfinity (a : ℕ) (m : ℝ≥0) (n : ℕ) :
    natCdf (randomNaturalRangeToInfinity a m) n =
      if n < a then 0
      else if n < 2 ^ Nat.size a then
        ((n : ℝ) + 1 - a) / ((1 + (excessBits a m : ℝ)) * (2 ^ Nat.size a - a))
      else 1 - ratio (excessBits a m) ^ (Nat.size n - Nat.size a - 1 + 1) +
        ((n : ℝ) + 1 - 2 ^ (Nat.size n - Nat.size a - 1 + Nat.size a)) *
          (ratio (excessBits a m) ^ (Nat.size n - Nat.size a - 1 + 1) /
            ((1 + (excessBits a m : ℝ)) * 2 ^ (Nat.size n - Nat.size a - 1 + Nat.size a))) := by
  split_ifs with h1 h2
  · refine le_antisymm ?_ (natCdf_nonneg n)
    rw [natCdf, measureReal_def, measure_mono_null (fun x hx => by
        change x ≤ n at hx; change x < a; omega) RandomNaturalRangeToInfinity.measure_lt,
      ENNReal.toReal_zero]
  · have h := RandomNaturalRangeToInfinity.measureReal_lt_first (a := a) (m := m) (n + 1 - a)
      (by omega)
    rw [show {x : ℕ | x < a + (n + 1 - a)} = Set.Iic n by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega, Nat.cast_sub (by omega)] at h
    rw [natCdf, h]
    push_cast
    ring
  · have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := Nat.size a); omega
    obtain ⟨hb1, hb2⟩ := size_bounds hn
    have hsa : Nat.size a + 1 ≤ Nat.size n := by
      have : Nat.size a < Nat.size n := Nat.lt_size.2 (by omega)
      omega
    set k := Nat.size n - Nat.size a - 1 with hk
    have he : Nat.size n - 1 = k + Nat.size a := by omega
    rw [he] at hb1 hb2
    have h := RandomNaturalRangeToInfinity.measureReal_lt_of_bits (a := a) (m := m) k
      (n + 1 - 2 ^ (k + Nat.size a)) (by rw [pow_succ] at hb2; omega)
    rw [show {x : ℕ | x < 2 ^ (k + Nat.size a) + (n + 1 - 2 ^ (k + Nat.size a))} = Set.Iic n by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega, Nat.cast_sub (by omega)] at h
    rw [natCdf, h]
    push_cast
    ring

/-! ### Bounded ranges -/

open RandomNaturalInclusiveRange

/-- **`randomNaturalInclusiveRange a b m`** (`random_natural_inclusive_range`, `a ≤ b`): `0` below
`a`, `1` from `b` on, and in between, with `j = size n − size a` the block of `n`,
`F_j + (n + 1 − lo_j) p_j/#block_j`. -/
theorem natCdf_randomNaturalInclusiveRange {a b : ℕ} (h : a ≤ b) (m : ℝ≥0) (n : ℕ) :
    natCdf (randomNaturalInclusiveRange a b m) n =
      if n < a then 0
      else if b ≤ n then 1
      else natRangeBitsCdf a b m (Nat.size n - Nat.size a) +
        ((n : ℝ) + 1 - natRangeLo a (Nat.size n - Nat.size a)) *
          (natRangeBitsProb a b m (Nat.size n - Nat.size a) /
            #(natRangeBlock a b (Nat.size n - Nat.size a))) := by
  have := isProbabilityMeasure (m := m) h
  split_ifs with h1 h2
  · have h0 := real_lt_lo (m := m) h (j := 0) (Nat.zero_le _)
    rw [natRangeBitsCdf_zero] at h0
    refine le_antisymm ?_ (natCdf_nonneg n)
    rw [natCdf, ← h0]
    exact measureReal_mono fun x hx => by
      change x ≤ n at hx
      change x < natRangeLo a 0
      simp only [natRangeLo]
      omega
  · refine le_antisymm (natCdf_le_one n) ?_
    have h3 := measure_compl (m := m) h
    rw [natCdf, ← ENNReal.toReal_one, measureReal_def, ← h3]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => by
      change x ≤ n
      have := hx.2
      omega)
  · set j := Nat.size n - Nat.size a with hj
    have hsz : Nat.size a ≤ Nat.size n := Nat.size_le_size (by omega)
    have hmem : n ∈ natRangeBlock a b j := mem_natRangeBlock.2 ⟨⟨by omega, by omega⟩, by omega⟩
    have hjo : j < natRangeOrders a b := by
      have := Nat.size_le_size (show n ≤ b by omega)
      unfold natRangeOrders
      omega
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hmem
    have hb := real_lt_block (m := m) h hjo (n + 1 - natRangeLo a j)
      (by rw [card_natRangeBlock]; omega)
    rw [show {x : ℕ | x < natRangeLo a j + (n + 1 - natRangeLo a j)} = Set.Iic n by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega, Nat.cast_sub (by omega)] at hb
    rw [natCdf, hb]
    push_cast
    ring

/-- **`randomNaturalRange a b m`** (`random_natural_range`, `a < b`): the inclusive range on
`[a, b − 1]`. -/
theorem natCdf_randomNaturalRange {a b : ℕ} (h : a < b) (m : ℝ≥0) (n : ℕ) :
    natCdf (randomNaturalRange a b m) n =
      if n < a then 0
      else if b - 1 ≤ n then 1
      else natRangeBitsCdf a (b - 1) m (Nat.size n - Nat.size a) +
        ((n : ℝ) + 1 - natRangeLo a (Nat.size n - Nat.size a)) *
          (natRangeBitsProb a (b - 1) m (Nat.size n - Nat.size a) /
            #(natRangeBlock a (b - 1) (Nat.size n - Nat.size a))) :=
  natCdf_randomNaturalInclusiveRange (by omega) m n

end Cdf

end Azurite.Probability
