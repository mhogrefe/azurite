/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Naturals
public import Azurite.Probability.Cdf.Striped
public import Azurite.Probability.StripedRandomPositiveNaturals

@[expose] public section

/-!
# CDFs of the striped naturals

With `F_n(c) = 1 − stripedTail s n c` the striped CDF of `n` bits (`Cdf/Striped.lean`) and
`B = Nat.size n`:

* `stripedNaturalWithBits b s` (`b ≥ 1`): `F_(b−1)(c − 2^(b−1))` from `2^(b−1)` on;
* `stripedNaturalsWithBits ν s` (any bit-length law `ν`):
  `F_ν(B − 1) + ν{B} F_(B−1)(n − 2^(B−1))` for `n ≥ 1`, `ν{0}` at `0`;
* `stripedRandomNaturals s m` (`ρ = ratio m`): `1 − ρ^B + ρ^B/(1 + m) · F_(B−1)(n − 2^(B−1))`;
* `stripedRandomPositiveNaturals s m` (`ρ' = ratio (m − 1)`):
  `1 − ρ'^(B−1) + ρ'^(B−1)/(1 + (m − 1)) · F_(B−1)(n − 2^(B−1))`, `0` at `0`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

namespace Cdf

open GeometricZero

variable {s : ℝ}

/-- **`stripedNaturalWithBits b s`** (`get_striped_random_natural_with_bits`): `1` for `b = 0`;
otherwise `0` below `2^(b−1)` and `1 − stripedTail s (b − 1) (c − 2^(b−1))` from there on. -/
theorem natCdf_stripedNaturalWithBits (hs : 1 < s) (b c : ℕ) :
    natCdf (stripedNaturalWithBits b s) c =
      if b = 0 then 1
      else if c < 2 ^ (b - 1) then 0 else 1 - stripedTail s (b - 1) (c - 2 ^ (b - 1)) := by
  rcases b with _ | n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), stripedNaturalWithBits, natCdf,
      measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.2 (Nat.zero_le c))]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n)),
      StripedNaturalWithBits.eq_shift hs, natCdf_map_add, natCdf_stripedBits hs, Nat.add_sub_cancel]

/-- **`stripedNaturalsWithBits ν s`** (any bit-length law `ν`), `B = size n`: `ν{0}` at `0`, and
`F_ν(B − 1) + ν{B} (1 − stripedTail s (B − 1) (n − 2^(B−1)))` for `n ≥ 1`. -/
theorem natCdf_stripedNaturalsWithBits (hs : 1 < s) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    natCdf (stripedNaturalsWithBits ν s) n =
      if n = 0 then ν.real {0}
      else natCdf ν (Nat.size n - 1) +
        ν.real {Nat.size n} * (1 - stripedTail s (Nat.size n - 1) (n - 2 ^ (Nat.size n - 1))) := by
  split_ifs with hn
  · subst hn
    rw [natCdf, show Set.Iic (0 : ℕ) = {0} by ext x; simp,
      StripedNaturalsWithBits.real_singleton_zero hs]
  · obtain ⟨h1, h2⟩ := size_bounds hn
    set j := Nat.size n - 1 with hj
    have hsz : Nat.size n = j + 1 := by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hn); omega
    have h := StripedNaturalsWithBits.measureReal_lt_of_bits (ν := ν) hs j (n - 2 ^ j + 1)
      (by rw [pow_succ] at h2; omega)
    rw [show {x : ℕ | x < 2 ^ j + (n - 2 ^ j + 1)} = Set.Iic n by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega,
      show {b : ℕ | j + 1 ≤ b} = Set.Ioi j by
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]; omega,
      measureReal_Ioi_nat, StripedBits.sum_weight_eq] at h
    rw [natCdf, h, hsz]
    ring

/-- **`stripedRandomNaturals s m`** (`striped_random_naturals`), `B = size n`, `ρ = ratio m`:
`1/(1 + m)` at `0`, and `1 − ρ^B + ρ^B/(1 + m) · (1 − stripedTail s (B − 1) (n − 2^(B−1)))`. -/
theorem natCdf_stripedRandomNaturals (hs : 1 < s) (m : ℝ≥0) (n : ℕ) :
    natCdf (stripedRandomNaturals s m) n =
      if n = 0 then 1 / (1 + (m : ℝ))
      else 1 - ratio m ^ Nat.size n + ratio m ^ Nat.size n / (1 + m) *
        (1 - stripedTail s (Nat.size n - 1) (n - 2 ^ (Nat.size n - 1))) := by
  rw [stripedRandomNaturals, natCdf_stripedNaturalsWithBits hs,
    StripedRandomNaturals.bits_real_singleton, StripedRandomNaturals.bits_real_singleton,
    natCdf_geometricZero]
  split_ifs with hn
  · simp
  · rw [Nat.sub_add_cancel (Nat.size_pos.2 (Nat.pos_of_ne_zero hn))]

/-- **`stripedRandomPositiveNaturals s m`** (`striped_random_positive_naturals`), `B = size n`,
`ρ' = ratio (m − 1)`: `0` at `0`, and
`1 − ρ'^(B−1) + ρ'^(B−1)/(1 + (m − 1)) · (1 − stripedTail s (B − 1) (n − 2^(B−1)))`. -/
theorem natCdf_stripedRandomPositiveNaturals (hs : 1 < s) (m : ℝ≥0) (n : ℕ) :
    natCdf (stripedRandomPositiveNaturals s m) n =
      if n = 0 then 0
      else 1 - ratio (m - 1) ^ (Nat.size n - 1) +
        ratio (m - 1) ^ (Nat.size n - 1) / (1 + ((m - 1 : ℝ≥0) : ℝ)) *
          (1 - stripedTail s (Nat.size n - 1) (n - 2 ^ (Nat.size n - 1))) := by
  rw [stripedRandomPositiveNaturals, natCdf_stripedNaturalsWithBits hs, natCdf_geometricPos]
  split_ifs with hn h1
  · rw [show (0 : ℕ) = 0 from rfl, measureReal_def, GeometricPos.measure_singleton_zero]
    rfl
  · rw [show Nat.size n = Nat.size n - 1 + 1 by
        have := Nat.size_pos.2 (Nat.pos_of_ne_zero hn); omega,
      RandomPositiveNaturals.bits_real_singleton_succ, Nat.add_sub_cancel, h1]
    simp
  · rw [show Nat.size n = Nat.size n - 1 + 1 by
        have := Nat.size_pos.2 (Nat.pos_of_ne_zero hn); omega,
      RandomPositiveNaturals.bits_real_singleton_succ, Nat.add_sub_cancel]

end Cdf

end Azurite.Probability
