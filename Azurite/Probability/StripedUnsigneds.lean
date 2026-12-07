/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedMoments

@[expose] public section

/-!
# The striped distribution on an unsigned type

`stripedUnsigneds W m = stripedBits W m` is the distribution of Malachite's
`striped_random_unsigneds` on an unsigned type of width `W ≥ 1`, with mean run length `m > 1`:
the generator is `striped_random_unsigned_bit_chunks` with the chunk size `W`, so all `W` bits of
the value are striped (each value starts a new block of the bit source, so the values are
independent). With `β = stripedCorr m = 1 − 2/m` and `X` the identity (as a real):

* a value `x < 2^W` whose `W` bits have `k` transitions has probability
  `(1/2)(1/m)^k (1 − 1/m)^(W − 1 − k)` (`measureReal_singleton`, `weight_eq_transitions`), and
  `P(x) = P(2^W − 1 − x)` (`measureReal_compl`);
* `m = 2` gives the uniform distribution on the type (`eq_uniformBits`);
* the modes are `0` and the maximum `2^W − 1` for `m > 2` (`isMode_iff_of_two_lt`), the
  alternating values `⌊2^W/3⌋ = 0101…` and `⌊2^(W+1)/3⌋ = 1010…` for `m < 2`
  (`isMode_iff_of_lt_two`), and every value for `m = 2` (`isMode_iff_of_eq_two`);
* the medians are exactly the reals in `[2^(W−1) − 1, 2^(W−1)]` (`isMedian_iff`);
* the mean is `(2^W − 1)/2` (`mean_eq`), and the skewness is `0` (`skewness_eq`);
* the variance is `((2 + β)(4^W − 1) − 6β G_{2β})/(12(2 − β))` with `G_r = 1 + r + ⋯ + r^(W−1)`
  (`variance_eq`); for `m = 4` it is `(5 · 4^W − 6W − 5)/36` (`variance_four`), and for `m ≠ 4`
  `(2 + β) 4^W/(12(2 − β)) − (1 + 2β)/(12(1 − 2β)) + β (2β)^W/(2(1 − 2β)(2 − β))`
  (`variance_eq_of_ne_four`);
* the fourth central moment is `M_4(W)/16` and the excess kurtosis `M_4(W)/M_2(W)² − 3`
  (`centralMoment_four_eq_moment`, `excessKurtosis_eq_moment`), with the closed forms of
  `M_p = stripedMoment β W p` in `Azurite.Probability.StripedMoments`.

Everything is `StripedBits` at `n = W`; the limits in the width are `StripedBits.tendsto_variance`
and `StripedBits.tendsto_excessKurtosis`.
-/

open MeasureTheory ProbabilityTheory

namespace Azurite.Probability

/-- Malachite's `striped_random_unsigneds` on an unsigned type of width `W`, with mean run length
`m`. -/
noncomputable def stripedUnsigneds (W : ℕ) (m : ℝ) : Measure ℤ := stripedBits W m

namespace StripedUnsigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedUnsigneds W m) :=
  StripedBits.isProbabilityMeasure hm

/-- **The point probabilities** are the striped weights of the `W`-bit values
(`StripedBits.weight_eq_transitions`: `(1/2)(1/m)^k (1 − 1/m)^(W − 1 − k)` for `k` transitions). -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedUnsigneds W m).real {x} = if 0 ≤ x then stripedWeight m W x.toNat else 0 :=
  StripedBits.measureReal_singleton hm x

/-- **Symmetry**: `x` and its complement `2^W − 1 − x` have the same probability. -/
theorem measureReal_compl (hm : 1 < m) (x : ℤ) :
    (stripedUnsigneds W m).real {2 ^ W - 1 - x} = (stripedUnsigneds W m).real {x} := by
  rw [measureReal_singleton hm, measureReal_singleton hm]
  have hpow : ((2 ^ W : ℕ) : ℤ) = 2 ^ W := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ W := by positivity
  by_cases h0 : 0 ≤ x
  · by_cases hlt : x < 2 ^ W
    · have hx : x.toNat < 2 ^ W := by omega
      rw [ite_eq_left (by omega), ite_eq_left h0,
        show (2 ^ W - 1 - x).toNat = 2 ^ W - 1 - x.toNat by omega]
      exact StripedBits.weight_compl W x.toNat hx
    · rw [ite_eq_right (by omega), ite_eq_left h0, StripedBits.weight_eq_zero W x.toNat (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_right h0,
      StripedBits.weight_eq_zero W (2 ^ W - 1 - x).toNat (by omega)]

/-- **`m = 2` is the uniform distribution** on the type (`random_unsigneds`). -/
theorem eq_uniformBits (W : ℕ) : stripedUnsigneds W 2 = uniformBits W :=
  StripedBits.eq_uniformBits W

/-- **The modes for `m > 2`** are `0` and the maximum `2^W − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 1 ≤ W) (x : ℤ) :
    IsMode (stripedUnsigneds W m) x ↔ x = 0 ∨ x = 2 ^ W - 1 :=
  StripedBits.isMode_iff_of_two_lt hm hW x

/-- **The modes for `1 < m < 2`** are the alternating values `⌊2^W/3⌋` and `⌊2^(W+1)/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 1 ≤ W) (x : ℤ) :
    IsMode (stripedUnsigneds W m) x ↔ x = 2 ^ W / 3 ∨ x = 2 ^ (W + 1) / 3 :=
  StripedBits.isMode_iff_of_lt_two hm1 hm2 hW x

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedUnsigneds W 2) x ↔ 0 ≤ x ∧ x < 2 ^ W :=
  StripedBits.isMode_iff_of_eq_two W x

/-- **The medians** are exactly the reals in `[2^(W−1) − 1, 2^(W−1)]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 1 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedUnsigneds W m) t ↔ 2 ^ (W - 1) - 1 ≤ t ∧ t ≤ 2 ^ (W - 1) :=
  StripedBits.isMedian_iff hm hW t

/-- **The mean** is `(2^W − 1)/2`, half the maximum. -/
theorem mean_eq (hm : 1 < m) (hW : 1 ≤ W) :
    ∫ x, intVal x ∂(stripedUnsigneds W m) = (2 ^ W - 1) / 2 :=
  StripedBits.mean_eq hm hW

/-- **The variance** is `((2 + β)(4^W − 1) − 6β G_{2β})/(12(2 − β))`, `β = 1 − 2/m`. -/
theorem variance_eq (hm : 1 < m) (hW : 1 ≤ W) :
    variance intVal (stripedUnsigneds W m)
      = ((2 + stripedCorr m) * (4 ^ W - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) W) / (12 * (2 - stripedCorr m)) :=
  StripedBits.variance_eq hm hW

/-- **The variance for `m = 4`** is `(5 · 4^W − 6W − 5)/36`. -/
theorem variance_four (hW : 1 ≤ W) :
    variance intVal (stripedUnsigneds W 4) = (5 * 4 ^ W - 6 * W - 5) / 36 :=
  StripedBits.variance_four hW

/-- **The variance for `m ≠ 4`**, in closed form:
`(2 + β) 4^W/(12(2 − β)) − (1 + 2β)/(12(1 − 2β)) + β (2β)^W/(2(1 − 2β)(2 − β))`. -/
theorem variance_eq_of_ne_four (hm : 1 < m) (hm4 : m ≠ 4) (hW : 1 ≤ W) :
    variance intVal (stripedUnsigneds W m)
      = (2 + stripedCorr m) * 4 ^ W / (12 * (2 - stripedCorr m))
        - (1 + 2 * stripedCorr m) / (12 * (1 - 2 * stripedCorr m))
        + stripedCorr m * (2 * stripedCorr m) ^ W
          / (2 * (1 - 2 * stripedCorr m) * (2 - stripedCorr m)) :=
  StripedBits.variance_eq_of_ne_four hm hm4 hW

/-- **The standard deviation**. -/
theorem stdDev_eq (hm : 1 < m) (hW : 1 ≤ W) :
    stdDev intVal (stripedUnsigneds W m)
      = Real.sqrt (((2 + stripedCorr m) * (4 ^ W - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) W) / (12 * (2 - stripedCorr m))) :=
  StripedBits.stdDev_eq hm hW

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hm : 1 < m) (hW : 1 ≤ W) :
    centralMoment intVal 3 (stripedUnsigneds W m) = 0 :=
  StripedBits.centralMoment_three_eq hm hW

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hW : 1 ≤ W) : skewness intVal (stripedUnsigneds W m) = 0 :=
  StripedBits.skewness_eq hm hW

/-- The fourth central moment is `M_4(W)/16` (closed forms: `StripedBits.moment_four`,
`moment_four_of_ne`, `moment_four_half`, `moment_four_eighth`). -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hW : 1 ≤ W) :
    centralMoment intVal 4 (stripedUnsigneds W m) = stripedMoment (stripedCorr m) W 4 / 16 :=
  StripedBits.centralMoment_four_eq_moment hm hW

/-- **The fourth central moment for `m = 4`**. -/
theorem centralMoment_four_four (hW : 1 ≤ W) :
    centralMoment intVal 4 (stripedUnsigneds W 4)
      = (299 * 16 ^ W / 675 - 20 * W * 4 ^ W / 9 + 38 * 4 ^ W / 27 - 44 * W / 45 - 1249 / 675)
        / 16 :=
  StripedBits.centralMoment_four_four hW

/-- **The excess kurtosis** is `M_4(W)/M_2(W)² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hW : 1 ≤ W) :
    excessKurtosis intVal (stripedUnsigneds W m)
      = stripedMoment (stripedCorr m) W 4 / stripedMoment (stripedCorr m) W 2 ^ 2 - 3 :=
  StripedBits.excessKurtosis_eq_moment hm hW

end StripedUnsigneds

end Azurite.Probability
