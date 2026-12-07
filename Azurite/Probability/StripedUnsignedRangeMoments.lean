/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedUnsignedRange

@[expose] public section

/-!
# The mean and variance of the striped distribution on a range, as sums over bits

For `a < b`, `X ∼ stripedUnsignedInclusiveRange a b m`, `β = stripedCorr m = 1 − 2/m`, and `k`
the top bit in which `a` and `b` differ (`k = rangeDiffBits a b − 1`).

**The law.** The top differing bit is a fair coin. If it is `0`, the value follows the bits of
`a` until, at a `0` bit `j` of `a`, a free bit comes out `1`; from there on the bits are an
unconstrained striped chain. If it is `1`, the value follows the bits of `b` until, at a `1` bit
`j` of `b`, a free bit comes out `0`. While the value follows `a`, the probability of staying
at a `0` bit `j` is `σ_j = lowerStay m a j`: `1/2` if the bit of `a` above is `1` (it was forced)
and `1 − 1/m` otherwise; along `b` it is `upperStay m b j`. So for every function `g`
(`integral_eq_sums`)

  `E[g(X)] = (g(a) + g(b))/2 + (L + U)/2`,
  `L = ∑_{j<k, a_j = 0} (∏_{j<j'<k, a_j' = 0} σ_j') (1 − σ_j) E[g(a + w_j + C_j⁺) − g(a)]`,
  `U = ∑_{j<k, b_j = 1} (∏_{j<j'<k, b_j' = 1} σ'_j') (1 − σ'_j) E[g(b − v_j + C_j⁻) − g(b)]`,
  `w_j = 2^j − a mod 2^j`, `v_j = 2^j + b mod 2^j`

(`stripedRangeLowerSum`, `stripedRangeUpperSum`), where `C_j⁺` (`C_j⁻`) is a striped chain of `j`
bits following a `1` (a `0`) bit (`stripedChainExpect`).

**The chain.** With `h_j = stripedChainMix β j = ∑_{t<j} 2^t β^(j−1−t) = (2^j − β^j)/(2 − β)`
(`chainMix_closed`): `E[C_j^±] = (2^j − 1)/2 ± β h_j/2` (`chain_mean`, `stripedChainMean`), and
`E[(C_j^±)²] = (V_j ± 2 (2^j − 1) β h_j + (2^j − 1)²)/4` with
`V_j = ∑_{t<j} (4^t + 2^(t+1) β h_t)` (`chain_sq`, `stripedChainSq`).

**The mean** (`mean_eq`): `E[X] = (a + b)/2 + (L₁ − U₁)/2`, the midpoint plus a correction, with

  `L₁ = ∑_{j<k, a_j = 0} (∏ σ) (1 − σ_j) (2^j − a mod 2^j + E[C_j⁺])` (`stripedRangeLower1`),
  `U₁ = ∑_{j<k, b_j = 1} (∏ σ') (1 − σ'_j) (2^j + b mod 2^j − E[C_j⁻])` (`stripedRangeUpper1`).

**The variance** (`variance_eq`):
`Var[X] = (b − a)²/4 − (b − a)(L₁ + U₁)/2 − (L₁ − U₁)²/4 + (L₂ + U₂)/2`, where `L₂` and `U₂` are
the same sums with the second moments `E[(2^j − a mod 2^j + C_j⁺)²]` and
`E[(2^j + b mod 2^j − C_j⁻)²]` in place of the means (`stripedRangeLower2`,
`stripedRangeUpper2`).

Each sum has at most `k` terms. On an aligned block `L₁ = U₁`, and the mean is the midpoint.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The expectation of `f` over a striped chain of `i` bits following the bit `prev` (a fair
first bit for `none`): the unconstrained process. -/
noncomputable def stripedChainExpect (m : ℝ) (i : ℕ) (prev : Option Bool) (f : ℕ → ℝ) : ℝ :=
  ∑ y ∈ range (2 ^ i), stripedRangeStep m 0 0 i false false prev y * f y

/-- `h_i = ∑_{t<i} 2^t β^(i−1−t)`. -/
noncomputable def stripedChainMix (β : ℝ) (i : ℕ) : ℝ := ∑ t ∈ range i, 2 ^ t * β ^ (i - 1 - t)

/-- The mean of a striped chain of `i` bits following the bit `pb`. -/
noncomputable def stripedChainMean (m : ℝ) (i : ℕ) (pb : Bool) : ℝ :=
  (2 ^ i - 1) / 2
    + (if pb then 1 else -1) * (stripedCorr m / 2) * stripedChainMix (stripedCorr m) i

/-- `V_i = ∑_{t<i} (4^t + 2^(t+1) β h_t)`, the second moment of the centred chain. -/
noncomputable def stripedChainVar (β : ℝ) (i : ℕ) : ℝ :=
  ∑ t ∈ range i, (4 ^ t + 2 ^ (t + 1) * β * stripedChainMix β t)

/-- The second moment of a striped chain of `i` bits following the bit `pb`. -/
noncomputable def stripedChainSq (m : ℝ) (i : ℕ) (pb : Bool) : ℝ :=
  (stripedChainVar (stripedCorr m) i
    + 2 * (2 ^ i - 1) * ((if pb then 1 else -1) * stripedCorr m
      * stripedChainMix (stripedCorr m) i) + (2 ^ i - 1) ^ 2) / 4

/-- The probability of staying on the bits of `a` at a `0` bit `j`: `1/2` if the bit above was
forced (a `1` bit of `a`), `1 − 1/m` otherwise. -/
noncomputable def lowerStay (m : ℝ) (a j : ℕ) : ℝ :=
  if a / 2 ^ (j + 1) % 2 = 1 then 1 / 2 else 1 - 1 / m

/-- The probability of staying on the bits of `b` at a `1` bit `j`: `1 − 1/m` if the bit above is
a `1` bit of `b`, `1/2` if it was forced (a `0` bit). -/
noncomputable def upperStay (m : ℝ) (b j : ℕ) : ℝ :=
  if b / 2 ^ (j + 1) % 2 = 1 then 1 - 1 / m else 1 / 2

/-- `∑_{j<i, a_j = 0} (∏_{j<j'<i, a_j' = 0} σ_j') (1 − σ_j) T_j`: the sum over the places where
the value can leave the bits of `a`. -/
noncomputable def stripedRangeLowerSum (m : ℝ) (a : ℕ) (T : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range i, if a / 2 ^ j % 2 = 0 then
    (∏ j' ∈ Ico (j + 1) i, if a / 2 ^ j' % 2 = 0 then lowerStay m a j' else 1)
      * (1 - lowerStay m a j) * T j
  else 0

/-- `∑_{j<i, b_j = 1} (∏_{j<j'<i, b_j' = 1} σ'_j') (1 − σ'_j) T_j`: the sum over the places where
the value can leave the bits of `b`. -/
noncomputable def stripedRangeUpperSum (m : ℝ) (b : ℕ) (T : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range i, if b / 2 ^ j % 2 = 1 then
    (∏ j' ∈ Ico (j + 1) i, if b / 2 ^ j' % 2 = 1 then upperStay m b j' else 1)
      * (1 - upperStay m b j) * T j
  else 0

/-- `L₁`: the mean excess over `a`. -/
noncomputable def stripedRangeLower1 (m : ℝ) (a k : ℕ) : ℝ :=
  stripedRangeLowerSum m a
    (fun j => 2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + stripedChainMean m j true) k

/-- `U₁`: the mean deficit below `b`. -/
noncomputable def stripedRangeUpper1 (m : ℝ) (b k : ℕ) : ℝ :=
  stripedRangeUpperSum m b
    (fun j => 2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - stripedChainMean m j false) k

/-- `L₂`: the second moment of the excess over `a`. -/
noncomputable def stripedRangeLower2 (m : ℝ) (a k : ℕ) : ℝ :=
  stripedRangeLowerSum m a
    (fun j => (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) ^ 2
      + 2 * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j true
      + stripedChainSq m j true) k

/-- `U₂`: the second moment of the deficit below `b`. -/
noncomputable def stripedRangeUpper2 (m : ℝ) (b k : ℕ) : ℝ :=
  stripedRangeUpperSum m b
    (fun j => (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) ^ 2
      - 2 * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j false
      + stripedChainSq m j false) k

namespace StripedRange

variable {m : ℝ} {a b : ℕ}

/-! ### Splitting a sum at the top bit -/

/-- A weighted sum over the suffixes, split at the top bit. -/
theorem sum_split (i : ℕ) (tlo thi : Bool) (prev : Option Bool) (F : ℕ → ℝ) :
    ∑ x ∈ range (2 ^ (i + 1)), stripedRangeStep m a b (i + 1) tlo thi prev x * F x
      = (if (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true then
          (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
              && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
            then stripedBitFactor m prev false else 1)
          * ∑ x ∈ range (2 ^ i),
              stripedRangeStep m a b i (tlo && (false == decide (a / 2 ^ i % 2 = 1)))
                (thi && (false == decide (b / 2 ^ i % 2 = 1)))
                (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                    && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
                  then some false else none) x * F x
        else 0)
      + (if (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true then
          (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
              && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
            then stripedBitFactor m prev true else 1)
          * ∑ x ∈ range (2 ^ i),
              stripedRangeStep m a b i (tlo && (true == decide (a / 2 ^ i % 2 = 1)))
                (thi && (true == decide (b / 2 ^ i % 2 = 1)))
                (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                    && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
                  then some true else none) x * F (2 ^ i + x)
        else 0) := by
  rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring, sum_range_add]
  congr 1
  · by_cases hF : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true
    · rw [ite_eq_left hF, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [step_low tlo thi prev (mem_range.mp hx), ite_eq_left hF]
      ring
    · rw [ite_eq_right hF]
      refine sum_eq_zero fun x hx => ?_
      rw [step_low tlo thi prev (mem_range.mp hx), ite_eq_right hF, zero_mul]
  · by_cases hF : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true
    · rw [ite_eq_left hF, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [step_high tlo thi prev x, ite_eq_left hF]
      ring
    · rw [ite_eq_right hF]
      refine sum_eq_zero fun x _ => ?_
      rw [step_high tlo thi prev x, ite_eq_right hF, zero_mul]

/-! ### The unconstrained chain -/

/-- Once neither bound is active, the process does not depend on `a` and `b`. -/
theorem step_loose : ∀ (i : ℕ) (prev : Option Bool) (x : ℕ),
    stripedRangeStep m a b i false false prev x = stripedRangeStep m 0 0 i false false prev x
  | 0, _, _ => by rw [stripedRangeStep, stripedRangeStep]
  | i + 1, prev, x => by
    rw [stripedRangeStep, stripedRangeStep]
    simp only [Bool.false_and, Bool.not_false, Bool.and_self, ite_self, ↓reduceIte]
    rw [step_loose i]

theorem chain_succ (i : ℕ) (prev : Option Bool) (f : ℕ → ℝ) :
    stripedChainExpect m (i + 1) prev f
      = stripedBitFactor m prev false * stripedChainExpect m i (some false) f
        + stripedBitFactor m prev true
          * stripedChainExpect m i (some true) fun y => f (2 ^ i + y) := by
  unfold stripedChainExpect
  rw [sum_split]
  simp only [Bool.false_and, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem chain_const (i : ℕ) (prev : Option Bool) (c : ℝ) :
    stripedChainExpect m i prev (fun _ => c) = c := by
  unfold stripedChainExpect
  rw [← sum_mul, sum_step i false false prev (by simp), one_mul]

theorem chain_add (i : ℕ) (prev : Option Bool) (f g : ℕ → ℝ) :
    stripedChainExpect m i prev (fun y => f y + g y)
      = stripedChainExpect m i prev f + stripedChainExpect m i prev g := by
  unfold stripedChainExpect
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem chain_const_mul (i : ℕ) (prev : Option Bool) (c : ℝ) (f : ℕ → ℝ) :
    stripedChainExpect m i prev (fun y => c * f y) = c * stripedChainExpect m i prev f := by
  unfold stripedChainExpect
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem chainMix_zero (β : ℝ) : stripedChainMix β 0 = 0 := by simp [stripedChainMix]

theorem chainMix_succ (β : ℝ) (i : ℕ) :
    stripedChainMix β (i + 1) = 2 ^ i + β * stripedChainMix β i := by
  unfold stripedChainMix
  rw [sum_range_succ, mul_sum, show i + 1 - 1 - i = 0 by omega, pow_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.mp ht
  rw [show i + 1 - 1 - t = (i - 1 - t) + 1 by omega, pow_succ]
  ring

/-- `(2 − β) h_i = 2^i − β^i`. -/
theorem chainMix_closed (β : ℝ) : ∀ i : ℕ, (2 - β) * stripedChainMix β i = 2 ^ i - β ^ i
  | 0 => by simp [chainMix_zero]
  | i + 1 => by
    have ih := chainMix_closed β i
    rw [chainMix_succ, pow_succ, pow_succ]
    linear_combination β * ih

theorem chainVar_succ (β : ℝ) (i : ℕ) :
    stripedChainVar β (i + 1)
      = stripedChainVar β i + (4 ^ i + 2 ^ (i + 1) * β * stripedChainMix β i) := by
  unfold stripedChainVar
  rw [sum_range_succ]

/-- **The mean of a chain**: `(2^i − 1)/2 ± β h_i/2`. -/
theorem chain_mean : ∀ (i : ℕ) (pb : Bool),
    stripedChainExpect m i (some pb) (fun y => (y : ℝ)) = stripedChainMean m i pb
  | 0, pb => by
    simp [stripedChainExpect, stripedChainMean, chainMix_zero]
  | i + 1, pb => by
    rw [chain_succ, chain_mean i false, show (fun y : ℕ => ((2 ^ i + y : ℕ) : ℝ))
        = fun y : ℕ => (2 : ℝ) ^ i + (y : ℝ) by funext y; push_cast; ring,
      chain_add, chain_const, chain_mean i true]
    unfold stripedChainMean
    rw [chainMix_succ]
    cases pb <;> simp only [stripedBitFactor, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] <;>
      unfold stripedCorr <;> ring

theorem four_pow (i : ℕ) : (4 : ℝ) ^ i = (2 ^ i) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The second moment of a chain**. -/
theorem chain_sq : ∀ (i : ℕ) (pb : Bool),
    stripedChainExpect m i (some pb) (fun y => (y : ℝ) ^ 2) = stripedChainSq m i pb
  | 0, pb => by
    simp [stripedChainExpect, stripedChainSq, stripedChainVar, chainMix_zero]
  | i + 1, pb => by
    rw [chain_succ, chain_sq i false, show (fun y : ℕ => ((2 ^ i + y : ℕ) : ℝ) ^ 2)
        = fun y : ℕ => (2 : ℝ) ^ i * (2 : ℝ) ^ i + (2 * (2 : ℝ) ^ i * (y : ℝ) + (y : ℝ) ^ 2) by
        funext y; push_cast; ring,
      chain_add, chain_add, chain_const, chain_const_mul, chain_sq i true, chain_mean i true]
    unfold stripedChainSq stripedChainMean
    rw [chainMix_succ, chainVar_succ, four_pow, pow_succ]
    cases pb <;> simp only [stripedBitFactor, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] <;>
      unfold stripedCorr <;> ring

/-- The chain expectation of a quadratic. -/
theorem chain_quad (i : ℕ) (pb : Bool) (c₀ c₁ : ℝ) :
    stripedChainExpect m i (some pb) (fun y => c₀ + (c₁ * (y : ℝ) + (y : ℝ) ^ 2))
      = c₀ + c₁ * stripedChainMean m i pb + stripedChainSq m i pb := by
  rw [chain_add, chain_add, chain_const, chain_const_mul, chain_mean, chain_sq]
  ring

/-! ### The sums over the bits -/

theorem lowerSum_zero (T : ℕ → ℝ) : stripedRangeLowerSum m a T 0 = 0 := by
  simp [stripedRangeLowerSum]

theorem upperSum_zero (T : ℕ → ℝ) : stripedRangeUpperSum m b T 0 = 0 := by
  simp [stripedRangeUpperSum]

theorem lowerSum_succ (T : ℕ → ℝ) (i : ℕ) :
    stripedRangeLowerSum m a T (i + 1)
      = if a / 2 ^ i % 2 = 0 then
          (1 - lowerStay m a i) * T i + lowerStay m a i * stripedRangeLowerSum m a T i
        else stripedRangeLowerSum m a T i := by
  unfold stripedRangeLowerSum
  rw [sum_range_succ, Ico_self, prod_empty, one_mul]
  have hstep : ∀ j ∈ range i,
      (if a / 2 ^ j % 2 = 0 then
        (∏ j' ∈ Ico (j + 1) (i + 1), if a / 2 ^ j' % 2 = 0 then lowerStay m a j' else 1)
          * (1 - lowerStay m a j) * T j else 0)
      = (if a / 2 ^ i % 2 = 0 then lowerStay m a i else 1)
        * (if a / 2 ^ j % 2 = 0 then
          (∏ j' ∈ Ico (j + 1) i, if a / 2 ^ j' % 2 = 0 then lowerStay m a j' else 1)
            * (1 - lowerStay m a j) * T j else 0) := by
    intro j hj
    have := mem_range.mp hj
    rw [prod_Ico_succ_top (by omega)]
    split_ifs <;> ring
  rw [sum_congr rfl hstep, ← mul_sum]
  split_ifs <;> ring

theorem upperSum_succ (T : ℕ → ℝ) (i : ℕ) :
    stripedRangeUpperSum m b T (i + 1)
      = if b / 2 ^ i % 2 = 1 then
          (1 - upperStay m b i) * T i + upperStay m b i * stripedRangeUpperSum m b T i
        else stripedRangeUpperSum m b T i := by
  unfold stripedRangeUpperSum
  rw [sum_range_succ, Ico_self, prod_empty, one_mul]
  have hstep : ∀ j ∈ range i,
      (if b / 2 ^ j % 2 = 1 then
        (∏ j' ∈ Ico (j + 1) (i + 1), if b / 2 ^ j' % 2 = 1 then upperStay m b j' else 1)
          * (1 - upperStay m b j) * T j else 0)
      = (if b / 2 ^ i % 2 = 1 then upperStay m b i else 1)
        * (if b / 2 ^ j % 2 = 1 then
          (∏ j' ∈ Ico (j + 1) i, if b / 2 ^ j' % 2 = 1 then upperStay m b j' else 1)
            * (1 - upperStay m b j) * T j else 0) := by
    intro j hj
    have := mem_range.mp hj
    rw [prod_Ico_succ_top (by omega)]
    split_ifs <;> ring
  rw [sum_congr rfl hstep, ← mul_sum]
  split_ifs <;> ring

theorem lowerSum_add (T₁ T₂ : ℕ → ℝ) (i : ℕ) :
    stripedRangeLowerSum m a (fun j => T₁ j + T₂ j) i
      = stripedRangeLowerSum m a T₁ i + stripedRangeLowerSum m a T₂ i := by
  unfold stripedRangeLowerSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem lowerSum_const_mul (c : ℝ) (T : ℕ → ℝ) (i : ℕ) :
    stripedRangeLowerSum m a (fun j => c * T j) i = c * stripedRangeLowerSum m a T i := by
  unfold stripedRangeLowerSum
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem upperSum_add (T₁ T₂ : ℕ → ℝ) (i : ℕ) :
    stripedRangeUpperSum m b (fun j => T₁ j + T₂ j) i
      = stripedRangeUpperSum m b T₁ i + stripedRangeUpperSum m b T₂ i := by
  unfold stripedRangeUpperSum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem upperSum_const_mul (c : ℝ) (T : ℕ → ℝ) (i : ℕ) :
    stripedRangeUpperSum m b (fun j => c * T j) i = c * stripedRangeUpperSum m b T i := by
  unfold stripedRangeUpperSum
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

/-! ### Following the bits of `a`, and of `b` -/

/-- The previous free bit while the value follows `a`, before bit `i − 1`: none after a forced
`1`, and `0` otherwise. -/
def lowerPrev (a i : ℕ) : Option Bool := if a / 2 ^ i % 2 = 1 then none else some false

/-- The previous free bit while the value follows `b`, before bit `i − 1`: none after a forced
`0`, and `1` otherwise. -/
def upperPrev (b i : ℕ) : Option Bool := if b / 2 ^ i % 2 = 1 then some true else none

theorem factor_lowerPrev (a i : ℕ) :
    stripedBitFactor m (lowerPrev a (i + 1)) false = lowerStay m a i ∧
      stripedBitFactor m (lowerPrev a (i + 1)) true = 1 - lowerStay m a i := by
  unfold lowerPrev lowerStay
  split_ifs <;> norm_num [stripedBitFactor]

theorem factor_upperPrev (b i : ℕ) :
    stripedBitFactor m (upperPrev b (i + 1)) true = upperStay m b i ∧
      stripedBitFactor m (upperPrev b (i + 1)) false = 1 - upperStay m b i := by
  unfold upperPrev upperStay
  split_ifs <;> norm_num [stripedBitFactor]

/-- **The excess over `a`** while the lower bound is active: for `h` with `h(0) = 0`, the
expectation of `h(x − a mod 2^i)` is the sum over the `0` bits of `a` where the value leaves the
bits of `a`. -/
theorem lower_excess (h : ℝ → ℝ) (h0 : h 0 = 0) : ∀ i : ℕ,
    ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i true false (lowerPrev a i) x
        * h ((x : ℝ) - ((a % 2 ^ i : ℕ) : ℝ))
      = stripedRangeLowerSum m a (fun j => stripedChainExpect m j (some true)
          fun y => h (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y)) i
  | 0 => by simp [stripedRangeStep, lowerSum_zero, Nat.mod_one, h0]
  | i + 1 => by
    have ih := lower_excess h h0 i
    have ha := mod_succ a i
    have e1 : (false == false) = true := rfl
    have e3 : (true == false) = false := rfl
    have e4 : (true == true) = true := rfl
    obtain ⟨hf0, hf1⟩ := factor_lowerPrev (m := m) a i
    rw [sum_split, lowerSum_succ]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with hα | hα
    · have hp : lowerPrev a i = some false := by simp [lowerPrev, hα]
      rw [hp] at ih
      rw [hα, mul_zero, add_zero] at ha
      simp only [hα, zero_ne_one, decide_false, Bool.and_false, Bool.not_false, Bool.false_and,
        Bool.and_self, ↓reduceIte, e1, e3, ha, hf0, hf1]
      rw [ih]
      have hc : ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i false false (some true) x
            * h (((2 ^ i + x : ℕ) : ℝ) - ((a % 2 ^ i : ℕ) : ℝ))
          = stripedChainExpect m i (some true)
            fun y => h (2 ^ i - ((a % 2 ^ i : ℕ) : ℝ) + y) := by
        unfold stripedChainExpect
        refine sum_congr rfl fun x _ => ?_
        rw [step_loose]
        congr 2
        push_cast
        ring
      rw [hc]
      ring
    · have hp : lowerPrev a i = none := by simp [lowerPrev, hα]
      rw [hp] at ih
      rw [hα, mul_one] at ha
      simp only [hα, decide_true, Bool.and_true, Bool.not_true, Bool.false_and, Bool.not_false,
        Bool.false_eq_true, Bool.and_self, ↓reduceIte, e4, one_ne_zero, zero_add, one_mul]
      rw [← ih]
      refine sum_congr rfl fun x _ => ?_
      congr 2
      rw [ha]
      push_cast
      ring

/-- **The deficit below `b`** while the upper bound is active: for `h` with `h(0) = 0`, the
expectation of `h(b mod 2^i − x)` is the sum over the `1` bits of `b` where the value leaves the
bits of `b`. -/
theorem upper_excess (h : ℝ → ℝ) (h0 : h 0 = 0) : ∀ i : ℕ,
    ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i false true (upperPrev b i) x
        * h (((b % 2 ^ i : ℕ) : ℝ) - (x : ℝ))
      = stripedRangeUpperSum m b (fun j => stripedChainExpect m j (some false)
          fun y => h (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y)) i
  | 0 => by simp [stripedRangeStep, upperSum_zero, Nat.mod_one, h0]
  | i + 1 => by
    have ih := upper_excess h h0 i
    have hb := mod_succ b i
    have e1 : (false == false) = true := rfl
    have e2 : (false == true) = false := rfl
    have e4 : (true == true) = true := rfl
    obtain ⟨hf1, hf0⟩ := factor_upperPrev (m := m) b i
    rw [sum_split, upperSum_succ]
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with hβ | hβ
    · have hp : upperPrev b i = none := by simp [upperPrev, hβ]
      rw [hp] at ih
      rw [hβ, mul_zero, add_zero] at hb
      simp only [hβ, zero_ne_one, decide_false, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, Bool.and_false, Bool.and_self,
        ↓reduceIte, e1, add_zero, one_mul, hb]
      exact ih
    · have hp : upperPrev b i = some true := by simp [upperPrev, hβ]
      rw [hp] at ih
      rw [hβ, mul_one] at hb
      simp only [hβ, decide_true, Bool.not_true, Bool.and_false, Bool.not_false, Bool.false_and,
        Bool.and_self, ↓reduceIte, e2, e4, hf0, hf1]
      have hc : ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i false false (some false) x
            * h (((b % 2 ^ (i + 1) : ℕ) : ℝ) - (x : ℝ))
          = stripedChainExpect m i (some false)
            fun y => h (2 ^ i + ((b % 2 ^ i : ℕ) : ℝ) - y) := by
        unfold stripedChainExpect
        refine sum_congr rfl fun x _ => ?_
        rw [step_loose]
        congr 2
        rw [hb]
        push_cast
        ring
      have hs : ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i false true (some true) x
            * h (((b % 2 ^ (i + 1) : ℕ) : ℝ) - ((2 ^ i + x : ℕ) : ℝ))
          = ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i false true (some true) x
            * h (((b % 2 ^ i : ℕ) : ℝ) - (x : ℝ)) := by
        refine sum_congr rfl fun x _ => ?_
        congr 2
        rw [hb]
        push_cast
        ring
      rw [hc, hs, ih]


/-! ### The law, the mean and the variance -/

/-- **The law as sums over the bits**: for every `g`, `E[g(X)]` is the average of `g(a)` and
`g(b)` plus the sums over the bits where the value leaves the bits of `a` or of `b`. -/
theorem integral_eq_sums (hm : 1 < m) (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g (intVal x) ∂(stripedUnsignedInclusiveRange a b m)
      = (g a + g b) / 2
        + (stripedRangeLowerSum m a (fun j => stripedChainExpect m j (some true)
              fun y => g (a + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y)) - g a)
              (rangeDiffBits a b - 1)
          + stripedRangeUpperSum m b (fun j => stripedChainExpect m j (some false)
              fun y => g (b - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y)) - g b)
              (rangeDiffBits a b - 1)) / 2 := by
  obtain ⟨k, hk, hα, hβ⟩ := top_bits hab
  have e1 : (false == false) = true := rfl
  have e2 : (false == true) = false := rfl
  have e3 : (true == false) = false := rfl
  have e4 : (true == true) = true := rfl
  have hdiv := div_diffBits a b
  rw [hk] at hdiv
  have hma := mod_succ a k
  have hmb := mod_succ b k
  rw [hα, mul_zero, add_zero] at hma
  rw [hβ, mul_one] at hmb
  set P : ℕ := a / 2 ^ (k + 1) * 2 ^ (k + 1) with hP
  have hA : (a : ℝ) = (P : ℝ) + ((a % 2 ^ k : ℕ) : ℝ) := by
    have := Nat.div_add_mod a (2 ^ (k + 1))
    rw [hma] at this
    have h' : a = P + a % 2 ^ k := by rw [hP, mul_comm]; exact this.symm
    exact_mod_cast h'
  have hB : (b : ℝ) = (P : ℝ) + 2 ^ k + ((b % 2 ^ k : ℕ) : ℝ) := by
    have := Nat.div_add_mod b (2 ^ (k + 1))
    rw [hmb, ← hdiv] at this
    have h' : b = P + 2 ^ k + b % 2 ^ k := by
      rw [hP, mul_comm]; omega
    exact_mod_cast h'
  have hlp : lowerPrev a k = some false := by simp [lowerPrev, hα]
  have hup : upperPrev b k = some true := by simp [upperPrev, hβ]
  have hL := lower_excess (m := m) (a := a) (b := b) (fun D => g (a + D) - g a) (by simp) k
  have hU := upper_excess (m := m) (a := a) (b := b) (fun D => g (b - D) - g b) (by simp) k
  rw [hlp] at hL
  rw [hup] at hU
  have hsL := sum_step (m := m) (a := a) (b := b) k true false (some false) (by simp)
  have hsU := sum_step (m := m) (a := a) (b := b) k false true (some true) (by simp)
  rw [hk, Nat.add_sub_cancel]
  unfold stripedUnsignedInclusiveRange
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, suffix_integral_eq hm, hk, sum_split,
    ← hP]
  simp only [hα, hβ, zero_ne_one, decide_false, decide_true, Bool.and_false, Bool.not_false,
    Bool.not_true, Bool.and_self, ↓reduceIte, e1, e2, e3, e4, stripedBitFactor]
  have hlow : ∑ x ∈ range (2 ^ k), stripedRangeStep m a b k true false (some false) x
        * g (intVal ((x : ℤ) + (P : ℤ)))
      = stripedRangeLowerSum m a (fun j => stripedChainExpect m j (some true)
          fun y => g (a + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y)) - g a) k + g a := by
    have hterm : ∀ x ∈ range (2 ^ k), stripedRangeStep m a b k true false (some false) x
          * g (intVal ((x : ℤ) + (P : ℤ)))
        = stripedRangeStep m a b k true false (some false) x
            * (g ((a : ℝ) + ((x : ℝ) - ((a % 2 ^ k : ℕ) : ℝ))) - g a)
          + stripedRangeStep m a b k true false (some false) x * g a := by
      intro x _
      rw [show intVal ((x : ℤ) + (P : ℤ)) = (a : ℝ) + ((x : ℝ) - ((a % 2 ^ k : ℕ) : ℝ)) by
        rw [hA]; simp only [intVal]; push_cast; ring]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, hsL, one_mul, hL]
  have hhigh : ∑ x ∈ range (2 ^ k), stripedRangeStep m a b k false true (some true) x
        * g (intVal (((2 ^ k + x : ℕ) : ℤ) + (P : ℤ)))
      = stripedRangeUpperSum m b (fun j => stripedChainExpect m j (some false)
          fun y => g (b - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y)) - g b) k + g b := by
    have hterm : ∀ x ∈ range (2 ^ k), stripedRangeStep m a b k false true (some true) x
          * g (intVal (((2 ^ k + x : ℕ) : ℤ) + (P : ℤ)))
        = stripedRangeStep m a b k false true (some true) x
            * (g ((b : ℝ) - (((b % 2 ^ k : ℕ) : ℝ) - (x : ℝ))) - g b)
          + stripedRangeStep m a b k false true (some true) x * g b := by
      intro x _
      rw [show intVal (((2 ^ k + x : ℕ) : ℤ) + (P : ℤ))
          = (b : ℝ) - (((b % 2 ^ k : ℕ) : ℝ) - (x : ℝ)) by
        rw [hB]; simp only [intVal]; push_cast; ring]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, hsU, one_mul, hU]
  rw [hlow, hhigh]
  ring

/-- **The mean** is the midpoint plus a correction: `(a + b)/2 + (L₁ − U₁)/2`. -/
theorem mean_eq (hm : 1 < m) (hab : a < b) :
    ∫ x, intVal x ∂(stripedUnsignedInclusiveRange a b m)
      = ((a : ℝ) + b) / 2
        + (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          - stripedRangeUpper1 m b (rangeDiffBits a b - 1)) / 2 := by
  have h := integral_eq_sums (m := m) hm hab (fun r => r)
  rw [h, stripedRangeLower1, stripedRangeUpper1]
  have hl : (fun j => stripedChainExpect m j (some true)
        fun y => (a : ℝ) + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y) - a)
      = fun j => 2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + stripedChainMean m j true := by
    funext j
    rw [show (fun y : ℕ => (a : ℝ) + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y) - a)
        = fun y : ℕ => (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) + (y : ℝ) by funext y; ring,
      chain_add, chain_const, chain_mean]
  have hu : (fun j => stripedChainExpect m j (some false)
        fun y => (b : ℝ) - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y) - b)
      = fun j => -1 * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - stripedChainMean m j false) := by
    funext j
    rw [show (fun y : ℕ => (b : ℝ) - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y) - b)
        = fun y : ℕ => -(2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) + (y : ℝ) by funext y; ring,
      chain_add, chain_const, chain_mean]
    ring
  rw [hl, hu, upperSum_const_mul]
  ring

/-- **The variance**:
`(b − a)²/4 − (b − a)(L₁ + U₁)/2 − (L₁ − U₁)²/4 + (L₂ + U₂)/2`. -/
theorem variance_eq (hm : 1 < m) (hab : a < b) :
    variance intVal (stripedUnsignedInclusiveRange a b m)
      = ((b : ℝ) - a) ^ 2 / 4
        - ((b : ℝ) - a) * (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          + stripedRangeUpper1 m b (rangeDiffBits a b - 1)) / 2
        - (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          - stripedRangeUpper1 m b (rangeDiffBits a b - 1)) ^ 2 / 4
        + (stripedRangeLower2 m a (rangeDiffBits a b - 1)
          + stripedRangeUpper2 m b (rangeDiffBits a b - 1)) / 2 := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  have hmean := mean_eq (m := m) hm hab
  set M := ∫ x, intVal x ∂(stripedUnsignedInclusiveRange a b m) with hM
  have h := integral_eq_sums (m := m) hm hab (fun r => (r - M) ^ 2)
  rw [h]
  have hl : (fun j => stripedChainExpect m j (some true)
        fun y => ((a : ℝ) + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y) - M) ^ 2 - ((a : ℝ) - M) ^ 2)
      = fun j => 2 * ((a : ℝ) - M)
          * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + stripedChainMean m j true)
        + ((2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) ^ 2
          + 2 * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j true
          + stripedChainSq m j true) := by
    funext j
    rw [show (fun y : ℕ => ((a : ℝ) + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y) - M) ^ 2
          - ((a : ℝ) - M) ^ 2)
        = fun y : ℕ => (2 * ((a : ℝ) - M) * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ))
            + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) ^ 2)
          + ((2 * ((a : ℝ) - M) + 2 * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ))) * (y : ℝ)
            + (y : ℝ) ^ 2) by funext y; ring,
      chain_quad]
    ring
  have hu : (fun j => stripedChainExpect m j (some false)
        fun y => ((b : ℝ) - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y) - M) ^ 2 - ((b : ℝ) - M) ^ 2)
      = fun j => -2 * ((b : ℝ) - M)
          * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - stripedChainMean m j false)
        + ((2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) ^ 2
          - 2 * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j false
          + stripedChainSq m j false) := by
    funext j
    rw [show (fun y : ℕ => ((b : ℝ) - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y) - M) ^ 2
          - ((b : ℝ) - M) ^ 2)
        = fun y : ℕ => ((2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) ^ 2
            - 2 * ((b : ℝ) - M) * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)))
          + ((2 * ((b : ℝ) - M) - 2 * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ))) * (y : ℝ)
            + (y : ℝ) ^ 2) by funext y; ring,
      chain_quad]
    ring
  rw [hl, hu, lowerSum_add, upperSum_add, lowerSum_const_mul, upperSum_const_mul]
  rw [show stripedRangeLowerSum m a (fun j => 2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)
        + stripedChainMean m j true) (rangeDiffBits a b - 1)
      = stripedRangeLower1 m a (rangeDiffBits a b - 1) from rfl,
    show stripedRangeUpperSum m b (fun j => 2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)
        - stripedChainMean m j false) (rangeDiffBits a b - 1)
      = stripedRangeUpper1 m b (rangeDiffBits a b - 1) from rfl,
    show stripedRangeLowerSum m a (fun j => (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) ^ 2
        + 2 * (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j true
        + stripedChainSq m j true) (rangeDiffBits a b - 1)
      = stripedRangeLower2 m a (rangeDiffBits a b - 1) from rfl,
    show stripedRangeUpperSum m b (fun j => (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) ^ 2
        - 2 * (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ)) * stripedChainMean m j false
        + stripedChainSq m j false) (rangeDiffBits a b - 1)
      = stripedRangeUpper2 m b (rangeDiffBits a b - 1) from rfl,
    hmean]
  ring

end StripedRange

end Azurite.Probability
