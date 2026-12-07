/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformInt
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-!
# The uniform distribution on a range of primitive floats

Malachite's `random_primitive_float_inclusive_range(a, b)` (`a ≤ b`, neither a `NaN`) and
`random_primitive_float_range(a, b)`. Every float of the range is equally likely: this is a
discrete distribution on the floats, not an approximation to the uniform distribution on the
real interval (in `[0, 2]`, the floats of `[1/4, 1/2)` are as likely as those of `[1, 2)`).

**Floats in order.** A binary format `F` (`FloatFormat`: exponent width `E`, mantissa width
`M`; `binary32`, `binary64`) has `2Z + 2` non-`NaN` values, `Z = (2^E − 1) 2^M`
(`F.zeroExp`). Malachite's *ordered representation* numbers them `0, …, 2Z + 1`
(`F.largestOrd`) in increasing order: `0` is `−∞`, `Z` is `−0`, `Z + 1` is `+0`, `2Z + 1` is
`+∞`; the number `n ≤ Z` is the negative float whose magnitude has bit pattern `Z − n`
(`F.negOrd`), and `n > Z` the positive float with bit pattern `n − Z − 1` (`F.posOrd`). The
magnitude with bit pattern `k = eK + f` (`K = 2^M`, `f < K`) is `F.mag k = u · F.magUnits k`,
with `u = F.unit` the least positive float (`2^-149`, `2^-1074`) and

  `magUnits k = f` for `e = 0` (subnormal), `(K + f) 2^(e−1)` for `e ≥ 1`,

strictly increasing in `k` (`magUnits_strictMono`). `F.ordVal n` is the real value of the float
number `n` (`−0` and `+0` both have value `0`: `ordVal_eq_zero_iff`), and `F.ordEVal n` its
value in `EReal`, with `⊥` and `⊤` at the two ends; both are monotone.

**The distribution.** `uniformFloatInclusiveRange α β = uniformIcc α β` on the ordered
representations `α ≤ β` of `a` and `b`; `uniformFloatRange α β` is the same on `[α, β − 1]`.
With `n = β − α + 1` floats:

* each float has probability `1/n` and all are modes (`UniformIcc.measure_singleton`,
  `UniformIcc.isMode_iff`); **the two zeros are two slots**, so the value `0` has probability
  `2/n` when both are in the range (`measure_ordVal_eq_zero`);
* **medians**: with `lo = α + ⌊(n − 1)/2⌋` and `hi = α + ⌊n/2⌋` the middle floats, the medians of
  the value are exactly the points of `[value lo, value hi]`, in `EReal` (`isEMedian_iff`, valid
  with infinite ends) and in `ℝ` (`isMedian_iff`);
* **mean**, for a range of finite floats: `(S₁(β + 1) − S₁(α))/n`, where
  `S₁(n) = u · ∑_{i < |n − Z − 1|} magUnits i` (`F.ordSum1`, `mean_eq`); it is `0` for a range
  symmetric about zero (`mean_symm`);
* **variance**: `(S₂(β + 1) − S₂(α))/n − mean²` with the signed sum of squares `S₂`
  (`F.ordSum2`, `variance_eq`);
* the sums are in closed form (`magSum1_subnormal`, `magSum1_normal`, `magSum2_subnormal`,
  `magSum2_normal`): below index `K(e + 1) + f`,

    `∑ magUnits = K(K − 1)/2 + (2^e − 1) K(3K − 1)/2 + 2^e (fK + f(f − 1)/2)`.

**Skewness and kurtosis.** The raw moments of a range of finite floats are
`m_p = (S_p(β + 1) − S_p(α))/n` (`F.rangeMoment`, `moment_eq`) with the signed power sums
`S_p` (`F.ordPowSum`; closed forms `magPowSum_three_normal`, `magPowSum_four_normal`), so

* the skewness is `(m₃ − 3 m₁ m₂ + 2 m₁³)/(m₂ − m₁²)^(3/2)` (`skewness_eq`) and the excess
  kurtosis `(m₄ − 4 m₁ m₃ + 6 m₁² m₂ − 3 m₁⁴)/(m₂ − m₁²)² − 3` (`excessKurtosis_eq`);
* a range symmetric about zero has skewness `0` and excess kurtosis `m₄/m₂² − 3`
  (`skewness_symm`, `excessKurtosis_symm`);
* where the floats are evenly spaced (inside one binade, or among the subnormals and the first
  binade) the value is an affine function of a uniform integer: the skewness is `0` and the
  excess kurtosis is `−6(n² + 1)/(5(n² − 1))`, close to `−6/5` (`skewness_binade`,
  `excessKurtosis_binade`, `skewness_low`, `excessKurtosis_low`).

Across binades the distribution is far from uniform on the reals: each binade has the same
number of floats, so the value is roughly log-uniform and most of the mass sits near zero.
Evaluating the formulas (not formalized): for `f32`, the range `[+0, MAX]` has skewness `12.36`
and excess kurtosis `169.9`, `[+0, 1]` has `8.65` and `82.4`, `[1, 4)` has `0.416` and `−1.105`;
for `f64`, `[+0, MAX]` has `35.3` and `1394`. Over `N` whole binades the skewness grows like
`√N` and the excess kurtosis like `N`.

**Infinite ends.** Probabilities, modes and medians need no finiteness: `−∞` and `+∞` are slots
like the others, with probability `1/n`, and the `EReal` medians cover them. The mean and the
variance are Bochner integrals of a real-valued variable, so they do not exist for a range that
contains an infinity (the value would be `±∞`, or undefined with both). What does exist is the
distribution conditioned on a finite value, which is the uniform distribution on the range
without its infinite ends (`cond_finite`, from `UniformIcc.cond_eq`), to which `mean_eq` and
`variance_eq` apply.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- A binary floating-point format: the widths of the exponent and mantissa fields. -/
structure FloatFormat where
  /-- The width of the exponent field (`8` for `f32`, `11` for `f64`). -/
  expWidth : ℕ
  /-- The width of the mantissa field (`23` for `f32`, `52` for `f64`). -/
  mantWidth : ℕ

namespace FloatFormat

/-- IEEE binary32 (`f32`). -/
def binary32 : FloatFormat := ⟨8, 23⟩

/-- IEEE binary64 (`f64`). -/
def binary64 : FloatFormat := ⟨11, 52⟩

variable (F : FloatFormat)

/-- `K = 2^M`, the number of floats in a binade. -/
def radix : ℕ := 2 ^ F.mantWidth

/-- `Z = (2^E − 1) 2^M`: the bit pattern of `+∞`, and the ordered representation of `−0`. -/
def zeroExp : ℕ := (2 ^ F.expWidth - 1) * 2 ^ F.mantWidth

/-- `2Z + 1`, the ordered representation of `+∞` (`LARGEST_ORDERED_REPRESENTATION`). -/
def largestOrd : ℕ := 2 * F.zeroExp + 1

/-- The magnitude with bit pattern `k`, in units of the least positive float. -/
def magUnits (k : ℕ) : ℕ :=
  if k / F.radix = 0 then k % F.radix else (F.radix + k % F.radix) * 2 ^ (k / F.radix - 1)

/-- The least positive float, `2^(2 − 2^(E−1) − M)`. -/
noncomputable def unit : ℝ := (2 : ℝ) ^ ((2 : ℤ) - 2 ^ (F.expWidth - 1) - F.mantWidth)

/-- The magnitude with bit pattern `k`. -/
noncomputable def mag (k : ℕ) : ℝ := F.unit * F.magUnits k

/-- The ordered representation of the negative float whose magnitude has bit pattern `k`. -/
def negOrd (k : ℕ) : ℤ := F.zeroExp - k

/-- The ordered representation of the positive float whose magnitude has bit pattern `k`. -/
def posOrd (k : ℕ) : ℤ := F.zeroExp + 1 + k

/-- The real value of the float with ordered representation `n`. -/
noncomputable def ordVal (n : ℤ) : ℝ :=
  if n ≤ F.zeroExp then -F.mag (F.zeroExp - n).toNat else F.mag (n - F.zeroExp - 1).toNat

/-- The value of the float with ordered representation `n`, with `−∞` and `+∞`. -/
noncomputable def ordEVal (n : ℤ) : EReal :=
  if n ≤ 0 then ⊥ else if (F.largestOrd : ℤ) ≤ n then ⊤ else (F.ordVal n : EReal)

/-- `∑_{i<k} magUnits i`. -/
noncomputable def magSum1 (k : ℕ) : ℝ := ∑ i ∈ range k, (F.magUnits i : ℝ)

/-- `∑_{i<k} (magUnits i)²`. -/
noncomputable def magSum2 (k : ℕ) : ℝ := ∑ i ∈ range k, (F.magUnits i : ℝ) ^ 2

/-- `S₁(n)`: the sum of the values of the floats from `+0` up to (not including) `n`, or of
the magnitudes from `n` up to `−0`. -/
noncomputable def ordSum1 (n : ℤ) : ℝ := F.unit * F.magSum1 (n - F.zeroExp - 1).natAbs

/-- `S₂(n)`: the sum of the squared values of the floats from `+0` up to `n`, or minus that
from `n` up to `−0`. -/
noncomputable def ordSum2 (n : ℤ) : ℝ :=
  (if (F.zeroExp : ℤ) + 1 ≤ n then 1 else -1)
    * (F.unit ^ 2 * F.magSum2 (n - F.zeroExp - 1).natAbs)

/-! ### The two formats -/

theorem binary32_zeroExp : binary32.zeroExp = 2139095040 := by decide

theorem binary32_largestOrd : binary32.largestOrd = 4278190081 := by decide

theorem binary64_zeroExp : binary64.zeroExp = 9218868437227405312 := by decide

theorem binary32_unit : binary32.unit = (2 : ℝ) ^ (-149 : ℤ) := by
  unfold unit binary32; norm_num

theorem binary64_unit : binary64.unit = (2 : ℝ) ^ (-1074 : ℤ) := by
  unfold unit binary64; norm_num

/-- `1.0f32` has ordered representation `3204448257`. -/
example : binary32.magUnits (3204448257 - (binary32.zeroExp + 1)) = 2 ^ 149 := by decide

/-! ### Magnitudes -/

theorem radix_pos : 0 < F.radix := Nat.two_pow_pos _

theorem unit_pos : 0 < F.unit := zpow_pos (by norm_num) _

theorem magUnits_mk (e : ℕ) {f : ℕ} (hf : f < F.radix) :
    F.magUnits (F.radix * e + f) = if e = 0 then f else (F.radix + f) * 2 ^ (e - 1) := by
  unfold magUnits
  rw [Nat.mul_add_div F.radix_pos, Nat.div_eq_of_lt hf, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hf]

/-- Subnormal magnitudes are their bit patterns. -/
theorem magUnits_of_lt {k : ℕ} (hk : k < F.radix) : F.magUnits k = k := by
  have := F.magUnits_mk 0 hk
  simpa using this

@[simp] theorem magUnits_zero : F.magUnits 0 = 0 := F.magUnits_of_lt F.radix_pos

theorem magUnits_lt_succ (k : ℕ) : F.magUnits k < F.magUnits (k + 1) := by
  obtain ⟨e, f, hf, rfl⟩ : ∃ e f, f < F.radix ∧ k = F.radix * e + f :=
    ⟨k / F.radix, k % F.radix, Nat.mod_lt _ F.radix_pos, (Nat.div_add_mod k F.radix).symm⟩
  rw [F.magUnits_mk e hf]
  by_cases hf1 : f + 1 < F.radix
  · rw [add_assoc, F.magUnits_mk e hf1]
    split_ifs
    · omega
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have hfe : f + 1 = F.radix := by omega
    rw [show F.radix * e + f + 1 = F.radix * (e + 1) + 0 by
        rw [mul_add, mul_one, add_assoc, hfe, add_zero],
      F.magUnits_mk (e + 1) F.radix_pos, ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel, add_zero]
    rcases e with _ | e
    · simp only [↓reduceIte, pow_zero, mul_one]; omega
    · rw [ite_eq_right (Nat.succ_ne_zero e), Nat.add_sub_cancel]
      calc (F.radix + f) * 2 ^ e < (F.radix * 2) * 2 ^ e :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos e)
        _ = F.radix * 2 ^ (e + 1) := by ring

/-- **The bit pattern orders the magnitudes.** -/
theorem magUnits_strictMono : StrictMono F.magUnits := strictMono_nat_of_lt_succ F.magUnits_lt_succ

theorem magUnits_eq_zero_iff (k : ℕ) : F.magUnits k = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have := F.magUnits_strictMono (Nat.pos_of_ne_zero hk)
    rw [magUnits_zero] at this
    omega
  · rintro rfl; exact F.magUnits_zero

theorem mag_nonneg (k : ℕ) : 0 ≤ F.mag k := mul_nonneg F.unit_pos.le (Nat.cast_nonneg _)

theorem mag_mono {k k' : ℕ} (h : k ≤ k') : F.mag k ≤ F.mag k' :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast F.magUnits_strictMono.monotone h) F.unit_pos.le

theorem mag_eq_zero_iff (k : ℕ) : F.mag k = 0 ↔ k = 0 := by
  unfold mag
  rw [mul_eq_zero, or_iff_right F.unit_pos.ne', Nat.cast_eq_zero, magUnits_eq_zero_iff]

/-! ### Values in order -/

theorem ordVal_negOrd (k : ℕ) : F.ordVal (F.negOrd k) = -F.mag k := by
  unfold ordVal negOrd
  rw [ite_eq_left (by omega), show ((F.zeroExp : ℤ) - (F.zeroExp - k)).toNat = k by omega]

theorem ordVal_posOrd (k : ℕ) : F.ordVal (F.posOrd k) = F.mag k := by
  unfold ordVal posOrd
  rw [ite_eq_right (by omega), show ((F.zeroExp : ℤ) + 1 + k - F.zeroExp - 1).toNat = k by omega]

/-- **The ordered representation orders the values.** -/
theorem ordVal_monotone : Monotone F.ordVal := by
  intro n n' h
  unfold ordVal
  by_cases h1 : n ≤ F.zeroExp <;> by_cases h2 : n' ≤ F.zeroExp
  · rw [ite_eq_left h1, ite_eq_left h2, neg_le_neg_iff]
    exact F.mag_mono (by omega)
  · rw [ite_eq_left h1, ite_eq_right h2]
    exact (neg_nonpos.mpr (F.mag_nonneg _)).trans (F.mag_nonneg _)
  · omega
  · rw [ite_eq_right h1, ite_eq_right h2]
    exact F.mag_mono (by omega)

/-- **Two floats have the value `0`**: `−0` and `+0`. -/
theorem ordVal_eq_zero_iff (n : ℤ) :
    F.ordVal n = 0 ↔ n = F.zeroExp ∨ n = F.zeroExp + 1 := by
  unfold ordVal
  by_cases h1 : n ≤ F.zeroExp
  · rw [ite_eq_left h1, neg_eq_zero, mag_eq_zero_iff]
    omega
  · rw [ite_eq_right h1, mag_eq_zero_iff]
    omega

/-- Negation reverses the order. -/
theorem ordVal_symm (n : ℤ) : F.ordVal (F.largestOrd - n) = -F.ordVal n := by
  unfold ordVal largestOrd
  by_cases h1 : n ≤ F.zeroExp
  · rw [ite_eq_right (by push_cast; omega), ite_eq_left h1, neg_neg]
    congr 2
    push_cast
    omega
  · rw [ite_eq_left (by push_cast; omega), ite_eq_right h1]
    congr 3
    push_cast
    omega

theorem ordEVal_zero : F.ordEVal 0 = ⊥ := by
  unfold ordEVal; rw [ite_eq_left le_rfl]

theorem ordEVal_largestOrd : F.ordEVal F.largestOrd = ⊤ := by
  unfold ordEVal largestOrd
  rw [ite_eq_right (by push_cast; omega), ite_eq_left le_rfl]

theorem ordEVal_of_finite {n : ℤ} (h1 : 0 < n) (h2 : n < F.largestOrd) :
    F.ordEVal n = (F.ordVal n : EReal) := by
  unfold ordEVal
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem ordEVal_monotone : Monotone F.ordEVal := by
  intro n n' h
  by_cases h1 : n ≤ 0
  · unfold ordEVal; rw [ite_eq_left h1]; exact bot_le
  by_cases h2 : (F.largestOrd : ℤ) ≤ n'
  · unfold ordEVal
    rw [ite_eq_right (show ¬n' ≤ 0 by omega), ite_eq_left h2]
    exact le_top
  · rw [F.ordEVal_of_finite (by omega) (by omega), F.ordEVal_of_finite (by omega) (by omega),
      EReal.coe_le_coe_iff]
    exact F.ordVal_monotone h

/-! ### Sums of magnitudes in closed form -/

theorem magSum1_succ (k : ℕ) : F.magSum1 (k + 1) = F.magSum1 k + F.magUnits k :=
  sum_range_succ _ _

theorem magSum2_succ (k : ℕ) : F.magSum2 (k + 1) = F.magSum2 k + (F.magUnits k : ℝ) ^ 2 :=
  sum_range_succ _ _

/-- The subnormal magnitudes: `∑_{i<f} i = f(f − 1)/2`. -/
theorem magSum1_subnormal : ∀ f : ℕ, f ≤ F.radix → F.magSum1 f = (f : ℝ) * (f - 1) / 2
  | 0, _ => by simp [magSum1]
  | f + 1, hf => by
    rw [magSum1_succ, magSum1_subnormal f (by omega), F.magUnits_of_lt (by omega)]
    push_cast
    ring

theorem magSum2_subnormal : ∀ f : ℕ, f ≤ F.radix →
    F.magSum2 f = ((f : ℝ) - 1) * f * (2 * f - 1) / 6
  | 0, _ => by simp [magSum2]
  | f + 1, hf => by
    rw [magSum2_succ, magSum2_subnormal f (by omega), F.magUnits_of_lt (by omega)]
    push_cast
    ring

theorem magSum1_step (e : ℕ) : ∀ f : ℕ, f ≤ F.radix →
    F.magSum1 (F.radix * (e + 1) + f)
      = F.magSum1 (F.radix * (e + 1)) + 2 ^ e * ((f : ℝ) * F.radix + f * (f - 1) / 2)
  | 0, _ => by simp
  | f + 1, hf => by
    rw [← add_assoc, magSum1_succ, magSum1_step e f (by omega),
      F.magUnits_mk (e + 1) (show f < F.radix by omega), ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel]
    push_cast
    ring

theorem magSum2_step (e : ℕ) : ∀ f : ℕ, f ≤ F.radix →
    F.magSum2 (F.radix * (e + 1) + f)
      = F.magSum2 (F.radix * (e + 1))
        + (2 ^ e) ^ 2 * ((f : ℝ) * F.radix ^ 2 + F.radix * f * (f - 1)
          + (f - 1) * f * (2 * f - 1) / 6)
  | 0, _ => by simp
  | f + 1, hf => by
    rw [← add_assoc, magSum2_succ, magSum2_step e f (by omega),
      F.magUnits_mk (e + 1) (show f < F.radix by omega), ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel]
    push_cast
    ring

/-- The magnitudes below binade `e + 1`. -/
theorem magSum1_block : ∀ e : ℕ, F.magSum1 (F.radix * (e + 1))
    = (F.radix : ℝ) * (F.radix - 1) / 2 + (2 ^ e - 1) * (F.radix * (3 * F.radix - 1) / 2)
  | 0 => by
    rw [zero_add, mul_one, F.magSum1_subnormal _ le_rfl]
    ring
  | e + 1 => by
    rw [show F.radix * (e + 1 + 1) = F.radix * (e + 1) + F.radix by ring,
      F.magSum1_step e _ le_rfl, magSum1_block e, pow_succ]
    ring

theorem magSum2_block : ∀ e : ℕ, F.magSum2 (F.radix * (e + 1))
    = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1) / 6
      + ((2 ^ e) ^ 2 - 1) / 3 * (F.radix * (14 * F.radix ^ 2 - 9 * F.radix + 1) / 6)
  | 0 => by
    rw [zero_add, mul_one, F.magSum2_subnormal _ le_rfl]
    ring
  | e + 1 => by
    rw [show F.radix * (e + 1 + 1) = F.radix * (e + 1) + F.radix by ring,
      F.magSum2_step e _ le_rfl, magSum2_block e, pow_succ]
    ring

/-- **The sum of the magnitudes below bit pattern `K(e + 1) + f`**, `f ≤ K`:
`K(K − 1)/2 + (2^e − 1) K(3K − 1)/2 + 2^e (fK + f(f − 1)/2)`, in units of the least float. -/
theorem magSum1_normal (e : ℕ) {f : ℕ} (hf : f ≤ F.radix) :
    F.magSum1 (F.radix * (e + 1) + f)
      = (F.radix : ℝ) * (F.radix - 1) / 2 + (2 ^ e - 1) * (F.radix * (3 * F.radix - 1) / 2)
        + 2 ^ e * ((f : ℝ) * F.radix + f * (f - 1) / 2) := by
  rw [F.magSum1_step e f hf, magSum1_block]

/-- **The sum of the squared magnitudes below bit pattern `K(e + 1) + f`**, `f ≤ K`. -/
theorem magSum2_normal (e : ℕ) {f : ℕ} (hf : f ≤ F.radix) :
    F.magSum2 (F.radix * (e + 1) + f)
      = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1) / 6
        + ((2 ^ e) ^ 2 - 1) / 3 * (F.radix * (14 * F.radix ^ 2 - 9 * F.radix + 1) / 6)
        + (2 ^ e) ^ 2 * ((f : ℝ) * F.radix ^ 2 + F.radix * f * (f - 1)
          + (f - 1) * f * (2 * f - 1) / 6) := by
  rw [F.magSum2_step e f hf, magSum2_block]

/-! ### Sums of values over a range -/

theorem ordSum1_succ (n : ℤ) : F.ordSum1 (n + 1) - F.ordSum1 n = F.ordVal n := by
  unfold ordSum1 ordVal
  by_cases h1 : n ≤ F.zeroExp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (F.zeroExp : ℤ) - n = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_left h1, show (n + 1 - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).natAbs = k + 1 by omega,
      show ((F.zeroExp : ℤ) - n).toNat = k by omega, magSum1_succ, mag]
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - F.zeroExp - 1 = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_right h1, show (n + 1 - F.zeroExp - 1).natAbs = k + 1 by omega,
      show (n - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).toNat = k by omega, magSum1_succ, mag]
    ring

theorem ordSum2_succ (n : ℤ) : F.ordSum2 (n + 1) - F.ordSum2 n = F.ordVal n ^ 2 := by
  unfold ordSum2 ordVal
  by_cases h1 : n ≤ F.zeroExp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (F.zeroExp : ℤ) - n = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_left h1, show (n + 1 - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).natAbs = k + 1 by omega,
      show ((F.zeroExp : ℤ) - n).toNat = k by omega, magSum2_succ, mag,
      ite_eq_right (show ¬(F.zeroExp : ℤ) + 1 ≤ n by omega)]
    by_cases h2 : (F.zeroExp : ℤ) + 1 ≤ n + 1
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_eq_left h2]
      simp [magSum2]
    · rw [ite_eq_right h2]
      ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - F.zeroExp - 1 = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_right h1, show (n + 1 - F.zeroExp - 1).natAbs = k + 1 by omega,
      show (n - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).toNat = k by omega, magSum2_succ, mag,
      ite_eq_left (show (F.zeroExp : ℤ) + 1 ≤ n + 1 by omega),
      ite_eq_left (show (F.zeroExp : ℤ) + 1 ≤ n by omega)]
    ring

theorem sum_ordVal {α β : ℤ} (h : α ≤ β) :
    ∑ k ∈ Icc α β, F.ordVal k = F.ordSum1 (β + 1) - F.ordSum1 α := by
  have key : ∀ j : ℕ, ∑ i ∈ range j, F.ordVal (α + i) = F.ordSum1 (α + j) - F.ordSum1 α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, ← F.ordSum1_succ (α + j)]
      push_cast
      ring_nf
  rw [UniformIcc.sum_Icc_eq h, key, show α + (UniformIcc.count α β : ℤ) = β + 1 by
    unfold UniformIcc.count; omega]

theorem sum_ordVal_sq {α β : ℤ} (h : α ≤ β) :
    ∑ k ∈ Icc α β, F.ordVal k ^ 2 = F.ordSum2 (β + 1) - F.ordSum2 α := by
  have key : ∀ j : ℕ, ∑ i ∈ range j, F.ordVal (α + i) ^ 2
      = F.ordSum2 (α + j) - F.ordSum2 α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, ← F.ordSum2_succ (α + j)]
      push_cast
      ring_nf
  rw [UniformIcc.sum_Icc_eq h, key, show α + (UniformIcc.count α β : ℤ) = β + 1 by
    unfold UniformIcc.count; omega]

/-! ### Higher powers -/

/-- `∑_{i<k} (magUnits i)^p`. -/
noncomputable def magPowSum (p k : ℕ) : ℝ := ∑ i ∈ range k, (F.magUnits i : ℝ) ^ p

/-- `S_p(n)`: the sum of the `p`-th powers of the values of the floats from `+0` up to (not
including) `n`, or minus that from `n` up to `−0`. -/
noncomputable def ordPowSum (p : ℕ) (n : ℤ) : ℝ :=
  (if (F.zeroExp : ℤ) + 1 ≤ n then 1 else -(-1) ^ p)
    * (F.unit ^ p * F.magPowSum p (n - F.zeroExp - 1).natAbs)

/-- `∑_{j<f} (K + j)³`. -/
noncomputable def binadeSum3 (K f : ℝ) : ℝ :=
  f * K ^ 3 + 3 * K ^ 2 * (f * (f - 1) / 2) + 3 * K * ((f - 1) * f * (2 * f - 1) / 6)
    + (f * (f - 1) / 2) ^ 2

/-- `∑_{j<f} (K + j)⁴`. -/
noncomputable def binadeSum4 (K f : ℝ) : ℝ :=
  f * K ^ 4 + 4 * K ^ 3 * (f * (f - 1) / 2) + 6 * K ^ 2 * ((f - 1) * f * (2 * f - 1) / 6)
    + 4 * K * (f * (f - 1) / 2) ^ 2 + (f - 1) * f * (2 * f - 1) * (3 * f ^ 2 - 3 * f - 1) / 30

theorem magPowSum_succ (p k : ℕ) :
    F.magPowSum p (k + 1) = F.magPowSum p k + (F.magUnits k : ℝ) ^ p :=
  sum_range_succ _ _

theorem magPowSum_one (k : ℕ) : F.magPowSum 1 k = F.magSum1 k := by
  simp [magPowSum, magSum1]

theorem magPowSum_two (k : ℕ) : F.magPowSum 2 k = F.magSum2 k := rfl

theorem ordPowSum_one (n : ℤ) : F.ordPowSum 1 n = F.ordSum1 n := by
  unfold ordPowSum ordSum1
  rw [magPowSum_one]
  split_ifs <;> ring

theorem ordPowSum_two (n : ℤ) : F.ordPowSum 2 n = F.ordSum2 n := by
  unfold ordPowSum ordSum2
  rw [magPowSum_two]
  split_ifs <;> ring

theorem magPowSum_three_subnormal : ∀ f : ℕ, f ≤ F.radix →
    F.magPowSum 3 f = ((f : ℝ) * (f - 1) / 2) ^ 2
  | 0, _ => by simp [magPowSum]
  | f + 1, hf => by
    rw [magPowSum_succ, magPowSum_three_subnormal f (by omega), F.magUnits_of_lt (by omega)]
    push_cast
    ring

theorem magPowSum_four_subnormal : ∀ f : ℕ, f ≤ F.radix →
    F.magPowSum 4 f = ((f : ℝ) - 1) * f * (2 * f - 1) * (3 * f ^ 2 - 3 * f - 1) / 30
  | 0, _ => by simp [magPowSum]
  | f + 1, hf => by
    rw [magPowSum_succ, magPowSum_four_subnormal f (by omega), F.magUnits_of_lt (by omega)]
    push_cast
    ring

theorem magPowSum_three_step (e : ℕ) : ∀ f : ℕ, f ≤ F.radix →
    F.magPowSum 3 (F.radix * (e + 1) + f)
      = F.magPowSum 3 (F.radix * (e + 1)) + (2 ^ e) ^ 3 * binadeSum3 F.radix f
  | 0, _ => by simp [binadeSum3]
  | f + 1, hf => by
    rw [← add_assoc, magPowSum_succ, magPowSum_three_step e f (by omega),
      F.magUnits_mk (e + 1) (show f < F.radix by omega), ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel]
    unfold binadeSum3
    push_cast
    ring

theorem magPowSum_four_step (e : ℕ) : ∀ f : ℕ, f ≤ F.radix →
    F.magPowSum 4 (F.radix * (e + 1) + f)
      = F.magPowSum 4 (F.radix * (e + 1)) + (2 ^ e) ^ 4 * binadeSum4 F.radix f
  | 0, _ => by simp [binadeSum4]
  | f + 1, hf => by
    rw [← add_assoc, magPowSum_succ, magPowSum_four_step e f (by omega),
      F.magUnits_mk (e + 1) (show f < F.radix by omega), ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel]
    unfold binadeSum4
    push_cast
    ring

theorem magPowSum_three_block : ∀ e : ℕ, F.magPowSum 3 (F.radix * (e + 1))
    = ((F.radix : ℝ) * (F.radix - 1) / 2) ^ 2
      + ((2 ^ e) ^ 3 - 1) / 7 * binadeSum3 F.radix F.radix
  | 0 => by
    rw [zero_add, mul_one, F.magPowSum_three_subnormal _ le_rfl]
    ring
  | e + 1 => by
    rw [show F.radix * (e + 1 + 1) = F.radix * (e + 1) + F.radix by ring,
      F.magPowSum_three_step e _ le_rfl, magPowSum_three_block e, pow_succ]
    ring

theorem magPowSum_four_block : ∀ e : ℕ, F.magPowSum 4 (F.radix * (e + 1))
    = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1)
        * (3 * F.radix ^ 2 - 3 * F.radix - 1) / 30
      + ((2 ^ e) ^ 4 - 1) / 15 * binadeSum4 F.radix F.radix
  | 0 => by
    rw [zero_add, mul_one, F.magPowSum_four_subnormal _ le_rfl]
    ring
  | e + 1 => by
    rw [show F.radix * (e + 1 + 1) = F.radix * (e + 1) + F.radix by ring,
      F.magPowSum_four_step e _ le_rfl, magPowSum_four_block e, pow_succ]
    ring

/-- **The sum of the cubed magnitudes below bit pattern `K(e + 1) + f`**, `f ≤ K`. -/
theorem magPowSum_three_normal (e : ℕ) {f : ℕ} (hf : f ≤ F.radix) :
    F.magPowSum 3 (F.radix * (e + 1) + f)
      = ((F.radix : ℝ) * (F.radix - 1) / 2) ^ 2
        + ((2 ^ e) ^ 3 - 1) / 7 * binadeSum3 F.radix F.radix
        + (2 ^ e) ^ 3 * binadeSum3 F.radix f := by
  rw [F.magPowSum_three_step e f hf, magPowSum_three_block]

/-- **The sum of the fourth powers of the magnitudes below bit pattern `K(e + 1) + f`**. -/
theorem magPowSum_four_normal (e : ℕ) {f : ℕ} (hf : f ≤ F.radix) :
    F.magPowSum 4 (F.radix * (e + 1) + f)
      = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1)
          * (3 * F.radix ^ 2 - 3 * F.radix - 1) / 30
        + ((2 ^ e) ^ 4 - 1) / 15 * binadeSum4 F.radix F.radix
        + (2 ^ e) ^ 4 * binadeSum4 F.radix f := by
  rw [F.magPowSum_four_step e f hf, magPowSum_four_block]

theorem ordPowSum_succ (p : ℕ) (n : ℤ) :
    F.ordPowSum p (n + 1) - F.ordPowSum p n = F.ordVal n ^ p := by
  unfold ordPowSum ordVal
  by_cases h1 : n ≤ F.zeroExp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (F.zeroExp : ℤ) - n = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_left h1, show (n + 1 - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).natAbs = k + 1 by omega,
      show ((F.zeroExp : ℤ) - n).toNat = k by omega, magPowSum_succ, mag,
      ite_eq_right (show ¬(F.zeroExp : ℤ) + 1 ≤ n by omega),
      neg_pow (F.unit * (F.magUnits k : ℝ)) p, mul_pow F.unit _ p]
    by_cases h2 : (F.zeroExp : ℤ) + 1 ≤ n + 1
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_eq_left h2, show F.magPowSum p 0 = 0 from sum_range_zero _]
      ring
    · rw [ite_eq_right h2]
      ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - F.zeroExp - 1 = k := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [ite_eq_right h1, show (n + 1 - F.zeroExp - 1).natAbs = k + 1 by omega,
      show (n - F.zeroExp - 1).natAbs = k by omega,
      show (n - F.zeroExp - 1).toNat = k by omega, magPowSum_succ, mag,
      ite_eq_left (show (F.zeroExp : ℤ) + 1 ≤ n + 1 by omega),
      ite_eq_left (show (F.zeroExp : ℤ) + 1 ≤ n by omega), mul_pow F.unit _ p]
    ring

theorem sum_ordVal_pow {α β : ℤ} (h : α ≤ β) (p : ℕ) :
    ∑ k ∈ Icc α β, F.ordVal k ^ p = F.ordPowSum p (β + 1) - F.ordPowSum p α := by
  have key : ∀ j : ℕ, ∑ i ∈ range j, F.ordVal (α + i) ^ p
      = F.ordPowSum p (α + j) - F.ordPowSum p α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, ← F.ordPowSum_succ p (α + j)]
      push_cast
      ring_nf
  rw [UniformIcc.sum_Icc_eq h, key, show α + (UniformIcc.count α β : ℤ) = β + 1 by
    unfold UniformIcc.count; omega]

/-- Within a binade the positive floats are evenly spaced. -/
theorem ordVal_posOrd_binade (e : ℕ) {k : ℕ} (h1 : F.radix * (e + 1) ≤ k)
    (h2 : k < F.radix * (e + 2)) :
    F.ordVal (F.posOrd k) = F.unit * 2 ^ e * ((k : ℝ) - F.radix * e) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hf : f < F.radix := by
    have : F.radix * (e + 2) = F.radix * (e + 1) + F.radix := by ring
    omega
  rw [ordVal_posOrd, mag, F.magUnits_mk (e + 1) hf, ite_eq_right (Nat.succ_ne_zero e),
    Nat.add_sub_cancel]
  push_cast
  ring

/-- The subnormal floats and the first binade are evenly spaced. -/
theorem ordVal_posOrd_low {k : ℕ} (h : k < 2 * F.radix) : F.ordVal (F.posOrd k) = F.unit * k := by
  rw [ordVal_posOrd, mag]
  by_cases hk : k < F.radix
  · rw [F.magUnits_of_lt hk]
  · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    have := F.magUnits_mk 1 (show f < F.radix by omega)
    rw [mul_one] at this
    rw [this]
    simp

end FloatFormat

/-! ### Two facts about the uniform distribution on an integer range -/

namespace UniformIcc

variable {a b : ℤ}

/-- **Medians of a monotone function** of a uniform integer: with `lo` and `hi` the middle
values, at least half of the mass has `g ≤ t` and at least half `t ≤ g` exactly when
`g lo ≤ t ≤ g hi`. -/
theorem half_le_iff_of_monotone {γ : Type*} [LinearOrder γ] (h : a ≤ b) {g : ℤ → γ}
    (hg : Monotone g) (t : γ) :
    ((2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | g k ≤ t} ∧ (2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | t ≤ g k}) ↔
      g (a + ((count a b - 1) / 2 : ℕ)) ≤ t ∧ t ≤ g (a + (count a b / 2 : ℕ)) := by
  set lo : ℤ := a + ((count a b - 1) / 2 : ℕ) with hlo
  set hi : ℤ := a + (count a b / 2 : ℕ) with hhi
  have hlohi : lo ≤ hi := by
    have := Nat.div_le_div_right (c := 2) (Nat.sub_le (count a b) 1)
    omega
  have hset1 : ∀ c : ℤ, {k : ℤ | intVal k ≤ (c : ℝ)} = {k | k ≤ c} := by
    intro c; ext k; simp [intVal]
  have hset2 : ∀ c : ℤ, {k : ℤ | (c : ℝ) ≤ intVal k} = {k | c ≤ k} := by
    intro c; ext k; simp [intVal]
  have h1 : (2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | k ≤ lo} := by
    have := ((isMedian_iff h (lo : ℝ)).mpr ⟨le_rfl, by exact_mod_cast hlohi⟩).1
    rwa [hset1] at this
  have h2 : (2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | hi ≤ k} := by
    have := ((isMedian_iff h (hi : ℝ)).mpr ⟨by exact_mod_cast hlohi, le_rfl⟩).2
    rwa [hset2] at this
  have h3 : ¬(2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | k ≤ lo - 1} := by
    intro hc
    have hm : IsMedian intVal (uniformIcc a b) ((lo - 1 : ℤ) : ℝ) :=
      ⟨by rwa [hset1], by
        rw [hset2]
        exact h2.trans (measure_mono fun k hk => by
          simp only [Set.mem_ofPred_eq] at hk ⊢; omega)⟩
    have := ((isMedian_iff h _).mp hm).1
    have : lo ≤ lo - 1 := by exact_mod_cast this
    omega
  have h4 : ¬(2⁻¹ : ℝ≥0∞) ≤ uniformIcc a b {k | hi + 1 ≤ k} := by
    intro hc
    have hm : IsMedian intVal (uniformIcc a b) ((hi + 1 : ℤ) : ℝ) :=
      ⟨by
        rw [hset1]
        exact h1.trans (measure_mono fun k hk => by
          simp only [Set.mem_ofPred_eq] at hk ⊢; omega), by rwa [hset2]⟩
    have := ((isMedian_iff h _).mp hm).2
    have : hi + 1 ≤ hi := by exact_mod_cast this
    omega
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra hlt
      push Not at hlt
      exact h3 (ha.trans (measure_mono fun k hk => by
        simp only [Set.mem_ofPred_eq] at hk ⊢
        by_contra hk'
        exact absurd (hg (show lo ≤ k by omega)) (not_le.mpr (lt_of_le_of_lt hk hlt))))
    · by_contra hlt
      push Not at hlt
      exact h4 (hb.trans (measure_mono fun k hk => by
        simp only [Set.mem_ofPred_eq] at hk ⊢
        by_contra hk'
        exact absurd (hg (show k ≤ hi by omega)) (not_le.mpr (lt_of_lt_of_le hlt hk))))
  · rintro ⟨ha, hb⟩
    exact ⟨h1.trans (measure_mono fun k hk => (hg hk).trans ha),
      h2.trans (measure_mono fun k hk => hb.trans (hg hk))⟩

/-- **Conditioning on a subrange** gives the uniform distribution on it: if, within `[a, b]`,
the event `S` is the subrange `[c, d]`, then `uniformIcc a b` conditioned on `S` is
`uniformIcc c d`. -/
theorem cond_eq {c d : ℤ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {S : Set ℤ}
    (hS : ∀ k, a ≤ k → k ≤ b → (k ∈ S ↔ c ≤ k ∧ k ≤ d)) :
    (uniformIcc a b)[|S] = uniformIcc c d := by
  classical
  have hn : (count a b : ℝ≥0∞) ≠ 0 := by exact_mod_cast (count_pos (by omega : a ≤ b)).ne'
  have hm : (count c d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (count_pos hcd).ne'
  have hSm : uniformIcc a b S = (count c d : ℝ≥0∞) / count a b := by
    rw [uniformIcc, Measure.uniformOfFinset_apply, card_Icc]
    congr 2
    rw [show ({x ∈ Icc a b | x ∈ S} : Finset ℤ) = Icc c d by
      ext k
      rw [Finset.mem_filter]
      simp only [mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact (hS k h1 h2).mp h3
      · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, (hS k (by omega) (by omega)).mpr ⟨h1, h2⟩⟩]
    exact Int.card_Icc c d
  refine Measure.ext_of_singleton fun k => ?_
  rw [cond_apply MeasurableSet.of_discrete, hSm, measure_singleton]
  by_cases hk : c ≤ k ∧ k ≤ d
  · have hkS : k ∈ S := (hS k (by omega) (by omega)).mpr hk
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hkS), measure_singleton,
      ite_eq_left (by omega), ite_eq_left hk, ENNReal.inv_div (Or.inl (by simp)) (Or.inl hn),
      div_eq_mul_inv, mul_comm (count a b : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hn (by simp), mul_one]
  · rw [ite_eq_right hk]
    have h0 : uniformIcc a b (S ∩ {k}) = 0 := by
      by_cases hab : a ≤ k ∧ k ≤ b
      · have hkS : k ∉ S := fun hmem => hk ((hS k hab.1 hab.2).mp hmem)
        rw [Set.inter_singleton_eq_empty.mpr hkS, measure_empty]
      · exact measure_mono_null Set.inter_subset_right (by
          rw [measure_singleton, ite_eq_right hab])
    rw [h0, mul_zero]

/-- Central moments depend only on the values on the range. -/
theorem centralMoment_congr {g g' : ℤ → ℝ} (hg : ∀ k, a ≤ k → k ≤ b → g k = g' k) (p : ℕ) :
    centralMoment g p (uniformIcc a b) = centralMoment g' p (uniformIcc a b) := by
  have hs : ∑ k ∈ Icc a b, g k = ∑ k ∈ Icc a b, g' k :=
    sum_congr rfl fun k hk => hg k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, integral_eq]
  rw [hs]
  congr 1
  exact sum_congr rfl fun k hk => by rw [hg k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]

/-- Central moments of an affine function of a uniform integer. -/
theorem centralMoment_affine (h : a ≤ b) (A B : ℝ) (p : ℕ) :
    centralMoment (fun k => A + B * intVal k) p (uniformIcc a b)
      = B ^ p * centralMoment intVal p (uniformIcc a b) := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, integral_eq]
  have hmean : (∑ k ∈ Icc a b, (A + B * intVal k)) / count a b
      = A + B * ((∑ k ∈ Icc a b, intVal k) / count a b) := by
    rw [sum_add_distrib, sum_const, card_Icc, nsmul_eq_mul, ← mul_sum]
    field_simp
  have key : ∀ E : ℝ, ∑ k ∈ Icc a b, (A + B * intVal k - (A + B * E)) ^ p
      = B ^ p * ∑ k ∈ Icc a b, (intVal k - E) ^ p := by
    intro E
    rw [mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_pow]
    congr 1
    ring
  rw [hmean, key, mul_div_assoc]

/-- The variance from the raw moments. -/
theorem centralMoment_two_of (h : a ≤ b) (g : ℤ → ℝ) :
    centralMoment g 2 (uniformIcc a b)
      = ∫ k, g k ^ 2 ∂(uniformIcc a b) - (∫ k, g k ∂(uniformIcc a b)) ^ 2 := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, integral_eq]
  set S₁ := ∑ k ∈ Icc a b, g k
  set S₂ := ∑ k ∈ Icc a b, g k ^ 2
  have hsum : ∀ E : ℝ, ∑ k ∈ Icc a b, (g k - E) ^ 2 = S₂ - 2 * E * S₁ + count a b * E ^ 2 := by
    intro E
    rw [sum_congr rfl fun k _ => show (g k - E) ^ 2 = g k ^ 2 - 2 * E * g k + E ^ 2 by ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_Icc, nsmul_eq_mul]
    rfl
  rw [hsum]
  field_simp
  ring

/-- The third central moment from the raw moments: `m₃ − 3 m₁ m₂ + 2 m₁³`. -/
theorem centralMoment_three_of (h : a ≤ b) (g : ℤ → ℝ) :
    centralMoment g 3 (uniformIcc a b)
      = ∫ k, g k ^ 3 ∂(uniformIcc a b)
        - 3 * (∫ k, g k ∂(uniformIcc a b)) * ∫ k, g k ^ 2 ∂(uniformIcc a b)
        + 2 * (∫ k, g k ∂(uniformIcc a b)) ^ 3 := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, integral_eq]
  set S₁ := ∑ k ∈ Icc a b, g k
  set S₂ := ∑ k ∈ Icc a b, g k ^ 2
  set S₃ := ∑ k ∈ Icc a b, g k ^ 3
  have hsum : ∀ E : ℝ, ∑ k ∈ Icc a b, (g k - E) ^ 3
      = S₃ - 3 * E * S₂ + 3 * E ^ 2 * S₁ - count a b * E ^ 3 := by
    intro E
    rw [sum_congr rfl fun k _ => show (g k - E) ^ 3
      = g k ^ 3 - 3 * E * g k ^ 2 + 3 * E ^ 2 * g k - E ^ 3 by ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_Icc, nsmul_eq_mul]
    rfl
  rw [hsum]
  field_simp
  ring

/-- The fourth central moment from the raw moments: `m₄ − 4 m₁ m₃ + 6 m₁² m₂ − 3 m₁⁴`. -/
theorem centralMoment_four_of (h : a ≤ b) (g : ℤ → ℝ) :
    centralMoment g 4 (uniformIcc a b)
      = ∫ k, g k ^ 4 ∂(uniformIcc a b)
        - 4 * (∫ k, g k ∂(uniformIcc a b)) * ∫ k, g k ^ 3 ∂(uniformIcc a b)
        + 6 * (∫ k, g k ∂(uniformIcc a b)) ^ 2 * ∫ k, g k ^ 2 ∂(uniformIcc a b)
        - 3 * (∫ k, g k ∂(uniformIcc a b)) ^ 4 := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, integral_eq]
  set S₁ := ∑ k ∈ Icc a b, g k
  set S₂ := ∑ k ∈ Icc a b, g k ^ 2
  set S₃ := ∑ k ∈ Icc a b, g k ^ 3
  set S₄ := ∑ k ∈ Icc a b, g k ^ 4
  have hsum : ∀ E : ℝ, ∑ k ∈ Icc a b, (g k - E) ^ 4
      = S₄ - 4 * E * S₃ + 6 * E ^ 2 * S₂ - 4 * E ^ 3 * S₁ + count a b * E ^ 4 := by
    intro E
    rw [sum_congr rfl fun k _ => show (g k - E) ^ 4
      = g k ^ 4 - 4 * E * g k ^ 3 + 6 * E ^ 2 * g k ^ 2 - 4 * E ^ 3 * g k + E ^ 4 by ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_Icc, nsmul_eq_mul]
    rfl
  rw [hsum]
  field_simp
  ring

end UniformIcc

/-! ### The distribution -/

/-- Malachite's `random_primitive_float_inclusive_range(a, b)`, on the ordered representations
`α ≤ β` of `a` and `b`: each float of the range is equally likely. -/
noncomputable def uniformFloatInclusiveRange (α β : ℤ) : Measure ℤ := uniformIcc α β

/-- Malachite's `random_primitive_float_range(a, b)`: the floats of `[a, b)`. -/
noncomputable def uniformFloatRange (α β : ℤ) : Measure ℤ := uniformFloatInclusiveRange α (β - 1)

theorem stdDev_pow_four {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    stdDev X μ ^ 4 = variance X μ ^ 2 := by
  rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]

/-- `t` is a median of the extended-real variable `X`. -/
def IsEMedian {Ω : Type*} [MeasurableSpace Ω] (X : Ω → EReal) (μ : Measure Ω) (t : EReal) :
    Prop :=
  (2⁻¹ : ℝ≥0∞) ≤ μ {ω | X ω ≤ t} ∧ (2⁻¹ : ℝ≥0∞) ≤ μ {ω | t ≤ X ω}

namespace UniformFloat

open FloatFormat UniformIcc

variable (F : FloatFormat) {α β : ℤ}

/-- **The two zeros are two slots**: with `−0` and `+0` both in the range, the value `0` has
probability `2/n`. -/
theorem measure_ordVal_eq_zero (hα : α ≤ F.zeroExp) (hβ : (F.zeroExp : ℤ) + 1 ≤ β) :
    uniformFloatInclusiveRange α β {n | F.ordVal n = 0} = 2 * (count α β : ℝ≥0∞)⁻¹ := by
  unfold uniformFloatInclusiveRange
  rw [show {n : ℤ | F.ordVal n = 0} = {(F.zeroExp : ℤ)} ∪ {(F.zeroExp : ℤ) + 1} by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      exact F.ordVal_eq_zero_iff n,
    measure_union (by simp) (measurableSet_singleton _), measure_singleton, measure_singleton,
    ite_eq_left (by omega), ite_eq_left (by omega), two_mul]

/-- **The medians in `EReal`**, infinite ends included: exactly the points between the values of
the two middle floats. -/
theorem isEMedian_iff (h : α ≤ β) (t : EReal) :
    IsEMedian F.ordEVal (uniformFloatInclusiveRange α β) t ↔
      F.ordEVal (α + ((count α β - 1) / 2 : ℕ)) ≤ t ∧ t ≤ F.ordEVal (α + (count α β / 2 : ℕ)) :=
  half_le_iff_of_monotone h F.ordEVal_monotone t

/-- **The medians of the real value**: exactly the reals between the values of the two middle
floats. -/
theorem isMedian_iff (h : α ≤ β) (t : ℝ) :
    IsMedian F.ordVal (uniformFloatInclusiveRange α β) t ↔
      F.ordVal (α + ((count α β - 1) / 2 : ℕ)) ≤ t ∧ t ≤ F.ordVal (α + (count α β / 2 : ℕ)) :=
  half_le_iff_of_monotone h F.ordVal_monotone t

/-- **The mean** of a range of finite floats: `(S₁(β + 1) − S₁(α))/n`. -/
theorem mean_eq (h : α ≤ β) :
    ∫ n, F.ordVal n ∂(uniformFloatInclusiveRange α β)
      = (F.ordSum1 (β + 1) - F.ordSum1 α) / count α β := by
  unfold uniformFloatInclusiveRange
  rw [integral_eq, F.sum_ordVal h]

/-- **A range symmetric about zero** (`b = −a`) has mean `0`. -/
theorem mean_symm (h : α ≤ β) (hs : α + β = F.largestOrd) :
    ∫ n, F.ordVal n ∂(uniformFloatInclusiveRange α β) = 0 := by
  rw [mean_eq F h]
  unfold ordSum1
  rw [show (β + 1 - F.zeroExp - 1).natAbs = (α - F.zeroExp - 1).natAbs by
    unfold largestOrd at hs; push_cast at hs; omega, sub_self, zero_div]

/-- The second moment: `(S₂(β + 1) − S₂(α))/n`. -/
theorem moment_two_eq (h : α ≤ β) :
    ∫ n, F.ordVal n ^ 2 ∂(uniformFloatInclusiveRange α β)
      = (F.ordSum2 (β + 1) - F.ordSum2 α) / count α β := by
  unfold uniformFloatInclusiveRange
  rw [integral_eq, F.sum_ordVal_sq h]

/-- **The variance** of a range of finite floats: `(S₂(β + 1) − S₂(α))/n − mean²`. -/
theorem variance_eq (h : α ≤ β) :
    variance F.ordVal (uniformFloatInclusiveRange α β)
      = (F.ordSum2 (β + 1) - F.ordSum2 α) / count α β
        - ((F.ordSum1 (β + 1) - F.ordSum1 α) / count α β) ^ 2 := by
  have hn : (count α β : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq F h]
  set E := (F.ordSum1 (β + 1) - F.ordSum1 α) / count α β with hE
  unfold uniformFloatInclusiveRange
  rw [integral_eq, show (fun k => (F.ordVal k - E) ^ 2)
      = fun k => F.ordVal k ^ 2 + (-2 * E * F.ordVal k + E ^ 2) by funext k; ring,
    sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_Icc, nsmul_eq_mul,
    F.sum_ordVal h, F.sum_ordVal_sq h,
    show F.ordSum1 (β + 1) - F.ordSum1 α = E * count α β by rw [hE]; field_simp]
  field_simp
  ring

/-! ### Skewness and kurtosis -/

/-- The `p`-th raw moment of a range of finite floats, `(S_p(β + 1) − S_p(α))/n`. -/
noncomputable def _root_.Azurite.Probability.FloatFormat.rangeMoment (F : FloatFormat)
    (α β : ℤ) (p : ℕ) : ℝ :=
  (F.ordPowSum p (β + 1) - F.ordPowSum p α) / count α β

/-- **The raw moments** of a range of finite floats. -/
theorem moment_eq (h : α ≤ β) (p : ℕ) :
    ∫ n, F.ordVal n ^ p ∂(uniformFloatInclusiveRange α β) = F.rangeMoment α β p := by
  unfold uniformFloatInclusiveRange rangeMoment
  rw [integral_eq, F.sum_ordVal_pow h]

theorem mean_eq_moment (h : α ≤ β) :
    ∫ n, F.ordVal n ∂(uniformFloatInclusiveRange α β) = F.rangeMoment α β 1 := by
  rw [← moment_eq F h 1]
  simp only [pow_one]

theorem variance_eq_moment (h : α ≤ β) :
    variance F.ordVal (uniformFloatInclusiveRange α β)
      = F.rangeMoment α β 2 - F.rangeMoment α β 1 ^ 2 := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← mean_eq_moment F h, ← moment_eq F h 2]
  exact centralMoment_two_of h _

/-- **The third central moment**: `m₃ − 3 m₁ m₂ + 2 m₁³`. -/
theorem centralMoment_three_eq (h : α ≤ β) :
    centralMoment F.ordVal 3 (uniformFloatInclusiveRange α β)
      = F.rangeMoment α β 3 - 3 * F.rangeMoment α β 1 * F.rangeMoment α β 2
        + 2 * F.rangeMoment α β 1 ^ 3 := by
  rw [← mean_eq_moment F h, ← moment_eq F h 2, ← moment_eq F h 3]
  exact centralMoment_three_of h _

/-- **The fourth central moment**: `m₄ − 4 m₁ m₃ + 6 m₁² m₂ − 3 m₁⁴`. -/
theorem centralMoment_four_eq (h : α ≤ β) :
    centralMoment F.ordVal 4 (uniformFloatInclusiveRange α β)
      = F.rangeMoment α β 4 - 4 * F.rangeMoment α β 1 * F.rangeMoment α β 3
        + 6 * F.rangeMoment α β 1 ^ 2 * F.rangeMoment α β 2 - 3 * F.rangeMoment α β 1 ^ 4 := by
  rw [← mean_eq_moment F h, ← moment_eq F h 2, ← moment_eq F h 3, ← moment_eq F h 4]
  exact centralMoment_four_of h _

/-- **The skewness** of a range of finite floats, from its raw moments. -/
theorem skewness_eq (h : α ≤ β) :
    skewness F.ordVal (uniformFloatInclusiveRange α β)
      = (F.rangeMoment α β 3 - 3 * F.rangeMoment α β 1 * F.rangeMoment α β 2
          + 2 * F.rangeMoment α β 1 ^ 3)
        / Real.sqrt (F.rangeMoment α β 2 - F.rangeMoment α β 1 ^ 2) ^ 3 := by
  rw [skewness, stdDev, centralMoment_three_eq F h, variance_eq_moment F h]

/-- **The excess kurtosis** of a range of finite floats, from its raw moments. -/
theorem excessKurtosis_eq (h : α ≤ β) :
    excessKurtosis F.ordVal (uniformFloatInclusiveRange α β)
      = (F.rangeMoment α β 4 - 4 * F.rangeMoment α β 1 * F.rangeMoment α β 3
          + 6 * F.rangeMoment α β 1 ^ 2 * F.rangeMoment α β 2 - 3 * F.rangeMoment α β 1 ^ 4)
        / (F.rangeMoment α β 2 - F.rangeMoment α β 1 ^ 2) ^ 2 - 3 := by
  rw [excessKurtosis, stdDev_pow_four, centralMoment_four_eq F h, variance_eq_moment F h]

/-- In a range symmetric about zero the odd raw moments vanish. -/
theorem rangeMoment_odd_symm (h : α ≤ β) (hs : α + β = F.largestOrd) {p : ℕ} (hp : Odd p) :
    F.rangeMoment α β p = 0 := by
  unfold rangeMoment ordPowSum
  unfold largestOrd at hs
  push_cast at hs
  rw [show (β + 1 - F.zeroExp - 1).natAbs = (α - F.zeroExp - 1).natAbs by omega,
    ite_eq_left (show (F.zeroExp : ℤ) + 1 ≤ β + 1 by omega),
    ite_eq_right (show ¬(F.zeroExp : ℤ) + 1 ≤ α by omega), hp.neg_one_pow, neg_neg, sub_self,
    zero_div]

/-- **A range symmetric about zero has skewness `0`.** -/
theorem skewness_symm (h : α ≤ β) (hs : α + β = F.largestOrd) :
    skewness F.ordVal (uniformFloatInclusiveRange α β) = 0 := by
  rw [skewness_eq F h, rangeMoment_odd_symm F h hs (by decide : Odd 1),
    rangeMoment_odd_symm F h hs (by decide : Odd 3)]
  simp

/-- **A range symmetric about zero** has excess kurtosis `m₄/m₂² − 3`. -/
theorem excessKurtosis_symm (h : α ≤ β) (hs : α + β = F.largestOrd) :
    excessKurtosis F.ordVal (uniformFloatInclusiveRange α β)
      = F.rangeMoment α β 4 / F.rangeMoment α β 2 ^ 2 - 3 := by
  rw [excessKurtosis_eq F h, rangeMoment_odd_symm F h hs (by decide : Odd 1),
    rangeMoment_odd_symm F h hs (by decide : Odd 3)]
  simp

/-- Where the floats of the range are evenly spaced, the skewness is `0`. -/
theorem skewness_of_affine (h : α ≤ β) {A B : ℝ}
    (hAB : ∀ k : ℤ, α ≤ k → k ≤ β → F.ordVal k = A + B * intVal k) :
    skewness F.ordVal (uniformFloatInclusiveRange α β) = 0 := by
  unfold skewness uniformFloatInclusiveRange
  rw [centralMoment_congr hAB, centralMoment_affine h, UniformIcc.centralMoment_three_eq h,
    mul_zero, zero_div]

/-- Where the floats of the range are evenly spaced, the excess kurtosis is that of the uniform
distribution on `n` integers, `−6(n² + 1)/(5(n² − 1))`. -/
theorem excessKurtosis_of_affine (h : α < β) {A B : ℝ} (hB : B ≠ 0)
    (hAB : ∀ k : ℤ, α ≤ k → k ≤ β → F.ordVal k = A + B * intVal k) :
    excessKurtosis F.ordVal (uniformFloatInclusiveRange α β)
      = -6 * ((count α β : ℝ) ^ 2 + 1) / (5 * ((count α β : ℝ) ^ 2 - 1)) := by
  rw [← UniformIcc.excessKurtosis_eq h]
  unfold excessKurtosis uniformFloatInclusiveRange
  rw [stdDev_pow_four, stdDev_pow_four,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_congr hAB, centralMoment_congr hAB, centralMoment_affine h.le,
    centralMoment_affine h.le, mul_pow, show (B ^ 2) ^ 2 = B ^ (2 * 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hB)]

/-- A range of positive floats, in terms of bit patterns. -/
theorem affine_of_posOrd {k₀ k₁ : ℕ} {A B : ℝ}
    (hk : ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → F.ordVal (F.posOrd k) = A + B * k) (j : ℤ)
    (h1 : F.posOrd k₀ ≤ j) (h2 : j ≤ F.posOrd k₁) :
    F.ordVal j = (A - B * (F.zeroExp + 1)) + B * intVal j := by
  unfold posOrd at h1 h2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = F.posOrd k := ⟨(j - F.zeroExp - 1).toNat, by unfold posOrd; omega⟩
  unfold posOrd at h1 h2
  rw [hk k (by omega) (by omega)]
  simp only [posOrd, intVal]
  push_cast
  ring

/-- **A range inside one binade** has skewness `0`: its floats are evenly spaced. -/
theorem skewness_binade (e : ℕ) {k₀ k₁ : ℕ} (h0 : F.radix * (e + 1) ≤ k₀) (h01 : k₀ ≤ k₁)
    (h1 : k₁ < F.radix * (e + 2)) :
    skewness F.ordVal (uniformFloatInclusiveRange (F.posOrd k₀) (F.posOrd k₁)) = 0 :=
  skewness_of_affine F (by unfold posOrd; omega) (affine_of_posOrd F
    (A := -(F.unit * 2 ^ e * (F.radix * e))) (B := F.unit * 2 ^ e) fun k hk0 hk1 => by
      rw [F.ordVal_posOrd_binade e (h0.trans hk0) (lt_of_le_of_lt hk1 h1)]; ring)

/-- **A range inside one binade** has the excess kurtosis of the uniform distribution on `n`
integers. -/
theorem excessKurtosis_binade (e : ℕ) {k₀ k₁ : ℕ} (h0 : F.radix * (e + 1) ≤ k₀) (h01 : k₀ < k₁)
    (h1 : k₁ < F.radix * (e + 2)) :
    excessKurtosis F.ordVal (uniformFloatInclusiveRange (F.posOrd k₀) (F.posOrd k₁))
      = -6 * ((count (F.posOrd k₀) (F.posOrd k₁) : ℝ) ^ 2 + 1)
        / (5 * ((count (F.posOrd k₀) (F.posOrd k₁) : ℝ) ^ 2 - 1)) :=
  excessKurtosis_of_affine F (by unfold posOrd; omega)
    (mul_ne_zero F.unit_pos.ne' (pow_ne_zero _ two_ne_zero)) (affine_of_posOrd F
    (A := -(F.unit * 2 ^ e * (F.radix * e))) (B := F.unit * 2 ^ e) fun k hk0 hk1 => by
      rw [F.ordVal_posOrd_binade e (h0.trans hk0) (lt_of_le_of_lt hk1 h1)]; ring)

/-- **A range of non-negative floats below the second binade** (the subnormals and the first
binade) has skewness `0`. -/
theorem skewness_low {k₀ k₁ : ℕ} (h01 : k₀ ≤ k₁) (h1 : k₁ < 2 * F.radix) :
    skewness F.ordVal (uniformFloatInclusiveRange (F.posOrd k₀) (F.posOrd k₁)) = 0 :=
  skewness_of_affine F (by unfold posOrd; omega) (affine_of_posOrd F (A := 0) (B := F.unit)
    fun k _ hk1 => by rw [F.ordVal_posOrd_low (by omega)]; ring)

/-- The same range has the excess kurtosis of the uniform distribution on `n` integers. -/
theorem excessKurtosis_low {k₀ k₁ : ℕ} (h01 : k₀ < k₁) (h1 : k₁ < 2 * F.radix) :
    excessKurtosis F.ordVal (uniformFloatInclusiveRange (F.posOrd k₀) (F.posOrd k₁))
      = -6 * ((count (F.posOrd k₀) (F.posOrd k₁) : ℝ) ^ 2 + 1)
        / (5 * ((count (F.posOrd k₀) (F.posOrd k₁) : ℝ) ^ 2 - 1)) :=
  excessKurtosis_of_affine F (by unfold posOrd; omega) F.unit_pos.ne' (affine_of_posOrd F
    (A := 0) (B := F.unit) fun k _ hk1 => by rw [F.ordVal_posOrd_low (by omega)]; ring)

/-- **Infinite ends**: conditioned on a finite value, the distribution is uniform on the range
without its infinite ends. -/
theorem cond_finite (h : max α 1 ≤ min β (F.largestOrd - 1)) :
    (uniformFloatInclusiveRange α β)[|{n | 1 ≤ n ∧ n ≤ (F.largestOrd : ℤ) - 1}]
      = uniformFloatInclusiveRange (max α 1) (min β (F.largestOrd - 1)) := by
  unfold uniformFloatInclusiveRange
  refine cond_eq (le_max_left _ _) h (min_le_left _ _) fun k h1 h2 => ?_
  simp only [Set.mem_ofPred_eq, max_le_iff, le_min_iff]
  omega

end UniformFloat

end Azurite.Probability
