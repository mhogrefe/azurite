/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedMoments
public import Azurite.Probability.UniformSigned

@[expose] public section

/-!
# The striped distribution on a signed type

Malachite's `striped_random_signeds` on a signed type of width `W ≥ 1`, with mean run length
`m > 1`, draws the `W − 1` low bits from the striped distribution and the sign bit from an
independent fair coin: the value is `U − S · 2^(W−1)` with `U ∼ stripedBits (W − 1) m` and `S`
uniform on `{0, 1}`. `stripedSignBits n m` is this distribution for `n` striped bits, and
`stripedSigneds W m = stripedSignBits (W − 1) m`. With `K = 2^n`, `β = stripedCorr m = 1 − 2/m`,
`M_p = stripedMoment β n p` and `X` the identity (as a real):

* `P(x) = P_U(x)/2` for `0 ≤ x < K` and `P_U(x + K)/2` for `−K ≤ x < 0`
  (`measureReal_singleton`; `measureReal_eq` for any set), and `P(−1 − x) = P(x)`
  (`measureReal_compl`): the distribution is symmetric about `−1/2`;
* `m = 2` gives the uniform distribution on the type (`eq_uniformSigned`), and so does every
  `m` for `n = 0` (`zero_eq_uniformSigned`);
* the modes are `0`, `K − 1`, `−K` and `−1` for `m > 2` (`isMode_iff_of_two_lt`: the four
  values whose striped bits are constant), and `⌊K/3⌋`, `⌊2K/3⌋`, `⌊K/3⌋ − K`, `⌊2K/3⌋ − K` for
  `m < 2` (`isMode_iff_of_lt_two`), for `n ≥ 1`;
* the medians are exactly the reals in `[−1, 0]` (`isMedian_iff`);
* the mean is `−1/2` (`mean_eq`), and the third central moment and the skewness are `0`
  (`centralMoment_three_eq`, `skewness_eq`);
* `X + 1/2 = (c + εK)/2` with `c` the centred striped value and `ε = ±1` the independent sign,
  so the variance is `(M_2 + 4^n)/4` (`variance_eq_moment`), that is
  `((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β)) + 4^n/4` (`variance_eq`: the variance of the striped
  bits plus `K²/4`), `(14 · 4^n − 6n − 5)/36` for `m = 4` (`variance_four`); the fourth central
  moment is `(M_4 + 6 · 4^n M_2 + 16^n)/16` (`centralMoment_four_eq_moment`) and the excess
  kurtosis `(M_4 + 6 · 4^n M_2 + 16^n)/(M_2 + 4^n)² − 3` (`excessKurtosis_eq_moment`).

`StripedSigneds` restates these in terms of the width `W`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- A fair sign bit above `n` striped bits: `U − S · 2^n` with `U ∼ stripedBits n m` and `S`
uniform on `{0, 1}`, independent. -/
noncomputable def stripedSignBits (n : ℕ) (m : ℝ) : Measure ℤ :=
  ∑ x ∈ range (2 ^ n), ENNReal.ofReal (stripedWeight m n x / 2)
    • (Measure.dirac (x : ℤ) + Measure.dirac ((x : ℤ) - 2 ^ n))

/-- Malachite's `striped_random_signeds` on a signed type of width `W`, with mean run length
`m`. -/
noncomputable def stripedSigneds (W : ℕ) (m : ℝ) : Measure ℤ := stripedSignBits (W - 1) m

namespace StripedBits

variable {m : ℝ} {n : ℕ}

theorem expect_add (f g : ℕ → ℝ) :
    expect m n (fun x => f x + g x) = expect m n f + expect m n g := by
  unfold expect; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

theorem expect_const_mul (a : ℝ) (f : ℕ → ℝ) :
    expect m n (fun x => a * f x) = a * expect m n f := by
  unfold expect; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

/-- `E[c] = 0`, for every `n`. -/
theorem expect_centered' : ∀ n : ℕ, expect m n (centered n) = 0
  | 0 => by rw [expect_zero]; simp [centered]
  | n + 1 => expect_centered n

/-- `E[c³] = 0`, for every `n`. -/
theorem expect_centered_cube' : ∀ n : ℕ, expect m n (fun x => centered n x ^ 3) = 0
  | 0 => by rw [expect_zero]; simp [centered]
  | n + 1 => expect_centered_cube n

end StripedBits

/-- Modes in terms of real point masses. -/
theorem isMode_iff_measureReal {μ : Measure ℤ} [IsFiniteMeasure μ] (x : ℤ) :
    IsMode μ x ↔ ∀ y, μ.real {y} ≤ μ.real {x} := by
  unfold IsMode
  refine forall_congr' fun y => ?_
  rw [← ofReal_measureReal (μ := μ) (s := {y}), ← ofReal_measureReal (μ := μ) (s := {x}),
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- If the integers below `a` have probability `1/2` and `a − 1`, `a` have positive
probability, the medians are exactly the reals in `[a − 1, a]`. -/
theorem isMedian_iff_of_half {μ : Measure ℤ} [IsProbabilityMeasure μ] {a : ℤ}
    (hlow : μ.real {y | y < a} = 1 / 2) (hp1 : 0 < μ.real {a - 1}) (hp2 : 0 < μ.real {a})
    (t : ℝ) : IsMedian intVal μ t ↔ (a : ℝ) - 1 ≤ t ∧ t ≤ a := by
  have hhigh : μ.real {y | a ≤ y} = 1 / 2 := by
    rw [show {y : ℤ | a ≤ y} = {y | y < a}ᶜ by ext y; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, hlow]
    norm_num
  have h2inv : ∀ s : Set ℤ, (2⁻¹ : ℝ≥0∞) ≤ μ s ↔ 1 / 2 ≤ μ.real s := by
    intro s
    rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
  rw [IsMedian, h2inv, h2inv]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases not_and_or.mp hx with hx | hx <;> push Not at hx
    · have hu := measureReal_union (μ := μ) (s₁ := {y | intVal y ≤ t}) (s₂ := {a - 1})
        (by
          rw [Set.disjoint_singleton_right]
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast; exact hx)
        (measurableSet_singleton _)
      have hmono := measureReal_mono (μ := μ)
        (s₁ := {y | intVal y ≤ t} ∪ {a - 1}) (s₂ := {y | y < a}) (by
          rintro y (hy | hy)
          · simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
            have : (y : ℝ) < (a : ℝ) - 1 := hy.trans_lt hx
            have : (y : ℝ) < ((a : ℤ) : ℝ) := by linarith
            exact_mod_cast this
          · simp only [Set.mem_singleton_iff] at hy; simp only [Set.mem_ofPred_eq]; omega)
      rw [hu, hlow] at hmono
      linarith
    · have hu := measureReal_union (μ := μ) (s₁ := {y | t ≤ intVal y}) (s₂ := {a})
        (by
          rw [Set.disjoint_singleton_right]
          simp only [Set.mem_ofPred_eq, intVal, not_le]; exact hx)
        (measurableSet_singleton _)
      have hmono := measureReal_mono (μ := μ)
        (s₁ := {y | t ≤ intVal y} ∪ {a}) (s₂ := {y | a ≤ y}) (by
          rintro y (hy | hy)
          · simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
            have : ((a : ℤ) : ℝ) < y := by linarith
            exact_mod_cast this.le
          · simp only [Set.mem_singleton_iff] at hy; simp only [Set.mem_ofPred_eq]; omega)
      rw [hu, hhigh] at hmono
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | y < a})
        (s₂ := {y | intVal y ≤ t}) (by
          intro y hy
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : y ≤ a - 1 := by omega
          have : (y : ℝ) ≤ ((a - 1 : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith)
      rw [hlow] at hmono; exact hmono
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | a ≤ y})
        (s₂ := {y | t ≤ intVal y}) (by
          intro y hy
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : ((a : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
          linarith)
      rw [hhigh] at hmono; exact hmono

namespace StripedSignBits

open StripedBits

variable {m : ℝ} {n : ℕ}

instance (x : ℝ) (y z : ℤ) :
    IsFiniteMeasure (ENNReal.ofReal x • (Measure.dirac y + Measure.dirac z)) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

instance : IsFiniteMeasure (stripedSignBits n m) := by
  unfold stripedSignBits; infer_instance

/-- Integrals are expectations against the striped weights, averaged over the sign. -/
theorem integral_eq (hm : 1 < m) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedSignBits n m)
      = StripedBits.expect m n fun x => (g x + g ((x : ℤ) - 2 ^ n)) / 2 := by
  unfold stripedSignBits StripedBits.expect
  have hint : ∀ y z : ℤ, Integrable g (Measure.dirac y + Measure.dirac z) := fun y z =>
    (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  rw [integral_finsetSum_measure (fun x _ => (hint _ _).smul_measure ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (weight_nonneg hm n x) (by norm_num)), smul_eq_mul]
  ring

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedSignBits n m) := by
  constructor
  rw [← ofReal_measureReal, ← integral_indicator_one MeasurableSet.univ, integral_eq hm]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, expect_const, ENNReal.ofReal_one]

/-- **The probability of a set**: the average of the striped probabilities of the set and of its
shift by `2^n`. -/
theorem measureReal_eq (hm : 1 < m) (s : Set ℤ) :
    (stripedSignBits n m).real s
      = ((stripedBits n m).real {y | (y : ℤ) ∈ s}
          + (stripedBits n m).real {y | (y : ℤ) - 2 ^ n ∈ s}) / 2 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one (μ := stripedBits n m) (s := {y | (y : ℤ) ∈ s})
      MeasurableSet.of_discrete,
    ← integral_indicator_one (μ := stripedBits n m) (s := {y | (y : ℤ) - 2 ^ n ∈ s})
      MeasurableSet.of_discrete,
    integral_eq hm, StripedBits.integral_eq hm, StripedBits.integral_eq hm, ← expect_add]
  unfold StripedBits.expect
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ({y : ℕ | (y : ℤ) ∈ s} : Set ℕ).indicator (1 : ℕ → ℝ) x
      = s.indicator 1 (x : ℤ) := by
    simp [Set.indicator]
  have h2 : ({y : ℕ | (y : ℤ) - 2 ^ n ∈ s} : Set ℕ).indicator (1 : ℕ → ℝ) x
      = s.indicator 1 ((x : ℤ) - 2 ^ n) := by
    simp [Set.indicator]
  beta_reduce
  rw [h1, h2]; ring

/-- **The point probabilities**: half the striped weight of the low bits. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedSignBits n m).real {x}
      = if 0 ≤ x then stripedWeight m n x.toNat / 2
        else if -2 ^ n ≤ x then stripedWeight m n (x + 2 ^ n).toNat / 2 else 0 := by
  have hpow : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  rw [measureReal_eq hm]
  by_cases h0 : 0 ≤ x
  · rw [show {y : ℕ | (y : ℤ) ∈ ({x} : Set ℤ)} = {x.toNat} by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      show {y : ℕ | (y : ℤ) - 2 ^ n ∈ ({x} : Set ℤ)} = {(x + 2 ^ n).toNat} by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      StripedBits.measureReal_singleton hm, StripedBits.measureReal_singleton hm,
      ite_eq_left h0, weight_eq_zero n (x + 2 ^ n).toNat (by omega), add_zero]
  · rw [show {y : ℕ | (y : ℤ) ∈ ({x} : Set ℤ)} = ∅ by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        omega,
      measureReal_empty, ite_eq_right h0]
    by_cases h1 : -2 ^ n ≤ x
    · rw [show {y : ℕ | (y : ℤ) - 2 ^ n ∈ ({x} : Set ℤ)} = {(x + 2 ^ n).toNat} by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
        StripedBits.measureReal_singleton hm, ite_eq_left h1, zero_add]
    · rw [show {y : ℕ | (y : ℤ) - 2 ^ n ∈ ({x} : Set ℤ)} = ∅ by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          omega,
        measureReal_empty, ite_eq_right h1]; norm_num

/-- **Symmetry** about `−1/2`: `P(−1 − x) = P(x)`. -/
theorem measureReal_compl (hm : 1 < m) (x : ℤ) :
    (stripedSignBits n m).real {-1 - x} = (stripedSignBits n m).real {x} := by
  have hpow : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  rw [measureReal_singleton hm, measureReal_singleton hm]
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_right (by omega), ite_eq_left h0]
    by_cases hlt : x < 2 ^ n
    · rw [ite_eq_left (by omega), ← weight_compl n x.toNat (by omega)]
      congr 2; omega
    · rw [ite_eq_right (by omega), weight_eq_zero n x.toNat (by omega), zero_div]
  · rw [ite_eq_left (by omega), ite_eq_right h0]
    by_cases h1 : -2 ^ n ≤ x
    · rw [ite_eq_left h1, ← weight_compl n (x + 2 ^ n).toNat (by omega)]
      congr 2; omega
    · rw [ite_eq_right h1, weight_eq_zero n (-1 - x).toNat (by omega), zero_div]

/-- For `n = 0` the distribution does not depend on `m`. -/
theorem zero_eq (m m' : ℝ) : stripedSignBits 0 m = stripedSignBits 0 m' := by
  unfold stripedSignBits
  simp only [weight_zero]

/-- **`m = 2` is the uniform distribution** on the `(n + 1)`-bit signed integers. -/
theorem eq_uniformSigned (n : ℕ) : stripedSignBits n 2 = uniformSigned (n + 1) := by
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  have hpow : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hval : ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 2) = ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
    rw [show (1 / 2 : ℝ) ^ n / 2 = (2 ^ (n + 1))⁻¹ by
        rw [pow_succ, one_div, inv_pow, mul_inv]; ring,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [UniformSigned.measure_singleton (by omega), ← ofReal_measureReal,
    measureReal_singleton (by norm_num), Nat.add_sub_cancel]
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0, weight_two]
    by_cases h2 : x < 2 ^ n
    · rw [ite_eq_left (show -2 ^ n ≤ x ∧ x < 2 ^ n from ⟨by omega, h2⟩),
        ite_eq_left (show x.toNat < 2 ^ n by omega), hval]
    · rw [ite_eq_right (show ¬(-2 ^ n ≤ x ∧ x < 2 ^ n) by tauto),
        ite_eq_right (show ¬x.toNat < 2 ^ n by omega), zero_div, ENNReal.ofReal_zero]
  · rw [ite_eq_right h0]
    by_cases h1 : -2 ^ n ≤ x
    · rw [ite_eq_left h1, weight_two,
        ite_eq_left (show -2 ^ n ≤ x ∧ x < 2 ^ n from ⟨h1, by omega⟩),
        ite_eq_left (show (x + 2 ^ n).toNat < 2 ^ n by omega), hval]
    · rw [ite_eq_right h1, ite_eq_right (show ¬(-2 ^ n ≤ x ∧ x < 2 ^ n) by tauto),
        ENNReal.ofReal_zero]

/-- For `n = 0` (a sign bit alone) the distribution is uniform on `{−1, 0}`, for every `m`. -/
theorem zero_eq_uniformSigned (m : ℝ) : stripedSignBits 0 m = uniformSigned 1 := by
  rw [zero_eq m 2, eq_uniformSigned]

/-! ### Modes -/

/-- If `V` is the largest striped weight, the modes are the points whose low bits have weight
`V`. -/
theorem isMode_iff_weight (hm : 1 < m) {V : ℝ} (hV : 0 < V)
    (hle : ∀ k, stripedWeight m n k ≤ V) {k₀ : ℕ} (hk₀ : stripedWeight m n k₀ = V) (x : ℤ) :
    IsMode (stripedSignBits n m) x ↔ (0 ≤ x ∧ stripedWeight m n x.toNat = V) ∨
      (x < 0 ∧ -2 ^ n ≤ x ∧ stripedWeight m n (x + 2 ^ n).toNat = V) := by
  rw [isMode_iff_measureReal]
  constructor
  · intro h
    have h0 := h (k₀ : ℤ)
    rw [measureReal_singleton hm, measureReal_singleton hm,
      ite_eq_left (Int.natCast_nonneg k₀), Int.toNat_natCast, hk₀] at h0
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx] at h0
      exact Or.inl ⟨hx, le_antisymm (hle _) (by linarith)⟩
    · rw [ite_eq_right hx] at h0
      by_cases h1 : -2 ^ n ≤ x
      · rw [ite_eq_left h1] at h0
        exact Or.inr ⟨by omega, h1, le_antisymm (hle _) (by linarith)⟩
      · rw [ite_eq_right h1] at h0; linarith
  · intro h y
    have hx : (stripedSignBits n m).real {x} = V / 2 := by
      rw [measureReal_singleton hm]
      rcases h with ⟨h0, hv⟩ | ⟨h0, h1, hv⟩
      · rw [ite_eq_left h0, hv]
      · rw [ite_eq_right (by omega), ite_eq_left h1, hv]
    rw [hx, measureReal_singleton hm]
    split_ifs
    · linarith [hle y.toNat]
    · linarith [hle (y + 2 ^ n).toNat]
    · linarith

/-- **The modes for `m > 2`** are `0`, `2^n − 1`, `−2^n` and `−1`: constant striped bits. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hn : 1 ≤ n) (x : ℤ) :
    IsMode (stripedSignBits n m) x ↔ x = 0 ∨ x = 2 ^ n - 1 ∨ x = -2 ^ n ∨ x = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 < m := by linarith
  have hF : 0 < 1 - 1 / m := by have := one_div_lt_one hm1; linarith
  rw [isMode_iff_weight hm1 (by positivity : (0 : ℝ) < 1 / 2 * (1 - 1 / m) ^ k)
    (fun j => (weight_max_long hm k j).1) ((weight_max_long hm k 0).2.mpr (Or.inl rfl)),
    (weight_max_long hm k _).2, (weight_max_long hm k _).2]
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) := by push_cast; rfl
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  omega

/-- **The modes for `1 < m < 2`** are the values with alternating striped bits: `⌊2^n/3⌋`,
`⌊2^(n+1)/3⌋`, and these minus `2^n`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hn : 1 ≤ n) (x : ℤ) :
    IsMode (stripedSignBits n m) x ↔ x = 2 ^ n / 3 ∨ x = 2 ^ (n + 1) / 3 ∨
      x = 2 ^ n / 3 - 2 ^ n ∨ x = 2 ^ (n + 1) / 3 - 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := one_div_pos' hm1
  rw [isMode_iff_weight hm1 (by positivity : (0 : ℝ) < 1 / 2 * (1 / m) ^ k)
    (fun j => (weight_max_short hm1 hm2 k j).1)
    ((weight_max_short hm1 hm2 k _).2.mpr (Or.inl rfl)), (weight_max_short hm1 hm2 k _).2,
    (weight_max_short hm1 hm2 k _).2]
  have e0 : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have e : ((2 ^ (k + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) := by push_cast; rfl
  have e' : ((2 ^ (k + 2) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1 + 1) := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ k := by positivity
  have hs : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  have hs' : (2 : ℤ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (n : ℕ) (x : ℤ) :
    IsMode (stripedSignBits n 2) x ↔ -2 ^ n ≤ x ∧ x < 2 ^ n := by
  rw [eq_uniformSigned, UniformSigned.isMode_iff, Nat.add_sub_cancel]

/-- Every function is integrable: the distribution has finitely many values. -/
theorem integrable (g : ℤ → ℝ) : Integrable g (stripedSignBits n m) := by
  unfold stripedSignBits
  refine integrable_finsetSum_measure.mpr fun x _ => ?_
  exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
    ENNReal.ofReal_ne_top

/-! ### Medians -/

/-- The negative values have probability `1/2`: the sign bit is fair. -/
theorem measureReal_neg (hm : 1 < m) : (stripedSignBits n m).real {y | y < 0} = 1 / 2 := by
  have hpow : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hlow : (stripedSignBits n m).real {y | y < 0} = 1 / 2 := by
    rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq hm]
    have hterm : ∀ x ∈ range (2 ^ n), stripedWeight m n x
          * ((({y : ℤ | y < 0} : Set ℤ).indicator (1 : ℤ → ℝ) (x : ℤ)
            + ({y : ℤ | y < 0} : Set ℤ).indicator (1 : ℤ → ℝ) ((x : ℤ) - 2 ^ n)) / 2)
        = stripedWeight m n x * (1 / 2) := by
      intro x hx
      have := mem_range.mp hx
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega),
        Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, zero_add]
    unfold StripedBits.expect
    rw [sum_congr rfl hterm]
    exact expect_const (m := m) (1 / 2) n
  exact hlow

/-- **The medians** are exactly the reals in `[−1, 0]`. -/
theorem isMedian_iff (hm : 1 < m) (t : ℝ) :
    IsMedian intVal (stripedSignBits n m) t ↔ -1 ≤ t ∧ t ≤ 0 := by
  have := isProbabilityMeasure (n := n) hm
  have hpow : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hlow := measureReal_neg (n := n) hm
  have hp1 : 0 < (stripedSignBits n m).real {(0 : ℤ) - 1} := by
    rw [measureReal_singleton hm, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact div_pos (weight_pos hm _ _ (by omega)) (by norm_num)
  have hp2 : 0 < (stripedSignBits n m).real {(0 : ℤ)} := by
    rw [measureReal_singleton hm, ite_eq_left le_rfl]
    exact div_pos (weight_pos hm _ _ (by simp)) (by norm_num)
  have h := isMedian_iff_of_half hlow hp1 hp2 t
  simpa using h

/-! ### Mean and central moments -/

/-- **The mean** is `−1/2`. -/
theorem mean_eq (hm : 1 < m) : ∫ x, intVal x ∂(stripedSignBits n m) = -1 / 2 := by
  rw [integral_eq hm, show (fun x : ℕ => (intVal (x : ℤ) + intVal ((x : ℤ) - 2 ^ n)) / 2)
      = fun x => 1 / 2 * centered n x + -1 / 2 * 1 by
    funext x; simp only [intVal, centered]; push_cast; ring,
    expect_add, expect_const_mul, expect_centered', expect_const_mul, expect_const]
  ring

/-- The central moments are those of `(c + εK)/2`, with `c` the centred striped value and
`ε = ±1` the independent sign. -/
theorem centralMoment_eq (hm : 1 < m) (p : ℕ) :
    centralMoment intVal p (stripedSignBits n m)
      = StripedBits.expect m n fun x =>
          (((centered n x + 2 ^ n) / 2) ^ p + ((centered n x - 2 ^ n) / 2) ^ p) / 2 := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm, integral_eq hm]
  unfold StripedBits.expect
  refine sum_congr rfl fun x _ => ?_
  have e1 : intVal (x : ℤ) - -1 / 2 = (centered n x + 2 ^ n) / 2 := by
    simp only [intVal, centered]; push_cast; ring
  have e2 : intVal ((x : ℤ) - 2 ^ n) - -1 / 2 = (centered n x - 2 ^ n) / 2 := by
    simp only [intVal, centered]; push_cast; ring
  beta_reduce
  rw [e1, e2]

theorem two_pow_sq (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem two_pow_four (n : ℕ) : ((2 : ℝ) ^ n) ^ 4 = 16 ^ n := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- **The variance** is `(M_2(n) + 4^n)/4`: that of the striped bits plus `(2^n)²/4`. -/
theorem variance_eq_moment (hm : 1 < m) :
    variance intVal (stripedSignBits n m) = (stripedMoment (stripedCorr m) n 2 + 4 ^ n) / 4 := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm, show (fun x : ℕ => (((centered n x + 2 ^ n) / 2) ^ 2
        + ((centered n x - 2 ^ n) / 2) ^ 2) / 2)
      = fun x => 1 / 4 * folded n x ^ 2 + 4 ^ n / 4 * 1 by
    funext x; rw [← centered_sq, ← two_pow_sq]; ring,
    expect_add, expect_const_mul, expect_const_mul, expect_const, expect_folded_pow]
  ring

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hm : 1 < m) :
    centralMoment intVal 3 (stripedSignBits n m) = 0 := by
  rw [centralMoment_eq hm, show (fun x : ℕ => (((centered n x + 2 ^ n) / 2) ^ 3
        + ((centered n x - 2 ^ n) / 2) ^ 3) / 2)
      = fun x => 1 / 8 * centered n x ^ 3 + 3 * (2 ^ n) ^ 2 / 8 * centered n x by
    funext x; ring,
    expect_add, expect_const_mul, expect_const_mul, expect_centered_cube', expect_centered']
  ring

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) : skewness intVal (stripedSignBits n m) = 0 := by
  rw [skewness, centralMoment_three_eq hm, zero_div]

/-- The fourth central moment is `(M_4(n) + 6 · 4^n M_2(n) + 16^n)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) :
    centralMoment intVal 4 (stripedSignBits n m)
      = (stripedMoment (stripedCorr m) n 4 + 6 * 4 ^ n * stripedMoment (stripedCorr m) n 2
          + 16 ^ n) / 16 := by
  rw [centralMoment_eq hm, show (fun x : ℕ => (((centered n x + 2 ^ n) / 2) ^ 4
        + ((centered n x - 2 ^ n) / 2) ^ 4) / 2)
      = fun x => 1 / 16 * folded n x ^ 4 + (6 * 4 ^ n / 16 * folded n x ^ 2 + 16 ^ n / 16 * 1) by
    funext x; rw [← centered_sq, ← centered_pow_four, ← two_pow_sq, ← two_pow_four]; ring,
    expect_add, expect_add, expect_const_mul, expect_const_mul, expect_const_mul, expect_const,
    expect_folded_pow, expect_folded_pow]
  ring

/-- **The excess kurtosis** is `(M_4 + 6 · 4^n M_2 + 16^n)/(M_2 + 4^n)² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) :
    excessKurtosis intVal (stripedSignBits n m)
      = (stripedMoment (stripedCorr m) n 4 + 6 * 4 ^ n * stripedMoment (stripedCorr m) n 2
          + 16 ^ n) / (stripedMoment (stripedCorr m) n 2 + 4 ^ n) ^ 2 - 3 := by
  have hσ : stdDev intVal (stripedSignBits n m) ^ 4
      = variance intVal (stripedSignBits n m) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
  rw [excessKurtosis, hσ, centralMoment_four_eq_moment hm, variance_eq_moment hm, div_pow,
    div_div_div_comm]
  norm_num

/-- **The variance** in closed form:
`((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β)) + 4^n/4`, `β = 1 − 2/m`. -/
theorem variance_eq (hm : 1 < m) :
    variance intVal (stripedSignBits n m)
      = ((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n) / (12 * (2 - stripedCorr m))
        + 4 ^ n / 4 := by
  have h1 := corr_lt_one hm
  have h2 : 2 - stripedCorr m ≠ 0 := by linarith
  rw [variance_eq_moment hm, moment_two (by linarith), geomSum_four]
  field_simp
  ring

/-- **The variance for `m = 4`** is `(14 · 4^n − 6n − 5)/36`. -/
theorem variance_four : variance intVal (stripedSignBits n 4) = (14 * 4 ^ n - 6 * n - 5) / 36 := by
  rw [variance_eq_moment (by norm_num), corr_four, moment_two_half]
  ring

/-- **The standard deviation**. -/
theorem stdDev_eq (hm : 1 < m) :
    stdDev intVal (stripedSignBits n m)
      = Real.sqrt ((stripedMoment (stripedCorr m) n 2 + 4 ^ n) / 4) := by
  rw [stdDev, variance_eq_moment hm]

end StripedSignBits

namespace StripedSigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedSigneds W m) :=
  StripedSignBits.isProbabilityMeasure hm

/-- **The point probabilities**: half the striped weight of the `W − 1` low bits. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedSigneds W m).real {x}
      = if 0 ≤ x then stripedWeight m (W - 1) x.toNat / 2
        else if -2 ^ (W - 1) ≤ x then stripedWeight m (W - 1) (x + 2 ^ (W - 1)).toNat / 2
        else 0 :=
  StripedSignBits.measureReal_singleton hm x

/-- **Symmetry** about `−1/2`: `x` and its bitwise complement `−1 − x` have the same
probability. -/
theorem measureReal_compl (hm : 1 < m) (x : ℤ) :
    (stripedSigneds W m).real {-1 - x} = (stripedSigneds W m).real {x} :=
  StripedSignBits.measureReal_compl hm x

/-- **`m = 2` is the uniform distribution** on the type (`random_signeds`). -/
theorem eq_uniformSigned (hW : 1 ≤ W) : stripedSigneds W 2 = uniformSigned W := by
  rw [stripedSigneds, StripedSignBits.eq_uniformSigned, Nat.sub_add_cancel hW]

/-- **The modes for `m > 2`** (`W ≥ 2`) are `0`, the maximum `2^(W−1) − 1`, the minimum
`−2^(W−1)` and `−1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedSigneds W m) x
      ↔ x = 0 ∨ x = 2 ^ (W - 1) - 1 ∨ x = -2 ^ (W - 1) ∨ x = -1 :=
  StripedSignBits.isMode_iff_of_two_lt hm (by omega) x

/-- **The modes for `1 < m < 2`** (`W ≥ 2`) are the values whose low `W − 1` bits alternate. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedSigneds W m) x ↔ x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 ∨
      x = 2 ^ (W - 1) / 3 - 2 ^ (W - 1) ∨ x = 2 ^ (W - 1 + 1) / 3 - 2 ^ (W - 1) :=
  StripedSignBits.isMode_iff_of_lt_two hm1 hm2 (by omega) x

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedSigneds W 2) x ↔ -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1) :=
  StripedSignBits.isMode_iff_of_eq_two (W - 1) x

/-- **The medians** are exactly the reals in `[−1, 0]`. -/
theorem isMedian_iff (hm : 1 < m) (t : ℝ) :
    IsMedian intVal (stripedSigneds W m) t ↔ -1 ≤ t ∧ t ≤ 0 :=
  StripedSignBits.isMedian_iff hm t

/-- **The mean** is `−1/2`. -/
theorem mean_eq (hm : 1 < m) : ∫ x, intVal x ∂(stripedSigneds W m) = -1 / 2 :=
  StripedSignBits.mean_eq hm

/-- **The variance**: `((2 + β)(4^(W−1) − 1) − 6β G_{2β})/(12(2 − β)) + 4^(W−1)/4`, with
`β = 1 − 2/m` and `G_r = 1 + r + ⋯ + r^(W−2)`. -/
theorem variance_eq (hm : 1 < m) :
    variance intVal (stripedSigneds W m)
      = ((2 + stripedCorr m) * (4 ^ (W - 1) - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) (W - 1))
          / (12 * (2 - stripedCorr m))
        + 4 ^ (W - 1) / 4 :=
  StripedSignBits.variance_eq hm

/-- **The variance for `m = 4`** is `(14 · 4^(W−1) − 6(W − 1) − 5)/36`. -/
theorem variance_four :
    variance intVal (stripedSigneds W 4) = (14 * 4 ^ (W - 1) - 6 * (W - 1 : ℕ) - 5) / 36 :=
  StripedSignBits.variance_four

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) : skewness intVal (stripedSigneds W m) = 0 :=
  StripedSignBits.skewness_eq hm

/-- The fourth central moment is `(M_4 + 6 · 4^(W−1) M_2 + 16^(W−1))/16`, with the moments
`M_p = stripedMoment β (W − 1) p` of the low bits. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) :
    centralMoment intVal 4 (stripedSigneds W m)
      = (stripedMoment (stripedCorr m) (W - 1) 4
          + 6 * 4 ^ (W - 1) * stripedMoment (stripedCorr m) (W - 1) 2 + 16 ^ (W - 1)) / 16 :=
  StripedSignBits.centralMoment_four_eq_moment hm

/-- **The excess kurtosis** is `(M_4 + 6 · 4^(W−1) M_2 + 16^(W−1))/(M_2 + 4^(W−1))² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) :
    excessKurtosis intVal (stripedSigneds W m)
      = (stripedMoment (stripedCorr m) (W - 1) 4
          + 6 * 4 ^ (W - 1) * stripedMoment (stripedCorr m) (W - 1) 2 + 16 ^ (W - 1))
          / (stripedMoment (stripedCorr m) (W - 1) 2 + 4 ^ (W - 1)) ^ 2 - 3 :=
  StripedSignBits.excessKurtosis_eq_moment hm

end StripedSigneds

end Azurite.Probability
