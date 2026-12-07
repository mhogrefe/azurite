/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Geometric
public import Azurite.Probability.UniformInt
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-!
# The symmetric (double) geometric distribution

`geometricSymm u` is the distribution on `ℤ` with `P(n) = ρ^|n|/(1 + 2u)`, `ρ = u/(1 + u)`, for a
parameter `u ≥ 0`: the limit, as the width of the type grows, of the distribution of Malachite's
`geometric_random_signeds` with unadjusted mean `m_u = u`. Its generator repeats rounds of: a fair
sign; a magnitude `k` with probability `ρ^k s`, `s = 1/(1 + u)` (the number of `false`s before
the first `true` of a coin with `P(true) = s`); and, when `k = 0`, a restart with probability
`1/2`. Conditioning on not restarting gives `P` (`symmProb_eq_round`).

With `X` the identity (as a real):

* `P(n) = ρ^|n|/(1 + 2u)` (`measure_singleton`), symmetric about `0`;
* the only mode and the only median are `0` (`isMode_iff`, `isMedian_iff`);
* `P(X ≥ 1) = P(X ≤ −1) = u/(1 + 2u)` (`measureReal_ge_one`, `measureReal_le_neg_one`);
* the mean is `0` (`mean_eq`) and the variance `2u(1 + u)` (`variance_eq`);
* the third central moment and the skewness are `0` (`skewness_eq`);
* the fourth central moment is `2u(1 + u)(1 + 14u + 36u² + 24u³)/(1 + 2u)`
  (`centralMoment_four_eq`), and the excess kurtosis is
  `(1 + 8u + 18u² + 12u³)/(2u(1 + u)(1 + 2u))` for `u > 0` (`excessKurtosis_eq`), tending to `3`
  (the value for the Laplace distribution);
* conditioned on `X ≥ 0` the distribution is `geometricZero u`, the geometric distribution on
  `0, 1, 2, …` with mean `u` (`cond_nonneg_eq`); so `u` is the mean of the distribution restricted
  to `X ≥ 0` (`condMean_nonneg_eq`), but **not** the mean of `|X|`, which is `2u(1 + u)/(1 + 2u)`
  (`mean_abs_eq`): the restart halves the mass at `0`, so `|X|` is not geometric.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- The point probabilities `ρ^|n|/(1 + 2u)` of the symmetric geometric distribution. -/
noncomputable def symmProb (u : ℝ≥0) (n : ℤ) : ℝ := ratio u ^ n.natAbs / (1 + 2 * u)

/-- The symmetric geometric distribution on `ℤ` with parameter `u` (Malachite's unadjusted mean). -/
noncomputable def geometricSymm (u : ℝ≥0) : Measure ℤ :=
  Measure.sum fun n => ENNReal.ofReal (symmProb u n) • Measure.dirac n

namespace GeometricSymm

variable {u : ℝ≥0}

theorem one_add_two_pos (u : ℝ≥0) : (0 : ℝ) < 1 + 2 * u := by
  have := NNReal.coe_nonneg u; linarith

theorem symmProb_nonneg (n : ℤ) : 0 ≤ symmProb u n :=
  div_nonneg (pow_nonneg (ratio_nonneg u) _) (one_add_two_pos u).le

/-- **The generator's round**: a round returns `0` with probability `s/2`, each `±k` (`k ≥ 1`)
with probability `ρ^k s/2`, and restarts with probability `s/2`, where `s = 1/(1 + u)`;
conditioning on not restarting gives `symmProb`. -/
theorem symmProb_eq_round (n : ℤ) :
    symmProb u n
      = (if n = 0 then (1 + (u : ℝ))⁻¹ / 2 else ratio u ^ n.natAbs * (1 + (u : ℝ))⁻¹ / 2)
        / (1 - (1 + (u : ℝ))⁻¹ / 2) := by
  have h1 := one_add_pos u
  have h2 := one_add_two_pos u
  have key : 1 - (1 + (u : ℝ))⁻¹ / 2 = (1 + 2 * u) / (2 * (1 + u)) := by field_simp; ring
  unfold symmProb
  rw [key]
  split_ifs with h
  · subst h; simp only [Int.natAbs_zero, pow_zero]; field_simp
  · field_simp

/-- The sums `∑ k^j ρ^k = (1 + u) E₀[X^j]` over `ℕ`, with `E₀` the geometric distribution on
`0, 1, …` with mean `u`. -/
theorem hasSum_nat (j : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ j * ratio u ^ k) ((1 + u) * moment u j) := by
  have h := one_add_pos u
  exact ((summable_pow u j).hasSum.mul_left (1 + (u : ℝ))).congr_fun fun k => by field_simp

theorem hasSum_nat_succ (j : ℕ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ j * ratio u ^ (k + 1))
      ((1 + u) * moment u j - 0 ^ j) := by
  have := (hasSum_nat_add_iff' 1).mpr (hasSum_nat (u := u) j)
  rw [sum_range_one] at this
  convert this using 2
  · push_cast; ring
  · simp

theorem natAbs_neg_succ (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega

/-- **The power sums** `∑ P(n) n^j = c(1 + u)E₀[X^j] + (−1)^j c((1 + u)E₀[X^j] − 0^j)`,
`c = 1/(1 + 2u)`. -/
theorem hasSum_pow (j : ℕ) :
    HasSum (fun n : ℤ => symmProb u n * (n : ℝ) ^ j)
      ((1 + u) * moment u j / (1 + 2 * u)
        + (-1) ^ j * (((1 + u) * moment u j - 0 ^ j) / (1 + 2 * u))) := by
  have h2 := one_add_two_pos u
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert (hasSum_nat (u := u) j).div_const (1 + 2 * (u : ℝ)) using 1
    funext k; simp only [symmProb, Int.natAbs_natCast, Int.cast_natCast]; ring
  · convert ((hasSum_nat_succ (u := u) j).div_const (1 + 2 * (u : ℝ))).mul_left ((-1) ^ j)
      using 1
    funext k
    simp only [symmProb, natAbs_neg_succ]
    rw [show ((-((k : ℤ) + 1) : ℤ) : ℝ) = (-1) * ((k : ℝ) + 1) by push_cast; ring, mul_pow]
    ring

theorem hasSum_one : HasSum (fun n : ℤ => symmProb u n) 1 := by
  have h2 := one_add_two_pos u
  have := hasSum_pow (u := u) 0
  simp only [pow_zero, mul_one, GeometricZero.moment_zero, one_mul] at this
  convert this using 1
  field_simp
  ring

instance : IsProbabilityMeasure (geometricSymm u) :=
  hasSum_one.isProbabilityMeasure_sum_dirac symmProb_nonneg

/-- Integrals are sums weighted by the point probabilities. -/
theorem integral_eq (f : ℤ → ℝ) :
    ∫ n, f n ∂(geometricSymm u) = ∑' n : ℤ, symmProb u n * f n := by
  rw [geometricSymm, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  congr 1; funext n
  rw [ENNReal.toReal_ofReal (symmProb_nonneg n), smul_eq_mul]

/-- **The point probabilities** `ρ^|n|/(1 + 2u)`. -/
theorem measure_singleton (n : ℤ) :
    geometricSymm u {n} = ENNReal.ofReal (ratio u ^ n.natAbs / (1 + 2 * u)) := by
  rw [geometricSymm, Measure.sum_smul_dirac_singleton]; rfl

/-- **The only mode** is `0`. -/
theorem isMode_iff (n : ℤ) : IsMode (geometricSymm u) n ↔ n = 0 := by
  have h0 := ratio_nonneg u
  have h1 := ratio_lt_one u
  have hp := one_add_two_pos u
  simp only [IsMode, measure_singleton]
  constructor
  · intro h
    by_contra hn
    have := h 0
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), Int.natAbs_zero, pow_zero,
      div_le_div_iff_of_pos_right hp] at this
    exact absurd (pow_lt_one₀ h0 h1 (Int.natAbs_ne_zero.mpr hn)) (not_lt.mpr this)
  · rintro rfl y
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), Int.natAbs_zero, pow_zero,
      div_le_div_iff_of_pos_right hp]
    exact pow_le_one₀ h0 h1.le

/-! ### Moments -/

theorem integral_pow (j : ℕ) :
    ∫ n, intVal n ^ j ∂(geometricSymm u)
      = (1 + u) * moment u j / (1 + 2 * u)
        + (-1) ^ j * (((1 + u) * moment u j - 0 ^ j) / (1 + 2 * u)) := by
  rw [integral_eq]; exact (hasSum_pow j).tsum_eq

/-- **The mean** is `0`. -/
theorem mean_eq : ∫ n, intVal n ∂(geometricSymm u) = 0 := by
  have := integral_pow (u := u) 1
  simp only [pow_one] at this
  rw [this]; ring

theorem centralMoment_eq (p : ℕ) :
    centralMoment intVal p (geometricSymm u) = ∫ n, intVal n ^ p ∂(geometricSymm u) := by
  unfold centralMoment
  congr 1; funext n; simp [mean_eq]

/-- **The variance** is `2u(1 + u)`. -/
theorem variance_eq : variance intVal (geometricSymm u) = 2 * u * (1 + u) := by
  have h2 := one_add_two_pos u
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable, centralMoment_eq,
    integral_pow, GeometricZero.moment_two]
  field_simp
  ring

/-- **The standard deviation** is `√(2u(1 + u))`. -/
theorem stdDev_eq : stdDev intVal (geometricSymm u) = Real.sqrt (2 * u * (1 + u)) := by
  rw [stdDev, variance_eq]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq : centralMoment intVal 3 (geometricSymm u) = 0 := by
  rw [centralMoment_eq, integral_pow]; ring

/-- **The skewness** is `0`. -/
theorem skewness_eq : skewness intVal (geometricSymm u) = 0 := by
  rw [skewness, centralMoment_three_eq, zero_div]

/-- The fourth central moment is `2u(1 + u)(1 + 14u + 36u² + 24u³)/(1 + 2u)`. -/
theorem centralMoment_four_eq :
    centralMoment intVal 4 (geometricSymm u)
      = 2 * u * (1 + u) * (1 + 14 * u + 36 * u ^ 2 + 24 * u ^ 3) / (1 + 2 * u) := by
  rw [centralMoment_eq, integral_pow, GeometricZero.moment_four]
  ring

/-- **The excess kurtosis** is `(1 + 8u + 18u² + 12u³)/(2u(1 + u)(1 + 2u))` for `u > 0`. -/
theorem excessKurtosis_eq (hu : 0 < u) :
    excessKurtosis intVal (geometricSymm u)
      = (1 + 8 * u + 18 * u ^ 2 + 12 * u ^ 3) / (2 * u * (1 + u) * (1 + 2 * u)) := by
  have hu' : (0 : ℝ) < u := hu
  have hv : (0 : ℝ) < 2 * u * (1 + u) := by positivity
  have hσ : Real.sqrt (2 * u * (1 + u)) ^ 4 = ((2 : ℝ) * u * (1 + u)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  rw [excessKurtosis, centralMoment_four_eq, stdDev_eq, hσ]
  field_simp
  ring

/-! ### Tails, medians and the meaning of the parameter -/

theorem hasSum_geom_succ :
    HasSum (fun k : ℕ => ratio u ^ (k + 1) / (1 + 2 * u)) (u / (1 + 2 * u)) := by
  have h1 := one_add_pos u
  have h2 := one_add_two_pos u
  convert ((hasSum_geometric_of_lt_one (ratio_nonneg u) (ratio_lt_one u)).mul_left
    (ratio u / (1 + 2 * u))) using 1
  · funext k; rw [pow_succ]; ring
  · simp only [ratio]; field_simp; ring

/-- `P(X ≥ 1) = u/(1 + 2u)`. -/
theorem measureReal_ge_one : (geometricSymm u).real {n | 1 ≤ n} = u / (1 + 2 * u) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n => symmProb u n * ({n | 1 ≤ n} : Set ℤ).indicator 1 n with hF
  have hpos : HasSum (fun n : ℕ => F n) (u / (1 + 2 * u)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h0 : F ((0 : ℕ) : ℤ) = 0 := by simp [hF]
    rw [sum_range_one, h0, sub_zero]
    refine hasSum_geom_succ.congr_fun fun k => ?_
    simp only [hF, symmProb, Int.natAbs_natCast]
    rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega)]
    simp
  have hneg : HasSum (fun n : ℕ => F (-(n + 1))) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [add_zero] at this

/-- `P(X ≤ −1) = u/(1 + 2u)`. -/
theorem measureReal_le_neg_one : (geometricSymm u).real {n | n ≤ -1} = u / (1 + 2 * u) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n => symmProb u n * ({n | n ≤ -1} : Set ℤ).indicator 1 n with hF
  have hpos : HasSum (fun n : ℕ => F n) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have hneg : HasSum (fun n : ℕ => F (-(n + 1))) (u / (1 + 2 * u)) :=
    hasSum_geom_succ.congr_fun fun k => by
      simp only [hF, symmProb, natAbs_neg_succ]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega)]
      simp
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [zero_add] at this

theorem two_inv_le_iff (s : Set ℤ) :
    (2⁻¹ : ℝ≥0∞) ≤ geometricSymm u s ↔ 1 / 2 ≤ (geometricSymm u).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

theorem tail_lt_half : u / (1 + 2 * (u : ℝ)) < 1 / 2 := by
  have := one_add_two_pos u
  rw [div_lt_div_iff₀ this (by norm_num)]; linarith

/-- **The only median** is `0`. -/
theorem isMedian_iff (m : ℝ) : IsMedian intVal (geometricSymm u) m ↔ m = 0 := by
  have h2 := one_add_two_pos u
  have hlt := tail_lt_half (u := u)
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  constructor
  · rintro ⟨h1, h3⟩
    by_contra hm
    rcases lt_or_gt_of_ne hm with hm | hm
    · have : (geometricSymm u).real {n | intVal n ≤ m} ≤ (geometricSymm u).real {n | n ≤ -1} :=
        measureReal_mono fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : (n : ℝ) < 0 := hn.trans_lt hm
          exact_mod_cast (show (n : ℝ) ≤ -1 by
            have : n < 0 := by exact_mod_cast this
            exact_mod_cast (show n ≤ -1 by omega))
      rw [measureReal_le_neg_one] at this; linarith
    · have : (geometricSymm u).real {n | m ≤ intVal n} ≤ (geometricSymm u).real {n | 1 ≤ n} :=
        measureReal_mono fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : (0 : ℝ) < n := hm.trans_le hn
          have : 0 < n := by exact_mod_cast this
          omega
      rw [measureReal_ge_one] at this; linarith
  · rintro rfl
    have e1 : {n | intVal n ≤ 0} = ({n | 1 ≤ n} : Set ℤ)ᶜ := by
      ext n; simp only [Set.mem_ofPred_eq, intVal, Set.mem_compl_iff, not_le]
      constructor
      · intro h; have : n ≤ 0 := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (show n ≤ 0 by omega)
    have e2 : {n | 0 ≤ intVal n} = ({n | n ≤ -1} : Set ℤ)ᶜ := by
      ext n; simp only [Set.mem_ofPred_eq, intVal, Set.mem_compl_iff, not_le]
      constructor
      · intro h; have : 0 ≤ n := by exact_mod_cast h
        omega
      · intro h; exact_mod_cast (show 0 ≤ n by omega)
    rw [e1, e2, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_one,
      measureReal_le_neg_one]
    constructor <;> linarith

/-- `E[X; X ≥ 0] = u(1 + u)/(1 + 2u)`. -/
theorem integral_nonneg_part :
    ∫ n, intVal n * ({n | 0 ≤ n} : Set ℤ).indicator 1 n ∂(geometricSymm u)
      = u * (1 + u) / (1 + 2 * u) := by
  rw [integral_eq]
  refine HasSum.tsum_eq ?_
  have h2 := one_add_two_pos u
  have := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => symmProb u n * (intVal n * ({n | 0 ≤ n} : Set ℤ).indicator 1 n))
    (((hasSum_nat (u := u) 1).div_const (1 + 2 * (u : ℝ))).congr_fun ?_)
    (hasSum_zero.congr_fun ?_)
  · convert this using 1; rw [GeometricZero.moment_one]; ring
  · intro k
    rw [Set.indicator_of_mem (by simp)]
    simp [symmProb, intVal]; ring
  · intro k
    rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero, mul_zero]

/-- `P(X ≥ 0) = (1 + u)/(1 + 2u)`. -/
theorem measureReal_ge_zero : (geometricSymm u).real {n | 0 ≤ n} = (1 + u) / (1 + 2 * u) := by
  have h2 := one_add_two_pos u
  rw [show ({n | 0 ≤ n} : Set ℤ) = ({n | n ≤ -1} : Set ℤ)ᶜ by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]; omega,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_le_neg_one]
  field_simp
  ring

/-- **The conditional law**: conditioned on `X ≥ 0`, the distribution is the geometric
distribution on `0, 1, 2, …` with mean `u`, the same law as Malachite's
`geometric_random_unsigneds` with the same parameter. -/
theorem cond_nonneg_eq :
    (ProbabilityTheory.cond (geometricSymm u) {k | 0 ≤ k}).map Int.toNat = geometricZero u := by
  have h1 := one_add_pos u
  have h2 := one_add_two_pos u
  refine Measure.ext_iff_singleton.mpr fun n => ?_
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  have hset : {k : ℤ | 0 ≤ k} ∩ Int.toNat ⁻¹' {n} = {(n : ℤ)} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]; omega
  rw [hset, measure_singleton, GeometricZero.measure_singleton,
    ← ofReal_measureReal (μ := geometricSymm u) (s := {k | 0 ≤ k}), measureReal_ge_zero,
    ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Int.natAbs_natCast]
  congr 1
  field_simp

/-- **The parameter is the conditional mean** `E[X | X ≥ 0] = u`. -/
theorem condMean_nonneg_eq :
    (∫ n, intVal n * ({n | 0 ≤ n} : Set ℤ).indicator 1 n ∂(geometricSymm u))
      / (geometricSymm u).real {n | 0 ≤ n} = u := by
  have h1 := one_add_pos u
  have h2 := one_add_two_pos u
  rw [integral_nonneg_part, measureReal_ge_zero]
  field_simp

/-- **The mean of `|X|`** is `2u(1 + u)/(1 + 2u)`, which exceeds `u` when `u > 0`. -/
theorem mean_abs_eq :
    ∫ n, |intVal n| ∂(geometricSymm u) = 2 * u * (1 + u) / (1 + 2 * u) := by
  rw [integral_eq]
  refine HasSum.tsum_eq ?_
  have h2 := one_add_two_pos u
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => symmProb u n * |intVal n|)
    (((hasSum_nat (u := u) 1).div_const (1 + 2 * (u : ℝ))).congr_fun ?_)
    (((hasSum_nat_succ (u := u) 1).div_const (1 + 2 * (u : ℝ))).congr_fun ?_)
  · convert this using 1; rw [GeometricZero.moment_one]; ring
  · intro k
    simp only [symmProb, intVal, Int.natAbs_natCast, Int.cast_natCast, abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) k)]
    ring
  · intro k
    simp only [symmProb, intVal, natAbs_neg_succ]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring

/-- The mean of `|X|` exceeds the parameter `u` when `u > 0`. -/
theorem lt_mean_abs (hu : 0 < u) : (u : ℝ) < ∫ n, |intVal n| ∂(geometricSymm u) := by
  have hu' : (0 : ℝ) < u := hu
  have h2 := one_add_two_pos u
  rw [mean_abs_eq, lt_div_iff₀ h2]
  nlinarith

end GeometricSymm

end Azurite.Probability
