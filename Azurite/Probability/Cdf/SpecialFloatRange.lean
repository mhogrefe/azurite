/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.UniformFloat
public import Azurite.Probability.SpecialFloatRange

@[expose] public section

/-!
# CDFs of the special float ranges

The positive range `specialPositiveFloatRange F W mₑ mₚ kₐ k_b` lives on the bit patterns
`[kₐ, k_b]`, in which the values are increasing, so its value CDF is its CDF as a distribution
on `ℕ`.  It is a three-stage distribution whose exponent is monotone in the bit pattern, and for
such a distribution (`natCdf_threeStage`)

  `P(K ≤ k) = ∑_{s < e(k)} wₑ(s) + ∑_{φ ≤ k, e(φ) = e(k)} w(φ)`:

every item of a smaller exponent is below `k`, none of a larger one is.  For the float range the
first sum is the CDF of the sci-exponent law at `e(k) − 1` (`natCdf_specialPositiveFloatRange`), a
truncated two-sided geometric distribution with the closed forms of `Cdf/Geometric.lean`; the
second is a finite sum over the floats of the binade of `k` (the end binades depend on the bits
of `a` and `b`, see `SpecialFloatRange`).

The signed range (`intCdf_specialFiniteFloatRange`) is the positive range moved to the ordered
representations by `posOrd` (a shift), by `negOrd` (a reflection), or a fair mixture of both;
`special_random_primitive_float_inclusive_range` adds its special values (zeros, infinities),
uniformly or with probability `q` (`intCdf_specialFloatInclusiveRange`).  The CDF of the value is
then `F.floatCdf μ t = intCdf μ (F.floorOrd t)` (`FloatFormat.floatCdf_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

namespace Cdf

/-- **The CDF of a three-stage distribution on `ℕ` with a monotone exponent**: the exponent law
below the exponent of `k`, plus the items of that exponent up to `k`. -/
theorem natCdf_threeStage (I : Finset ℕ) (e : ℕ → ℤ) (p : ℕ → ℕ) (we : ℤ → ℝ)
    (π : ℕ → ℕ → ℝ) (hW : ∀ φ ∈ I, 0 ≤ stageWeight I e p we π φ)
    (hπ : ∀ L, 0 < L → ∑ i ∈ range L, π L i = 1)
    (hmono : ∀ φ ∈ I, ∀ ψ ∈ I, φ ≤ ψ → e φ ≤ e ψ) {k : ℕ} (hk : k ∈ I) :
    natCdf (threeStage I e p we π) k =
      ∑ s ∈ (I.image e).filter (· < e k), we s +
        ∑ φ ∈ I.filter (fun φ => e φ = e k ∧ φ ≤ k), stageWeight I e p we π φ := by
  classical
  rw [natCdf, ← integral_indicator_one measurableSet_Iic, ThreeStage.integral_eq I e p we π hW]
  have hsplit : ∀ φ ∈ I, stageWeight I e p we π φ * (Set.Iic k).indicator 1 φ =
      stageWeight I e p we π φ * (fun s => if s < e k then (1 : ℝ) else 0) (e φ) +
        if e φ = e k ∧ φ ≤ k then stageWeight I e p we π φ else 0 := by
    intro φ hφ
    beta_reduce
    by_cases h1 : e φ < e k
    · have : φ ≤ k := by
        by_contra h; exact absurd (hmono k hk φ hφ (by omega)) (by omega)
      rw [Set.indicator_of_mem (Set.mem_Iic.2 this), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      simp
    · by_cases h2 : e φ = e k ∧ φ ≤ k
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 h2.2), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2)]
        simp
      · have hφk : ¬φ ≤ k := by
          intro hle
          have := hmono φ hφ k hk hle
          exact h2 ⟨by omega, hle⟩
        rw [Set.indicator_of_notMem (by simpa using hφk),
          ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2)]
        simp
  rw [sum_congr rfl hsplit, sum_add_distrib,
    sum_stageWeight I e p we π hπ (fun s => if s < e k then (1 : ℝ) else 0), ← sum_filter]
  congr 1
  rw [sum_filter]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The values of the sci-exponent law lie in `[eₐ, e_b]`. -/
theorem specialRangeExpLaw_Iio (F : FloatFormat) (mₑ : ℝ≥0) {ka kb : ℕ} (hab : ka ≤ kb) :
    specialRangeExpLaw F mₑ ka kb (Set.Iio (F.patternSciExp ka)) = 0 := by
  have hlt : F.patternSciExp ka < F.patternSciExp kb + 1 := by
    have := F.patternSciExp_mono hab; omega
  have := GeometricSignedRange.isProbabilityMeasure_of_lt (m := mₑ) hlt
  have h := GeometricSignedRange.real_outside (m := mₑ) hlt
  rw [measureReal_eq_zero_iff] at h
  exact measure_mono_null (fun s hs => by
    simp only [Set.mem_Iio] at hs
    simp only [Set.mem_ofPred_eq, Finset.mem_Ico, not_and, not_lt]
    omega) h

/-- **The CDF of `specialPositiveFloatRange`** at a bit pattern `k ∈ [kₐ, k_b]` (`kₐ ≥ 1`): the CDF
of the sci-exponent law at `e(k) − 1`, plus the floats of the binade of `k` up to `k`. -/
theorem natCdf_specialPositiveFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {ka kb k : ℕ}
    (hka : 1 ≤ ka) (h1 : ka ≤ k) (h2 : k ≤ kb) :
    natCdf (specialPositiveFloatRange F W mₑ mₚ ka kb) k =
      intCdf (specialRangeExpLaw F mₑ ka kb) (F.patternSciExp k - 1) +
        ∑ φ ∈ (Finset.Icc ka kb).filter
            (fun φ => F.patternSciExp φ = F.patternSciExp k ∧ φ ≤ k),
          stageWeight (Finset.Icc ka kb) F.patternSciExp F.patternPrecision
            (fun s => (specialRangeExpLaw F mₑ ka kb).real {s}) (precIndexProb W mₚ) φ := by
  have hab : ka ≤ kb := h1.trans h2
  have hlt : F.patternSciExp ka < F.patternSciExp kb + 1 := by
    have := F.patternSciExp_mono hab; omega
  have : IsProbabilityMeasure (specialRangeExpLaw F mₑ ka kb) :=
    GeometricSignedRange.isProbabilityMeasure_of_lt hlt
  rw [specialPositiveFloatRange, natCdf_threeStage _ _ _ _ _
      (fun φ _ => SpecialPositiveFloatRange.weight_nonneg F W mₑ mₚ φ)
      (fun L hL => sum_precIndexProb W mₚ hL)
      (fun φ _ ψ _ h => F.patternSciExp_mono h) (Finset.mem_Icc.2 ⟨h1, h2⟩),
    F.image_patternSciExp hka hab,
    intCdf_eq_sum _ (specialRangeExpLaw_Iio F mₑ hab)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  have := F.patternSciExp_mono h2
  ext s
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- Below `kₐ` the CDF is `0`. -/
theorem natCdf_specialPositiveFloatRange_of_lt (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0)
    {ka kb k : ℕ} (hk : k < ka) : natCdf (specialPositiveFloatRange F W mₑ mₚ ka kb) k = 0 := by
  rw [natCdf, ← integral_indicator_one measurableSet_Iic, specialPositiveFloatRange,
    ThreeStage.integral_eq _ _ _ _ _
      (fun φ _ => SpecialPositiveFloatRange.weight_nonneg F W mₑ mₚ φ)]
  refine sum_eq_zero fun φ hφ => ?_
  rw [Set.indicator_of_notMem (by
    simp only [Set.mem_Iic, not_le]; have := (Finset.mem_Icc.1 hφ).1; omega), mul_zero]

/-- From `k_b` on the CDF is `1`. -/
theorem natCdf_specialPositiveFloatRange_of_ge (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0)
    {ka kb k : ℕ} (hka : 1 ≤ ka) (hab : ka ≤ kb) (hk : kb ≤ k) :
    natCdf (specialPositiveFloatRange F W mₑ mₚ ka kb) k = 1 := by
  have := SpecialPositiveFloatRange.isProbabilityMeasure F W mₑ mₚ hka hab
  have h1 := measureReal_Ioi_nat (μ := specialPositiveFloatRange F W mₑ mₚ ka kb) k
  rw [← integral_indicator_one measurableSet_Ioi, specialPositiveFloatRange,
    ThreeStage.integral_eq _ _ _ _ _
      (fun φ _ => SpecialPositiveFloatRange.weight_nonneg F W mₑ mₚ φ),
    sum_eq_zero fun φ hφ => by
      rw [Set.indicator_of_notMem (by
        simp only [Set.mem_Ioi, not_lt]; have := (Finset.mem_Icc.1 hφ).2; omega), mul_zero]] at h1
  rw [← specialPositiveFloatRange] at h1
  linarith

/-! ### Signed ranges and special values -/

/-- Moving a distribution on bit patterns to the positive ordered representations. -/
theorem intCdf_map_posOrd (F : FloatFormat) (μ : Measure ℕ) (n : ℤ) :
    intCdf (μ.map F.posOrd) n =
      if n < F.zeroExp + 1 then 0 else natCdf μ (n - F.zeroExp - 1).toNat := by
  have hc : μ.map F.posOrd = (μ.map (Nat.cast : ℕ → ℤ)).map (· + ((F.zeroExp : ℤ) + 1)) := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext k
    simp only [Function.comp, FloatFormat.posOrd]
    ring
  rw [hc, intCdf_map_add, intCdf_map_natCast]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- Moving a distribution on bit patterns to the negative ordered representations (a
reflection). -/
theorem intCdf_map_negOrd (F : FloatFormat) (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℤ) :
    intCdf (μ.map F.negOrd) n =
      if (F.zeroExp : ℤ) ≤ n then 1 else 1 - natCdf μ (F.zeroExp - n - 1).toNat := by
  have hc : μ.map F.negOrd = (μ.map fun k : ℕ => -(k : ℤ)).map (· + (F.zeroExp : ℤ)) := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext k
    simp only [Function.comp, FloatFormat.negOrd]
    ring
  rw [hc, intCdf_map_add, intCdf_map_neg_natCast]
  split_ifs <;> first | rfl | omega | (congr 3; omega)

/-- `2⁻¹ • μ` of a finite measure is finite. -/
theorem isFiniteMeasure_half {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩

/-- **`special_random_finite_float_inclusive_range`** on ordered representations `α ≤ β` of
nonzero finite floats (`α` and `β` not a zero), in terms of the positive range CDFs
`Fₖ = natCdf (specialPositiveFloatRange F W mₑ mₚ …)`: the positive range moved by `posOrd`, the
negated one moved by `negOrd`, or the fair mixture of both. -/
theorem intCdf_specialFiniteFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {α β : ℤ}
    (hab : α ≤ β) (hα0 : α ≠ F.zeroExp ∧ α ≠ (F.zeroExp : ℤ) + 1) (n : ℤ) :
    intCdf (specialFiniteFloatRange F W mₑ mₚ α β) n =
      if (F.zeroExp : ℤ) + 2 ≤ α then
        (if n < F.zeroExp + 1 then 0
          else natCdf (specialPositiveFloatRange F W mₑ mₚ (α - F.zeroExp - 1).toNat
            (β - F.zeroExp - 1).toNat) (n - F.zeroExp - 1).toNat)
      else if β ≤ (F.zeroExp : ℤ) - 1 then
        (if (F.zeroExp : ℤ) ≤ n then 1
          else 1 - natCdf (specialPositiveFloatRange F W mₑ mₚ (F.zeroExp - β).toNat
            (F.zeroExp - α).toNat) (F.zeroExp - n - 1).toNat)
      else ((if n < F.zeroExp + 1 then 0
          else natCdf (specialPositiveFloatRange F W mₑ mₚ 1 (β - F.zeroExp - 1).toNat)
            (n - F.zeroExp - 1).toNat) +
        (if (F.zeroExp : ℤ) ≤ n then 1
          else 1 - natCdf (specialPositiveFloatRange F W mₑ mₚ 1 (F.zeroExp - α).toNat)
            (F.zeroExp - n - 1).toNat)) / 2 := by
  unfold specialFiniteFloatRange
  by_cases h1 : (F.zeroExp : ℤ) + 2 ≤ α
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
      intCdf_map_posOrd]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : β ≤ (F.zeroExp : ℤ) - 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    have := SpecialPositiveFloatRange.isProbabilityMeasure F W mₑ mₚ
      (ka := (F.zeroExp - β).toNat) (kb := (F.zeroExp - α).toNat) (by omega) (by omega)
    exact intCdf_map_negOrd F _ n
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  have := SpecialPositiveFloatRange.isProbabilityMeasure F W mₑ mₚ
    (ka := 1) (kb := (F.zeroExp - α).toNat) le_rfl (by omega)
  have : IsFiniteMeasure (specialPositiveFloatRange F W mₑ mₚ 1 (β - F.zeroExp - 1).toNat) :=
    inferInstance
  have := isFiniteMeasure_half
    ((specialPositiveFloatRange F W mₑ mₚ 1 (β - F.zeroExp - 1).toNat).map F.posOrd)
  have := isFiniteMeasure_half
    ((specialPositiveFloatRange F W mₑ mₚ 1 (F.zeroExp - α).toNat).map F.negOrd)
  rw [intCdf_add, intCdf_smul, intCdf_smul, intCdf_map_posOrd, intCdf_map_negOrd,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- The CDF of the uniform distribution on a finite set of integers. -/
theorem intCdf_uniformOfFinset (T : Finset ℤ) (n : ℤ) :
    intCdf (Measure.uniformOfFinset T) n = (#(T.filter (· ≤ n)) : ℝ) / #T :=
  real_uniformOfFinset T _ _ fun x => by simp [Set.mem_Iic]

/-- **`special_random_primitive_float_inclusive_range`** on ordered representations
`α ≤ β ≤ 2Z + 1` (`q ∈ [0, 1]`), with `T` its special values and `G` the CDF of its nonzero
finite part (`intCdf_specialFiniteFloatRange`): the share `#{a ∈ T | a ≤ n}/#T` when the range has
no nonzero finite float, `G(n)` when it has no special value, and
`(1 − q) G(n) + q #{a ∈ T | a ≤ n}/#T` otherwise. -/
theorem intCdf_specialFloatInclusiveRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {q : ℝ}
    {α β : ℤ} (hZ : 2 ≤ F.zeroExp) (hab : α ≤ β) (hβ : β ≤ F.largestOrd)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℤ) :
    intCdf (specialFloatInclusiveRange F W mₑ mₚ q α β) n =
      if α = F.largestOrd ∨ β = 0 ∨ ((F.zeroExp : ℤ) ≤ α ∧ β ≤ (F.zeroExp : ℤ) + 1) then
        (#((specialRangeSpecials F α β).filter (· ≤ n)) : ℝ) / #(specialRangeSpecials F α β)
      else if specialRangeSpecials F α β = ∅ then
        intCdf (specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α) (specialRangeHi F β)) n
      else (1 - q) *
          intCdf (specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α) (specialRangeHi F β)) n +
        q / #(specialRangeSpecials F α β) *
          #((specialRangeSpecials F α β).filter (· ≤ n)) := by
  have hL : (F.largestOrd : ℤ) = 2 * F.zeroExp + 1 := by
    unfold FloatFormat.largestOrd; push_cast; ring
  unfold specialFloatInclusiveRange
  by_cases h1 : α = F.largestOrd ∨ β = 0 ∨ ((F.zeroExp : ℤ) ≤ α ∧ β ≤ (F.zeroExp : ℤ) + 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
      intCdf_uniformOfFinset]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : specialRangeSpecials F α β = ∅
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  have : IsProbabilityMeasure (specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α)
      (specialRangeHi F β)) := by
    apply SpecialFiniteFloatRange.isProbabilityMeasure <;>
      (simp only [specialRangeLo, specialRangeHi]; split_ifs <;> omega)
  rw [intCdf, WithSpecials.real_eq hq0 hq1 measurableSet_Iic, ← intCdf]
  congr 2
  rw [← sum_boole]
  exact sum_congr rfl fun a _ => by
    by_cases ha : a ≤ n
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 ha), Pi.one_apply,
        ite_eq_left_of_eq_true _ _ (eq_true ha)]
    · rw [Set.indicator_of_notMem (by simpa using ha), ite_eq_right_of_eq_false _ _ (eq_false ha)]

/-- **`special_random_primitive_float_range`**: the inclusive range on `[α, β − 1]`. -/
theorem intCdf_specialFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) (q : ℝ) (α β n : ℤ) :
    intCdf (specialFloatRange F W mₑ mₚ q α β) n =
      intCdf (specialFloatInclusiveRange F W mₑ mₚ q α (β - 1)) n :=
  rfl

end Cdf

end Azurite.Probability
