/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.SpecialFiniteFloats

@[expose] public section

/-!
# Special random floats with infinities and `NaN`

The four `special_random_…` generators that can produce a non-finite value. Each is Malachite's
`with_special_value(s)` over a finite generator: with probability `q` one of a list of special
values, each equally likely, and otherwise a value of the finite generator
(`withSpecials μ q T`).

| generator | finite part | special values |
| --- | --- | --- |
| `specialPositiveFloats F mₑ mₚ q` | positive finite | `+∞` |
| `specialNegativeFloats F mₑ mₚ q` | negative finite | `−∞` |
| `specialNonzeroFloats F mₑ mₚ q` | nonzero finite | `+∞`, `−∞` |
| `specialFloats F mₑ mₚ q` | nonzero finite | `+0`, `−0`, `+∞`, `−∞`, `NaN` |

In the sample space `SpecialSignedFloatIndex` the special values are the triples of precision
`0`: `specialZero σ`, `specialInfinity σ`, `specialNaN`. `specialSignedFloatEVal` is the value
in `EReal` (`NaN`, which has no value, is `specialIsNaN`).

**Results** (`0 ≤ q ≤ 1`).

* Each is a probability distribution; a special value is produced with probability `q`
  (`real_special`), each one with probability `q` divided by their number: `q`, `q`, `q/2`,
  `q/5` (`real_infinity`, `real_zero`, `real_nan`).
* Expectations are `(1 − q)` times those of the finite generator plus `q` times the average over
  the special values (`WithSpecials.integral_eq`), so given a finite nonzero float the
  sci-exponent, the precision and the value are distributed as for the finite generator. The
  mean of the value does not exist when `q > 0` (an infinity has positive probability).
* `specialNonzeroFloats`: `0` is a median in `EReal` (`isEMedian_zero`).
* `specialFloats`, `q > 0`: with `NaN` comparable with nothing, at least half of the mass is on
  floats `≤ t` and at least half on floats `≥ t` exactly when `t = 0` (`median_iff`): the
  negative floats and `−∞` have probability `(1 − q)/2 + q/5`, and the two zeros `2q/5`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

/-- Malachite's `with_special_values`: with probability `q` one of the values of `T`, each
equally likely, and otherwise a value of `μ`. -/
noncomputable def withSpecials {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q : ℝ)
    (T : Finset Ω) : Measure Ω :=
  ENNReal.ofReal (1 - q) • μ + ∑ a ∈ T, ENNReal.ofReal (q / #T) • Measure.dirac a

namespace WithSpecials

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω} {q : ℝ}
  {T : Finset Ω}

/-- Expectations: `(1 − q) E_μ[g]` plus `q` times the average of `g` over the special values. -/
theorem integral_eq (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∫ ω, g ω ∂(withSpecials μ q T) = (1 - q) * ∫ ω, g ω ∂μ + q / #T * ∑ a ∈ T, g a := by
  have hd : ∀ a ∈ T, Integrable g (ENNReal.ofReal (q / #T) • Measure.dirac a) := fun a _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold withSpecials
  rw [integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
      (integrable_finsetSum_measure.mpr hd), integral_smul_measure,
    integral_finsetSum_measure hd, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg hq0 (Nat.cast_nonneg _)), smul_eq_mul]

omit [MeasurableSingletonClass Ω] in
theorem sum_dirac_univ (c : ℝ≥0∞) (T : Finset Ω) :
    (∑ a ∈ T, c • Measure.dirac a) Set.univ = #T * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, FunLike.coe_smul,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.card_insert_of_notMem ha]
    push_cast
    ring

omit [MeasurableSingletonClass Ω] in
theorem isProbabilityMeasure [IsProbabilityMeasure μ] (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hT : T.Nonempty) : IsProbabilityMeasure (withSpecials μ q T) := by
  have hc : (#T : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  constructor
  unfold withSpecials
  rw [FunLike.coe_add, Pi.add_apply, sum_dirac_univ, FunLike.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_natCast (#T),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hc,
    ← ENNReal.ofReal_add (by linarith) hq0, sub_add_cancel, ENNReal.ofReal_one]

/-- Probabilities. -/
theorem real_eq [IsFiniteMeasure μ] (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {S : Set Ω}
    (hS : MeasurableSet S) :
    (withSpecials μ q T).real S
      = (1 - q) * μ.real S + q / #T * ∑ a ∈ T, S.indicator (1 : Ω → ℝ) a := by
  rw [← integral_indicator_one hS, integral_eq hq0 hq1 (g := S.indicator (1 : Ω → ℝ))
      ((integrable_const (1 : ℝ)).indicator hS), integral_indicator_one hS]

/-- A set of special values that the finite generator never produces has probability `q`. -/
theorem real_specials [IsFiniteMeasure μ] (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {S : Set Ω}
    (hS : MeasurableSet S) (hμ : μ.real S = 0) (hT : ∀ a ∈ T, a ∈ S) (hne : T.Nonempty) :
    (withSpecials μ q T).real S = q := by
  have hc : (#T : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  rw [real_eq hq0 hq1 hS, hμ, Finset.sum_congr rfl fun a ha => by
    rw [Set.indicator_of_mem (hT a ha), Pi.one_apply], Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- Each special value has probability `q/#T`. -/
theorem real_singleton [IsFiniteMeasure μ] [DecidableEq Ω] (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a : Ω}
    (hμ : μ.real {a} = 0) (ha : a ∈ T) : (withSpecials μ q T).real {a} = q / #T := by
  rw [real_eq hq0 hq1 (measurableSet_singleton a), hμ, Finset.sum_eq_single a]
  · rw [Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply]; ring
  · intro b _ hne
    rw [Set.indicator_of_notMem (by simpa using hne)]
  · intro h; exact absurd ha h

end WithSpecials

/-! ### The special values -/

/-- The infinity of sign `σ`. -/
def specialInfinity (σ : Bool) : SpecialSignedFloatIndex := (σ, 0, 0, 1)

/-- `NaN`. -/
def specialNaN : SpecialSignedFloatIndex := (true, 0, 0, 2)

/-- The outcome is `NaN`. -/
def specialIsNaN (ω : SpecialSignedFloatIndex) : Prop := ω.2.2.1 = 0 ∧ 2 ≤ ω.2.2.2

/-- The value in `EReal`: `0` for a zero, `±∞` for an infinity, the real value otherwise (`NaN`
has no value; it gets a junk one). -/
noncomputable def specialSignedFloatEVal (ω : SpecialSignedFloatIndex) : EReal :=
  if ω.2.2.1 = 0 then (if ω.2.2.2 = 0 then 0 else if ω.1 then ⊤ else ⊥)
  else (specialSignedFloatValue ω : EReal)

/-- `+0`, `−0`, `+∞`, `−∞`, `NaN`. -/
def allSpecials : Finset SpecialSignedFloatIndex :=
  {specialZero true, specialZero false, specialInfinity true, specialInfinity false, specialNaN}

/-- The positive finite generator, on the signed sample space. -/
noncomputable def specialSignedFiniteFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (σ : Bool) :
    Measure SpecialSignedFloatIndex :=
  (specialPositiveFiniteFloats F mₑ mₚ).map fun ω => (σ, ω)

/-- Malachite's `special_random_positive_primitive_floats`, with probability `q` of `+∞`. -/
noncomputable def specialPositiveFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (q : ℝ) :
    Measure SpecialSignedFloatIndex :=
  withSpecials (specialSignedFiniteFloats F mₑ mₚ true) q {specialInfinity true}

/-- Malachite's `special_random_negative_primitive_floats`, with probability `q` of `−∞`. -/
noncomputable def specialNegativeFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (q : ℝ) :
    Measure SpecialSignedFloatIndex :=
  withSpecials (specialSignedFiniteFloats F mₑ mₚ false) q {specialInfinity false}

/-- Malachite's `special_random_nonzero_primitive_floats`, with probability `q` of an
infinity. -/
noncomputable def specialNonzeroFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (q : ℝ) :
    Measure SpecialSignedFloatIndex :=
  withSpecials (specialNonzeroFiniteFloats F mₑ mₚ) q
    {specialInfinity true, specialInfinity false}

/-- Malachite's `special_random_primitive_floats`, with probability `q` of a zero, an infinity
or `NaN`. -/
noncomputable def specialFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (q : ℝ) :
    Measure SpecialSignedFloatIndex :=
  withSpecials (specialNonzeroFiniteFloats F mₑ mₚ) q allSpecials

theorem specialNegativeFiniteFloats_eq (F : FloatFormat) (mₑ mₚ : ℝ≥0) :
    specialNegativeFiniteFloats F mₑ mₚ = specialSignedFiniteFloats F mₑ mₚ false := rfl

theorem sum_allSpecials (f : SpecialSignedFloatIndex → ℝ) :
    ∑ a ∈ allSpecials, f a = f (specialZero true) + f (specialZero false)
      + f (specialInfinity true) + f (specialInfinity false) + f specialNaN := by
  rw [allSpecials, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem card_allSpecials : #allSpecials = 5 := by decide

/-! ### Pointwise facts about the value -/

/-- A float at most `t < 0` is a negative nonzero float or `−∞`. -/
theorem specialEVal_of_le_neg {ω : SpecialSignedFloatIndex} {t : EReal} (ht : t < 0)
    (hn : ¬specialIsNaN ω) (h : specialSignedFloatEVal ω ≤ t) :
    ω.1 = false ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1) := by
  unfold specialSignedFloatEVal at h
  by_cases hp : ω.2.2.1 = 0
  · rw [ite_eq_left hp] at h
    by_cases hc : ω.2.2.2 = 0
    · rw [ite_eq_left hc] at h; exact absurd (h.trans_lt ht) (lt_irrefl _)
    · rw [ite_eq_right hc] at h
      have hc1 : ω.2.2.2 = 1 := by
        unfold specialIsNaN at hn; push Not at hn; have := hn hp; omega
      refine ⟨?_, Or.inr hc1⟩
      by_contra hσ
      rw [ite_eq_left (by simpa using hσ)] at h
      exact absurd (lt_of_le_of_lt h ht) (not_lt.mpr le_top)
  · rw [ite_eq_right hp] at h
    refine ⟨?_, Or.inl hp⟩
    by_contra hσ
    have h0 := specialSigned_nonneg_of_true (ω := ω) (by simpa using hσ)
    have : ((0 : ℝ) : EReal) ≤ (specialSignedFloatValue ω : EReal) := EReal.coe_le_coe_iff.mpr h0
    exact absurd ((this.trans h).trans_lt ht) (lt_irrefl _)

/-- A float at least `t > 0` is a positive nonzero float or `+∞`. -/
theorem specialEVal_of_ge_pos {ω : SpecialSignedFloatIndex} {t : EReal} (ht : 0 < t)
    (hn : ¬specialIsNaN ω) (h : t ≤ specialSignedFloatEVal ω) :
    ω.1 = true ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1) := by
  unfold specialSignedFloatEVal at h
  by_cases hp : ω.2.2.1 = 0
  · rw [ite_eq_left hp] at h
    by_cases hc : ω.2.2.2 = 0
    · rw [ite_eq_left hc] at h; exact absurd (ht.trans_le h) (lt_irrefl _)
    · rw [ite_eq_right hc] at h
      have hc1 : ω.2.2.2 = 1 := by
        unfold specialIsNaN at hn; push Not at hn; have := hn hp; omega
      refine ⟨?_, Or.inr hc1⟩
      by_contra hσ
      rw [ite_eq_right hσ] at h
      exact absurd (lt_of_lt_of_le ht h) (not_lt.mpr bot_le)
  · rw [ite_eq_right hp] at h
    refine ⟨?_, Or.inl hp⟩
    by_contra hσ
    have h0 := specialSigned_nonpos_of_false (ω := ω) (by simpa using hσ)
    have : (specialSignedFloatValue ω : EReal) ≤ ((0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h0
    exact absurd (ht.trans_le (h.trans this)) (lt_irrefl _)

/-- A negative nonzero float is `≤ 0` and not `NaN`. -/
theorem specialEVal_nonpos {ω : SpecialSignedFloatIndex} (hσ : ω.1 = false)
    (hp : ω.2.2.1 ≠ 0) : ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ 0 := by
  refine ⟨fun h => hp h.1, ?_⟩
  unfold specialSignedFloatEVal
  rw [ite_eq_right hp]
  exact_mod_cast specialSigned_nonpos_of_false hσ

/-- A positive nonzero float is `≥ 0` and not `NaN`. -/
theorem specialEVal_nonneg {ω : SpecialSignedFloatIndex} (hσ : ω.1 = true)
    (hp : ω.2.2.1 ≠ 0) : ¬specialIsNaN ω ∧ 0 ≤ specialSignedFloatEVal ω := by
  refine ⟨fun h => hp h.1, ?_⟩
  unfold specialSignedFloatEVal
  rw [ite_eq_right hp]
  exact_mod_cast specialSigned_nonneg_of_true hσ

/-- A negative nonzero float or `−∞` is `≤ 0` and not `NaN`. -/
theorem specialEVal_le_zero_of {ω : SpecialSignedFloatIndex} (hσ : ω.1 = false)
    (h : ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1) : ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ 0 := by
  by_cases hp : ω.2.2.1 = 0
  · have hc : ω.2.2.2 = 1 := h.resolve_left (not_not.mpr hp)
    refine ⟨fun hn => by have := hn.2; omega, ?_⟩
    unfold specialSignedFloatEVal
    rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_right (by simp [hσ])]
    exact bot_le
  · exact specialEVal_nonpos hσ hp

/-- A positive nonzero float or `+∞` is `≥ 0` and not `NaN`. -/
theorem specialEVal_zero_le_of {ω : SpecialSignedFloatIndex} (hσ : ω.1 = true)
    (h : ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1) : ¬specialIsNaN ω ∧ 0 ≤ specialSignedFloatEVal ω := by
  by_cases hp : ω.2.2.1 = 0
  · have hc : ω.2.2.2 = 1 := h.resolve_left (not_not.mpr hp)
    refine ⟨fun hn => by have := hn.2; omega, ?_⟩
    unfold specialSignedFloatEVal
    rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_left hσ]
    exact le_top
  · exact specialEVal_nonneg hσ hp

/-- A zero has value `0` and is not `NaN`. -/
theorem specialEVal_zero {ω : SpecialSignedFloatIndex} (hp : ω.2.2.1 = 0) (hc : ω.2.2.2 = 0) :
    ¬specialIsNaN ω ∧ specialSignedFloatEVal ω = 0 := by
  refine ⟨fun hn => by have := hn.2; omega, ?_⟩
  unfold specialSignedFloatEVal
  rw [ite_eq_left hp, ite_eq_left hc]

/-! ### The finite parts -/

namespace SpecialSignedFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (σ : Bool) :
    IsProbabilityMeasure (specialSignedFiniteFloats F mₑ mₚ σ) :=
  have := SpecialPositiveFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

theorem integrable (σ : Bool) (g : SpecialSignedFloatIndex → ℝ) :
    Integrable g (specialSignedFiniteFloats F mₑ mₚ σ) :=
  (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr (SpecialPositiveFiniteFloats.integrable _ _ _ _)

theorem integral_eq (σ : Bool) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialSignedFiniteFloats F mₑ mₚ σ)
      = ∫ ω, g (σ, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ) :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

/-- The finite generator never produces a triple of precision `0`. -/
theorem real_prec_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (σ : Bool) :
    (specialSignedFiniteFloats F mₑ mₚ σ).real {ω | ω.2.2.1 = 0} = 0 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq,
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM (g' := fun _ => 0)
      fun ω hω => by simp [Set.indicator, hω]]
  simp

end SpecialSignedFiniteFloats

/-- A measure with no mass at precision `0` has none at a special value. -/
theorem real_special_of_prec_zero {μ : Measure SpecialSignedFloatIndex} [IsFiniteMeasure μ]
    (h : μ.real {ω | ω.2.2.1 = 0} = 0) {a : SpecialSignedFloatIndex} (ha : a.2.2.1 = 0) :
    μ.real {a} = 0 :=
  le_antisymm ((measureReal_mono fun ω hω => by
    rw [Set.mem_singleton_iff] at hω; rw [hω]; exact ha).trans_eq h) measureReal_nonneg

/-! ### Positive and negative floats -/

namespace SpecialPositiveFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0) {q : ℝ}

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsProbabilityMeasure (specialPositiveFloats F mₑ mₚ q) :=
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM true
  WithSpecials.isProbabilityMeasure hq0 hq1 (singleton_nonempty _)

/-- Expectations: `(1 − q)` times that of the positive finite floats, plus `q` at `+∞`. -/
theorem integral_eq (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialPositiveFloats F mₑ mₚ q)
      = (1 - q) * ∫ ω, g (true, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ)
        + q * g (specialInfinity true) := by
  unfold specialPositiveFloats
  rw [WithSpecials.integral_eq hq0 hq1 (SpecialSignedFiniteFloats.integrable F mₑ mₚ true g),
    SpecialSignedFiniteFloats.integral_eq]
  simp

/-- **`+∞` has probability `q`.** -/
theorem real_infinity (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (specialPositiveFloats F mₑ mₚ q).real {specialInfinity true} = q := by
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM true
  unfold specialPositiveFloats
  rw [WithSpecials.real_singleton hq0 hq1 (real_special_of_prec_zero
    (SpecialSignedFiniteFloats.real_prec_zero F mₑ mₚ hE hM true) rfl) (mem_singleton_self _)]
  simp

end SpecialPositiveFloats

namespace SpecialNegativeFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0) {q : ℝ}

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsProbabilityMeasure (specialNegativeFloats F mₑ mₚ q) :=
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM false
  WithSpecials.isProbabilityMeasure hq0 hq1 (singleton_nonempty _)

/-- Expectations: `(1 − q)` times that of the negative finite floats, plus `q` at `−∞`. -/
theorem integral_eq (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialNegativeFloats F mₑ mₚ q)
      = (1 - q) * ∫ ω, g (false, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ)
        + q * g (specialInfinity false) := by
  unfold specialNegativeFloats
  rw [WithSpecials.integral_eq hq0 hq1 (SpecialSignedFiniteFloats.integrable F mₑ mₚ false g),
    SpecialSignedFiniteFloats.integral_eq]
  simp

/-- **`−∞` has probability `q`.** -/
theorem real_infinity (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (specialNegativeFloats F mₑ mₚ q).real {specialInfinity false} = q := by
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM false
  unfold specialNegativeFloats
  rw [WithSpecials.real_singleton hq0 hq1 (real_special_of_prec_zero
    (SpecialSignedFiniteFloats.real_prec_zero F mₑ mₚ hE hM false) rfl) (mem_singleton_self _)]
  simp

end SpecialNegativeFloats

/-! ### Nonzero floats and all floats -/

/-- The nonzero finite floats of one sign have probability `1/2`. -/
theorem SpecialNonzeroFiniteFloats.real_sign_ne (F : FloatFormat) (mₑ mₚ : ℝ≥0)
    (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (σ : Bool) :
    (specialNonzeroFiniteFloats F mₑ mₚ).real {ω | ω.1 = σ ∧ ω.2.2.1 ≠ 0} = 1 / 2 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  refine le_antisymm ?_ ?_
  · rw [← SpecialNonzeroFiniteFloats.real_sign F mₑ mₚ hE hM σ]
    exact measureReal_mono fun ω hω => hω.1
  · have h := measureReal_union_le (μ := specialNonzeroFiniteFloats F mₑ mₚ)
      {ω | ω.1 = σ ∧ ω.2.2.1 ≠ 0} {ω | ω.2.2.1 = 0}
    rw [SpecialFiniteFloats.nonzero_real_prec_zero F mₑ mₚ hE hM, add_zero] at h
    refine le_trans ?_ h
    rw [← SpecialNonzeroFiniteFloats.real_sign F mₑ mₚ hE hM σ]
    exact measureReal_mono fun ω hω => by
      by_cases hp : ω.2.2.1 = 0
      · exact Or.inr hp
      · exact Or.inl ⟨hω, hp⟩

namespace SpecialNonzeroFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0) {q : ℝ}

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsProbabilityMeasure (specialNonzeroFloats F mₑ mₚ q) :=
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  WithSpecials.isProbabilityMeasure hq0 hq1 ⟨_, mem_insert_self _ _⟩

/-- Expectations: `(1 − q)` times that of the nonzero finite floats, plus `q/2` at each
infinity. -/
theorem integral_eq (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialNonzeroFloats F mₑ mₚ q)
      = (1 - q) * ∫ ω, g ω ∂(specialNonzeroFiniteFloats F mₑ mₚ)
        + q / 2 * (g (specialInfinity true) + g (specialInfinity false)) := by
  unfold specialNonzeroFloats
  rw [WithSpecials.integral_eq hq0 hq1 (SpecialNonzeroFiniteFloats.integrable F mₑ mₚ g),
    Finset.sum_pair (by decide), Finset.card_pair (by decide)]
  norm_num

/-- **Each infinity has probability `q/2`.** -/
theorem real_infinity (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : Bool) : (specialNonzeroFloats F mₑ mₚ q).real {specialInfinity σ} = q / 2 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  unfold specialNonzeroFloats
  rw [WithSpecials.real_singleton hq0 hq1 (real_special_of_prec_zero
    (SpecialFiniteFloats.nonzero_real_prec_zero F mₑ mₚ hE hM) rfl) (by cases σ <;> decide),
    Finset.card_pair (by decide)]
  norm_num

/-- **`0` is a median** of the value in `EReal`. -/
theorem isEMedian_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsEMedian specialSignedFloatEVal (specialNonzeroFloats F mₑ mₚ q) 0 := by
  have := isProbabilityMeasure F mₑ mₚ hE hM hq0 hq1
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have hbig : ∀ σ : Bool, 1 / 2
      ≤ (specialNonzeroFloats F mₑ mₚ q).real {ω | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} := by
    intro σ
    have h1 : 1 / 2 ≤ (specialNonzeroFiniteFloats F mₑ mₚ).real
        {ω | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} := by
      rw [← SpecialNonzeroFiniteFloats.real_sign_ne F mₑ mₚ hE hM σ]
      exact measureReal_mono fun ω hω => ⟨hω.1, Or.inl hω.2⟩
    unfold specialNonzeroFloats
    rw [WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete, Finset.sum_pair (by decide),
      Finset.card_pair (by decide)]
    have h2 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity true)
        + ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity false) = 1 := by
      cases σ <;> simp [specialInfinity]
    rw [h2]
    push_cast
    nlinarith
  unfold IsEMedian
  rw [two_inv_le_iff_real, two_inv_le_iff_real]
  constructor
  · exact (hbig false).trans (measureReal_mono fun ω hω =>
      (specialEVal_le_zero_of hω.1 hω.2).2)
  · exact (hbig true).trans (measureReal_mono fun ω hω =>
      (specialEVal_zero_le_of hω.1 hω.2).2)

end SpecialNonzeroFloats

namespace SpecialFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0) {q : ℝ}

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsProbabilityMeasure (specialFloats F mₑ mₚ q) :=
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  WithSpecials.isProbabilityMeasure hq0 hq1 ⟨specialNaN, by decide⟩

/-- Expectations: `(1 − q)` times that of the nonzero finite floats, plus `q/5` at each of the
five special values. -/
theorem integral_eq (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialFloats F mₑ mₚ q)
      = (1 - q) * ∫ ω, g ω ∂(specialNonzeroFiniteFloats F mₑ mₚ)
        + q / 5 * (g (specialZero true) + g (specialZero false) + g (specialInfinity true)
          + g (specialInfinity false) + g specialNaN) := by
  unfold specialFloats
  rw [WithSpecials.integral_eq hq0 hq1 (SpecialNonzeroFiniteFloats.integrable F mₑ mₚ g),
    sum_allSpecials, card_allSpecials]
  norm_num

/-- Probabilities. -/
theorem real_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Set SpecialSignedFloatIndex) :
    (specialFloats F mₑ mₚ q).real S
      = (1 - q) * (specialNonzeroFiniteFloats F mₑ mₚ).real S
        + q / 5 * (S.indicator (1 : SpecialSignedFloatIndex → ℝ) (specialZero true)
          + S.indicator (1 : SpecialSignedFloatIndex → ℝ) (specialZero false)
          + S.indicator (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity true)
          + S.indicator (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity false)
          + S.indicator (1 : SpecialSignedFloatIndex → ℝ) specialNaN) := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  unfold specialFloats
  rw [WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete, sum_allSpecials, card_allSpecials]
  norm_num

/-- **Each of the five special values has probability `q/5`.** -/
theorem real_special (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {a : SpecialSignedFloatIndex} (ha : a ∈ allSpecials) :
    (specialFloats F mₑ mₚ q).real {a} = q / 5 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have hp : a.2.2.1 = 0 := by
    simp only [allSpecials, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold specialFloats
  rw [WithSpecials.real_singleton hq0 hq1 (real_special_of_prec_zero
    (SpecialFiniteFloats.nonzero_real_prec_zero F mₑ mₚ hE hM) hp) ha, card_allSpecials]
  norm_num

theorem real_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : Bool) : (specialFloats F mₑ mₚ q).real {specialZero σ} = q / 5 :=
  real_special F mₑ mₚ hE hM hq0 hq1 (by cases σ <;> decide)

theorem real_infinity (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : Bool) : (specialFloats F mₑ mₚ q).real {specialInfinity σ} = q / 5 :=
  real_special F mₑ mₚ hE hM hq0 hq1 (by cases σ <;> decide)

theorem real_nan (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (specialFloats F mₑ mₚ q).real {specialNaN} = q / 5 :=
  real_special F mₑ mₚ hE hM hq0 hq1 (by decide)

/-- **A special value is produced with probability `q`.** -/
theorem real_specials (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (specialFloats F mₑ mₚ q).real {ω | ω.2.2.1 = 0} = q := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  unfold specialFloats
  refine WithSpecials.real_specials hq0 hq1 MeasurableSet.of_discrete
    (SpecialFiniteFloats.nonzero_real_prec_zero F mₑ mₚ hE hM) (fun a ha => ?_)
    ⟨specialNaN, by decide⟩
  simp only [allSpecials, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The median is `0`** when special values are produced (`q > 0`), with `NaN` comparable with
nothing: at least half of the mass is on floats `≤ t` and at least half on floats `≥ t` exactly
when `t = 0`. -/
theorem median_iff (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (t : EReal) :
    ((2⁻¹ : ℝ≥0∞) ≤ specialFloats F mₑ mₚ q {ω | ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ t} ∧
      (2⁻¹ : ℝ≥0∞) ≤ specialFloats F mₑ mₚ q
        {ω | ¬specialIsNaN ω ∧ t ≤ specialSignedFloatEVal ω}) ↔ t = 0 := by
  have := isProbabilityMeasure F mₑ mₚ hE hM hq0.le hq1
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  -- the nonzero floats of one sign, with their infinity: probability `(1 − q)/2 + q/5`
  have hside : ∀ σ : Bool, (specialFloats F mₑ mₚ q).real
      {ω | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} ≤ (1 - q) / 2 + q / 5 := by
    intro σ
    have h1 : (specialNonzeroFiniteFloats F mₑ mₚ).real
        {ω | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} ≤ 1 / 2 := by
      rw [← SpecialNonzeroFiniteFloats.real_sign F mₑ mₚ hE hM σ]
      exact measureReal_mono fun ω hω => hω.1
    rw [real_eq F mₑ mₚ hE hM hq0.le hq1]
    have h2 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialZero true)
        + ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialZero false)
        + ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity true)
        + ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity false)
        + ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) specialNaN = 1 := by
      cases σ <;> simp [specialZero, specialInfinity, specialNaN]
    rw [h2]
    nlinarith
  -- one sign's nonzero floats, its infinity and the zeros: probability `(1 − q)/2 + 3q/5`
  have hbig : ∀ σ : Bool, (1 - q) / 2 + 3 * q / 5 ≤ (specialFloats F mₑ mₚ q).real
      {ω | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)) ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)} := by
    intro σ
    have h1 : 1 / 2 ≤ (specialNonzeroFiniteFloats F mₑ mₚ).real
        {ω | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)) ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)} := by
      rw [← SpecialNonzeroFiniteFloats.real_sign_ne F mₑ mₚ hE hM σ]
      exact measureReal_mono fun ω hω => Or.inl ⟨hω.1, Or.inl hω.2⟩
    rw [real_eq F mₑ mₚ hE hM hq0.le hq1]
    have h2 : ({ω : SpecialSignedFloatIndex | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1))
            ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialZero true)
        + ({ω : SpecialSignedFloatIndex | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1))
            ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialZero false)
        + ({ω : SpecialSignedFloatIndex | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1))
            ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity true)
        + ({ω : SpecialSignedFloatIndex | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1))
            ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) (specialInfinity false)
        + ({ω : SpecialSignedFloatIndex | (ω.1 = σ ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1))
            ∨ (ω.2.2.1 = 0 ∧ ω.2.2.2 = 0)}).indicator
          (1 : SpecialSignedFloatIndex → ℝ) specialNaN = 3 := by
      cases σ <;> simp [specialZero, specialInfinity, specialNaN] <;> norm_num
    rw [h2]
    nlinarith
  rw [two_inv_le_iff_real, two_inv_le_iff_real]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (measureReal_mono (μ := specialFloats F mₑ mₚ q)
        (show {ω | ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ t}
            ⊆ {ω | ω.1 = false ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} from
          fun ω hω => specialEVal_of_le_neg hlt hω.1 hω.2)).trans (hside false)
      linarith
    · have := (measureReal_mono (μ := specialFloats F mₑ mₚ q)
        (show {ω | ¬specialIsNaN ω ∧ t ≤ specialSignedFloatEVal ω}
            ⊆ {ω | ω.1 = true ∧ (ω.2.2.1 ≠ 0 ∨ ω.2.2.2 = 1)} from
          fun ω hω => specialEVal_of_ge_pos hgt hω.1 hω.2)).trans (hside true)
      linarith
  · rintro rfl
    constructor
    · refine le_trans (by linarith) ((hbig false).trans (measureReal_mono fun ω hω => ?_))
      rcases hω with ⟨hσ, h⟩ | ⟨hp, hc⟩
      · exact specialEVal_le_zero_of hσ h
      · exact ⟨(specialEVal_zero hp hc).1, (specialEVal_zero hp hc).2.le⟩
    · refine le_trans (by linarith) ((hbig true).trans (measureReal_mono fun ω hω => ?_))
      rcases hω with ⟨hσ, h⟩ | ⟨hp, hc⟩
      · exact specialEVal_zero_le_of hσ h
      · exact ⟨(specialEVal_zero hp hc).1, (specialEVal_zero hp hc).2.ge⟩

end SpecialFloats

end Azurite.Probability
