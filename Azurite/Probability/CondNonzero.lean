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
# Conditioning a distribution on the integers on a nonzero value

Malachite's `nonzero_values` drops the zeros of a generator: the distribution `μ` becomes
`condNonzero μ = μ[|{0}ᶜ]`. For a probability measure `μ` on `ℤ` with `p = μ {0} < 1`,
`q = 1 − p`, mean `m`, variance `V` and central moments `c₃`, `c₄` (every function integrable,
as for a distribution with finitely many values):

* `P'(s) = (P(s) − p [0 ∈ s])/q` (`measureReal_eq`), `P'(x) = P(x)/q` for `x ≠ 0`
  (`measureReal_singleton`), and `E'[g] = (E[g] − p g(0))/q` (`integral_eq`);
* the modes are the nonzero modes of `μ`, when it has one (`isMode_iff`);
* the mean is `m/q` (`mean_eq`);
* the variance is `V/q − m² p/q²` (`variance_eq`);
* the third central moment is `c₃/q + m p (m² (1 + p) − 3 q V)/q³` (`centralMoment_three_eq`);
* the fourth central moment is
  `c₄/q − 4 m p c₃/q² + 6 m² p² V/q³ − m⁴ p (1 + p + p²)/q⁴` (`centralMoment_four_eq`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- `μ` conditioned on a nonzero value (Malachite's `nonzero_values` of a generator). -/
noncomputable def condNonzero (μ : Measure ℤ) : Measure ℤ := μ[|({0} : Set ℤ)ᶜ]

namespace CondNonzero

variable {μ : Measure ℤ} [IsProbabilityMeasure μ]

theorem compl_real : μ.real ({0} : Set ℤ)ᶜ = 1 - μ.real {0} :=
  probReal_compl_eq_one_sub (measurableSet_singleton _)

theorem compl_ne_zero (hp : μ.real {0} < 1) : μ ({0} : Set ℤ)ᶜ ≠ 0 := by
  intro h
  have : μ.real ({0} : Set ℤ)ᶜ = 0 := by rw [Measure.real, h]; rfl
  rw [compl_real] at this
  linarith

theorem isProbabilityMeasure (hp : μ.real {0} < 1) : IsProbabilityMeasure (condNonzero μ) :=
  cond_isProbabilityMeasure (compl_ne_zero hp)

instance : IsFiniteMeasure (condNonzero μ) := by
  unfold condNonzero; infer_instance

/-- **The probability of a set**: `(P(s) − p [0 ∈ s])/q`. -/
theorem measureReal_eq (s : Set ℤ) :
    (condNonzero μ).real s = (μ.real s - μ.real {0} * s.indicator 1 0) / (1 - μ.real {0}) := by
  unfold condNonzero
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, compl_real, inv_mul_eq_div]
  congr 1
  by_cases h0 : (0 : ℤ) ∈ s
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one, eq_sub_iff_add_eq,
      ← measureReal_union (by
        rw [Set.disjoint_singleton_right]; exact fun h => h.1 rfl) (measurableSet_singleton _)]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨-, h⟩ | rfl)
      · exact h
      · exact h0
    · intro h
      by_cases hy : y = 0
      · exact Or.inr hy
      · exact Or.inl ⟨hy, h⟩
  · rw [Set.indicator_of_notMem h0, mul_zero, sub_zero]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨fun hy => h0 (hy ▸ h), h⟩⟩

/-- **The point probabilities**: `0` at `0`, and `P(x)/q` elsewhere. -/
theorem measureReal_singleton (x : ℤ) :
    (condNonzero μ).real {x} = if x = 0 then 0 else μ.real {x} / (1 - μ.real {0}) := by
  rw [measureReal_eq]
  by_cases h : x = 0
  · subst h
    rw [ite_eq_left rfl, Set.indicator_of_mem (by simp), Pi.one_apply, mul_one, sub_self, zero_div]
  · rw [ite_eq_right h, Set.indicator_of_notMem (by simpa using Ne.symm h), mul_zero, sub_zero]

/-- **Expectations**: `E'[g] = (E[g] − p g(0))/q`. -/
theorem integral_eq {g : ℤ → ℝ} (hg : Integrable g μ) :
    ∫ x, g x ∂(condNonzero μ) = (∫ x, g x ∂μ - μ.real {0} * g 0) / (1 - μ.real {0}) := by
  unfold condNonzero ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, compl_real, smul_eq_mul,
    inv_mul_eq_div]
  congr 1
  have h := integral_add_compl (μ := μ) (measurableSet_singleton (0 : ℤ)) hg
  rw [integral_singleton, smul_eq_mul] at h
  linarith

/-- A mode of a probability measure on `ℤ` has positive probability. -/
theorem pos_of_isMode {x₀ : ℤ} (hmode : IsMode μ x₀) : 0 < μ.real {x₀} := by
  by_contra h
  have h0 : μ {x₀} = 0 := by
    have : μ.real {x₀} = 0 := le_antisymm (not_lt.mp h) measureReal_nonneg
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at this
  have hμ : μ = 0 := Measure.ext_iff_singleton.mpr fun y => by
    rw [FunLike.coe_zero, Pi.zero_apply]
    exact le_antisymm (h0 ▸ hmode y) zero_le
  exact IsProbabilityMeasure.ne_zero μ hμ

/-- **The modes** are the nonzero modes of `μ`, when `μ` has one. -/
theorem isMode_iff (hp : μ.real {0} < 1) {x₀ : ℤ} (hx₀ : x₀ ≠ 0) (hmode : IsMode μ x₀)
    (x : ℤ) : IsMode (condNonzero μ) x ↔ x ≠ 0 ∧ IsMode μ x := by
  have hpos := pos_of_isMode hmode
  have hq : 0 < 1 - μ.real {0} := by linarith
  have hreal : ∀ {ν : Measure ℤ} [IsFiniteMeasure ν] (z : ℤ),
      IsMode ν z ↔ ∀ y, ν.real {y} ≤ ν.real {z} := by
    intro ν _ z
    unfold IsMode
    refine forall_congr' fun y => ?_
    rw [← ofReal_measureReal (μ := ν) (s := {y}), ← ofReal_measureReal (μ := ν) (s := {z}),
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
  rw [hreal, hreal]
  constructor
  · intro h
    have h0 := h x₀
    rw [measureReal_singleton, measureReal_singleton, ite_eq_right hx₀] at h0
    have hx : x ≠ 0 := by
      rintro rfl
      rw [ite_eq_left rfl] at h0
      have := div_pos hpos hq
      linarith
    rw [ite_eq_right hx, div_le_div_iff_of_pos_right hq] at h0
    exact ⟨hx, fun y => ((hreal x₀).mp hmode y).trans h0⟩
  · rintro ⟨hx, h⟩ y
    rw [measureReal_singleton, measureReal_singleton, ite_eq_right hx]
    split_ifs
    · exact div_nonneg measureReal_nonneg hq.le
    · exact (div_le_div_iff_of_pos_right hq).mpr (h y)

/-! ### Mean and central moments -/

/-- **The mean** is `m/q`. -/
theorem mean_eq (hint : ∀ g : ℤ → ℝ, Integrable g μ) :
    ∫ x, intVal x ∂(condNonzero μ) = (∫ x, intVal x ∂μ) / (1 - μ.real {0}) := by
  rw [integral_eq (hint _)]
  simp [intVal]

/-- The central moments: `E'[(X − m/q)^j] = (E[(X − m/q)^j] − p (−m/q)^j)/q`. -/
theorem centralMoment_eq (hint : ∀ g : ℤ → ℝ, Integrable g μ) (j : ℕ) :
    centralMoment intVal j (condNonzero μ)
      = (∫ x, (intVal x - (∫ y, intVal y ∂μ) / (1 - μ.real {0})) ^ j ∂μ
          - μ.real {0} * (-((∫ y, intVal y ∂μ) / (1 - μ.real {0}))) ^ j)
        / (1 - μ.real {0}) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hint, integral_eq (hint _)]
  simp [intVal]

omit [IsProbabilityMeasure μ] in
/-- `E[(X − m)^i]` is the `i`-th central moment. -/
theorem integral_pow_eq (i : ℕ) :
    ∫ x, (intVal x - ∫ y, intVal y ∂μ) ^ i ∂μ = centralMoment intVal i μ := rfl

theorem centralMoment_one_eq (hint : ∀ g : ℤ → ℝ, Integrable g μ) :
    centralMoment intVal 1 μ = 0 := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply, pow_one]
  rw [integral_sub (hint _) (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self]

/-- **The variance** is `V/q − m² p/q²`. -/
theorem variance_eq (hp : μ.real {0} < 1) (hint : ∀ g : ℤ → ℝ, Integrable g μ) :
    variance intVal (condNonzero μ)
      = variance intVal μ / (1 - μ.real {0})
        - (∫ x, intVal x ∂μ) ^ 2 * μ.real {0} / (1 - μ.real {0}) ^ 2 := by
  have hq : 1 - μ.real {0} ≠ 0 := by linarith
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hint]
  set M := ∫ y, intVal y ∂μ with hM
  set d := M / (1 - μ.real {0}) - M with hd
  have hfun : (fun x : ℤ => (intVal x - M / (1 - μ.real {0})) ^ 2)
      = fun x => (intVal x - M) ^ 2 + (-(2 * d) * (intVal x - M) ^ 1 + d ^ 2) := by
    funext x; rw [hd]; ring
  rw [hfun, integral_add (hint _) (hint _), integral_add (hint _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hM, integral_pow_eq,
    integral_pow_eq, centralMoment_one_eq hint, ← hM, hd]
  generalize centralMoment intVal 2 μ = V
  generalize μ.real {0} = p at hq ⊢
  field_simp
  ring

/-- **The third central moment** is `c₃/q + m p (m² (1 + p) − 3 q V)/q³`. -/
theorem centralMoment_three_eq (hp : μ.real {0} < 1) (hint : ∀ g : ℤ → ℝ, Integrable g μ) :
    centralMoment intVal 3 (condNonzero μ)
      = centralMoment intVal 3 μ / (1 - μ.real {0})
        + (∫ x, intVal x ∂μ) * μ.real {0}
          * ((∫ x, intVal x ∂μ) ^ 2 * (1 + μ.real {0})
            - 3 * (1 - μ.real {0}) * variance intVal μ) / (1 - μ.real {0}) ^ 3 := by
  have hq : 1 - μ.real {0} ≠ 0 := by linarith
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hint]
  set M := ∫ y, intVal y ∂μ with hM
  set d := M / (1 - μ.real {0}) - M with hd
  have hfun : (fun x : ℤ => (intVal x - M / (1 - μ.real {0})) ^ 3)
      = fun x => (intVal x - M) ^ 3 + (-(3 * d) * (intVal x - M) ^ 2
        + (3 * d ^ 2 * (intVal x - M) ^ 1 + -d ^ 3)) := by
    funext x; rw [hd]; ring
  rw [hfun, integral_add (hint _) (hint _), integral_add (hint _) (hint _),
    integral_add (hint _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hM, integral_pow_eq, integral_pow_eq,
    integral_pow_eq, centralMoment_one_eq hint, ← hM, hd]
  generalize centralMoment intVal 2 μ = V
  generalize centralMoment intVal 3 μ = C
  generalize μ.real {0} = p at hq ⊢
  field_simp
  ring

/-- **The fourth central moment** is
`c₄/q − 4 m p c₃/q² + 6 m² p² V/q³ − m⁴ p (1 + p + p²)/q⁴`. -/
theorem centralMoment_four_eq (hp : μ.real {0} < 1) (hint : ∀ g : ℤ → ℝ, Integrable g μ) :
    centralMoment intVal 4 (condNonzero μ)
      = centralMoment intVal 4 μ / (1 - μ.real {0})
        - 4 * (∫ x, intVal x ∂μ) * μ.real {0} * centralMoment intVal 3 μ / (1 - μ.real {0}) ^ 2
        + 6 * (∫ x, intVal x ∂μ) ^ 2 * μ.real {0} ^ 2 * variance intVal μ
          / (1 - μ.real {0}) ^ 3
        - (∫ x, intVal x ∂μ) ^ 4 * μ.real {0} * (1 + μ.real {0} + μ.real {0} ^ 2)
          / (1 - μ.real {0}) ^ 4 := by
  have hq : 1 - μ.real {0} ≠ 0 := by linarith
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hint]
  set M := ∫ y, intVal y ∂μ with hM
  set d := M / (1 - μ.real {0}) - M with hd
  have hfun : (fun x : ℤ => (intVal x - M / (1 - μ.real {0})) ^ 4)
      = fun x => (intVal x - M) ^ 4 + (-(4 * d) * (intVal x - M) ^ 3
        + (6 * d ^ 2 * (intVal x - M) ^ 2 + (-(4 * d ^ 3) * (intVal x - M) ^ 1 + d ^ 4))) := by
    funext x; rw [hd]; ring
  rw [hfun, integral_add (hint _) (hint _), integral_add (hint _) (hint _),
    integral_add (hint _) (hint _), integral_add (hint _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, hM, integral_pow_eq, integral_pow_eq, integral_pow_eq, integral_pow_eq,
    centralMoment_one_eq hint, ← hM, hd]
  generalize centralMoment intVal 2 μ = V
  generalize centralMoment intVal 3 μ = C
  generalize centralMoment intVal 4 μ = D
  generalize μ.real {0} = p at hq ⊢
  field_simp
  ring

end CondNonzero

end Azurite.Probability
