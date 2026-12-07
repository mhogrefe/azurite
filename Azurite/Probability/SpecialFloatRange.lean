/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.SpecialFloats
public import Azurite.Probability.UniformFloatSpecialCases
public import Azurite.Probability.GeometricUnsigneds

@[expose] public section

/-!
# Special random floats in a range

Malachite's `special_random_primitive_float_inclusive_range(a, b, mₑ, mₚ, q)` and
`special_random_primitive_float_range` (the same on `[a, b)`).

**The generator**, for a range `[a, b]` of positive finite floats
(`specialPositiveFloatRange F W mₑ mₚ kₐ k_b`, on the bit patterns `kₐ ≤ k_b` of `a` and `b`):

1. a sci-exponent `s` from `geometric_random_signed_inclusive_range(eₐ, e_b, mₑ)`, `eₐ` and `e_b`
   the sci-exponents of `a` and `b` (`specialRangeExpLaw`);
2. a precision: with `p₀ < p₁ < ⋯ < p_{L−1}` the precisions of the floats of the range with
   sci-exponent `s`, the precision `p_i` with `i = G mod L`, where `G` is drawn by
   `geometric_random_unsigneds::<usize>(mₚ)` (`precIndexProb W mₚ L i`, `W` the width of
   `usize`);
3. a float of the range with that sci-exponent and precision, uniformly.

This is an instance of a general three-stage distribution on a finite set of items labelled by
an exponent and a precision (`threeStage`); the labels of a bit pattern are
`F.patternSciExp` and `F.patternPrecision`, read off its value `F.magUnits k` in units of the
least float. The signed and special layers are as for the other generators
(`specialFiniteFloatRange`, `specialFloatInclusiveRange`, `specialFloatRange`).

The model is the intended distribution: stage 3 is uniform over the floats of the range. (The
implementation computes the mantissa range with `mantissas_inclusive`.)

**What is in closed form.**

* The probability of a float is `P(s) · π(L, i) / N`, with `N` the number of floats of the range
  with its sci-exponent and precision (`SpecialPositiveFloatRange.real_singleton`,
  `stageWeight`).
* **The sci-exponent** has exactly the truncated geometric distribution of stage 1, whatever
  the range (`SpecialPositiveFloatRange.integral_exponent`); its statistics are those of
  `GeometricSignedRange`, in whichever of its three forms the signs of `eₐ` and `e_b` select.
* **The precision index**: with `ρ = mₚ/(1 + mₚ)` and `2^W = L c + r`,

    `π(L, i) = ρ^i ((1 − ρ^(Lc))/(1 − ρ^L) + [i < r] ρ^(Lc)) / ((1 + mₚ)(1 − ρ^(2^W)))`

  (`precIndexProb_eq`), which is `ρ^i (1 − ρ)/(1 − ρ^L)` up to a relative error of order
  `ρ^(2^W − L)`. Note that the index starts at `0`: where every precision `1, …, P` is available
  (a whole binade), the precision is distributed as for
  `special_random_positive_finite_primitive_floats` with `mₚ + 1` in place of `mₚ`.
* It is a probability distribution in every case (`isProbabilityMeasure`), given
  `0 ≤ α ≤ β ≤ 2Z + 1` for the ordered representations.

**What is not.** In the two end binades of the range the available precisions and the counts
`N` depend on the bits of `a` and `b` (a precision `p` is available when an odd multiple of the
right power of two lies in the range), so the precision and the value have no closed form in
general; they are the finite sums of `ThreeStage.integral_eq`. Not formalized: the counts for a
whole binade (`L = P(s)`, `N = 2^(p−2)`), which make a range of whole binades agree with
`SpecialPositiveFiniteFloats` on those binades.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

/-! ### A three-stage generator on a finite labelled set -/

section ThreeStage

variable {ι : Type*}

/-- The precisions that occur among the items with exponent `s`. -/
def stagePrecs (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ) (s : ℤ) : Finset ℕ :=
  (I.filter fun φ => e φ = s).image p

/-- The rank of the precision of `φ` among the precisions that occur with its exponent. -/
def stageRank (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ) (φ : ι) : ℕ :=
  #((stagePrecs I e p (e φ)).filter (· < p φ))

/-- The number of items with the exponent and the precision of `φ`. -/
def stageCount (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ) (φ : ι) : ℕ :=
  #(I.filter fun ψ => e ψ = e φ ∧ p ψ = p φ)

/-- The probability of the item `φ`: `wₑ(s) · π(L, rank) / N`. -/
noncomputable def stageWeight (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ) (we : ℤ → ℝ)
    (π : ℕ → ℕ → ℝ) (φ : ι) : ℝ :=
  we (e φ) * π #(stagePrecs I e p (e φ)) (stageRank I e p φ) / stageCount I e p φ

/-- The three-stage distribution on the items `I`, each with an exponent `e φ` and a precision
`p φ`: an exponent `s` with probability `wₑ(s)`; then, with `L` the number of precisions that
occur at exponent `s`, the `i`-th smallest of them with probability `π(L, i)`; then an item
with that exponent and precision, uniformly. -/
noncomputable def threeStage [MeasurableSpace ι] (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ)
    (we : ℤ → ℝ) (π : ℕ → ℕ → ℝ) : Measure ι :=
  ∑ φ ∈ I, ENNReal.ofReal (stageWeight I e p we π φ) • Measure.dirac φ

/-- Ranks enumerate a finite set of naturals. -/
theorem sum_rank (S : Finset ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ S, g #(S.filter (· < q)) = ∑ i ∈ range #S, g i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl m (hm m h)
    rw [Finset.sum_insert hmS, Finset.card_insert_of_notMem hmS, Finset.sum_range_succ, ← ih,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      congr 2
      rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hm q hq).le)]
    · congr 2
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl m)]
      exact Finset.filter_true_of_mem hm

variable (I : Finset ι) (e : ι → ℤ) (p : ι → ℕ) (we : ℤ → ℝ) (π : ℕ → ℕ → ℝ)

/-- The weights of the items with exponent `s` sum to `wₑ(s)`. -/
theorem sum_stageWeight (hπ : ∀ L, 0 < L → ∑ i ∈ range L, π L i = 1) (g : ℤ → ℝ) :
    ∑ φ ∈ I, stageWeight I e p we π φ * g (e φ) = ∑ s ∈ I.image e, we s * g s := by
  refine (Finset.sum_image' (fun φ => stageWeight I e p we π φ * g (e φ)) fun c hc => ?_).symm
  set s := e c with hs
  set Is := I.filter fun φ => e φ = s with hIs
  have hinner : ∑ φ ∈ Is, π #(stagePrecs I e p s) (stageRank I e p φ) / stageCount I e p φ
      = 1 := by
    have hstep := Finset.sum_image'
      (f := fun q => π #(stagePrecs I e p s) #((stagePrecs I e p s).filter (· < q)))
      (s := Is) (g := p)
      (fun φ => π #(stagePrecs I e p s) (stageRank I e p φ) / stageCount I e p φ)
      (fun d hd => by
        have hds : e d = s := (Finset.mem_filter.mp hd).2
        have hmem : d ∈ Is.filter fun ψ => p ψ = p d := Finset.mem_filter.mpr ⟨hd, rfl⟩
        have hcard : #(Is.filter fun ψ => p ψ = p d) ≠ 0 := (Finset.card_pos.mpr ⟨d, hmem⟩).ne'
        have hterm : ∀ ψ ∈ Is.filter fun ψ => p ψ = p d,
            π #(stagePrecs I e p s) (stageRank I e p ψ) / stageCount I e p ψ
              = π #(stagePrecs I e p s) #((stagePrecs I e p s).filter (· < p d))
                / #(Is.filter fun ψ => p ψ = p d) := by
          intro ψ hψ
          obtain ⟨hψI, hψp⟩ := Finset.mem_filter.mp hψ
          have hψs : e ψ = s := (Finset.mem_filter.mp hψI).2
          unfold stageRank stageCount
          rw [hψs, hψp, hIs, Finset.filter_filter]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        field_simp)
    have himg : Is.image p = stagePrecs I e p s := rfl
    rw [← hstep, himg, sum_rank]
    refine hπ _ (Finset.card_pos.mpr ⟨p c, Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩, rfl⟩⟩)
  have hterm : ∀ φ ∈ Is, stageWeight I e p we π φ * g (e φ)
      = we s * g s * (π #(stagePrecs I e p s) (stageRank I e p φ) / stageCount I e p φ) := by
    intro φ hφ
    have hφs : e φ = s := (Finset.mem_filter.mp hφ).2
    unfold stageWeight
    rw [hφs]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hinner, mul_one]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Expectations are finite sums over the items. -/
theorem ThreeStage.integral_eq (hW : ∀ φ ∈ I, 0 ≤ stageWeight I e p we π φ) (g : ι → ℝ) :
    ∫ φ, g φ ∂(threeStage I e p we π) = ∑ φ ∈ I, stageWeight I e p we π φ * g φ := by
  unfold threeStage
  rw [integral_finsetSum_measure fun φ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hW φ hφ), smul_eq_mul]

/-- **The exponent** has the distribution `wₑ`. -/
theorem ThreeStage.integral_exponent (hW : ∀ φ ∈ I, 0 ≤ stageWeight I e p we π φ)
    (hπ : ∀ L, 0 < L → ∑ i ∈ range L, π L i = 1) (g : ℤ → ℝ) :
    ∫ φ, g (e φ) ∂(threeStage I e p we π) = ∑ s ∈ I.image e, we s * g s := by
  rw [ThreeStage.integral_eq I e p we π hW, sum_stageWeight I e p we π hπ]

/-- **The probability of an item**: `wₑ(s) · π(L, rank) / N`. -/
theorem ThreeStage.real_singleton (hW : ∀ φ ∈ I, 0 ≤ stageWeight I e p we π φ) {φ : ι}
    (hφ : φ ∈ I) : (threeStage I e p we π).real {φ} = stageWeight I e p we π φ := by
  rw [← integral_indicator_one (measurableSet_singleton φ),
    ThreeStage.integral_eq I e p we π hW, Finset.sum_eq_single φ]
  · rw [Set.indicator_of_mem (Set.mem_singleton φ), Pi.one_apply, mul_one]
  · intro ψ _ hne
    rw [Set.indicator_of_notMem (by simpa using hne), mul_zero]
  · intro h; exact absurd hφ h

end ThreeStage

/-! ### Measures on `ℤ` concentrated on a finite set -/

/-- Integrals against a finite measure on `ℤ` concentrated on a finite set are finite sums. -/
theorem integral_eq_sum_of_real_compl {μ : Measure ℤ} [IsFiniteMeasure μ] (T : Finset ℤ)
    (h : μ.real {s | s ∉ T} = 0) (g : ℤ → ℝ) :
    ∫ s, g s ∂μ = ∑ s ∈ T, μ.real {s} * g s := by
  have h0 : μ {s | s ∉ T} = 0 := (measureReal_eq_zero_iff).mp h
  have hae : g =ᵐ[μ] fun s => ∑ t ∈ T, ({t} : Set ℤ).indicator (fun _ => g t) s := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs => ?_) h0
    by_contra hsT
    simp only [Set.mem_ofPred_eq, not_not] at hsT
    apply hs
    rw [Finset.sum_eq_single s (fun t _ hne => Set.indicator_of_notMem (by simpa using hne.symm) _)
      (fun h => absurd hsT h), Set.indicator_of_mem (Set.mem_singleton s)]
  rw [integral_congr_ae hae, integral_finsetSum T fun t _ =>
    (integrable_const (g t)).indicator (measurableSet_singleton t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_indicator_const _ (measurableSet_singleton t), smul_eq_mul]

namespace GeometricSignedRange

variable {a b : ℤ} {m : ℝ≥0}

open GeometricUnsignedRange

/-- The signed range distribution is a probability distribution, in all three forms. -/
theorem isProbabilityMeasure_of_lt (hab : a < b) :
    IsProbabilityMeasure (geometricSignedRange a b m) := by
  by_cases ha : 0 ≤ a
  · rw [nonneg_eq ha]
    have := GeometricUnsignedRange.isProbabilityMeasure (a := a.toNat) (b := b.toNat) (m := m)
      (by omega)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this
  by_cases hb : b ≤ 1
  · rw [nonpos_eq (by omega) hb]
    have := GeometricUnsignedRange.isProbabilityMeasure (a := (1 - b).toNat)
      (b := (1 - a).toNat) (m := m) (by omega)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this
  · exact isProbabilityMeasure_mixed (by omega) (by omega)

/-- The values are in `[a, b)`. -/
theorem real_outside (hab : a < b) :
    (geometricSignedRange a b m).real {s | s ∉ Finset.Ico a b} = 0 := by
  by_cases ha : 0 ≤ a
  · rw [nonneg_eq ha, map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      ← integral_indicator_one MeasurableSet.of_discrete, GeometricUnsignedRange.integral_eq]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [Set.indicator_of_notMem (by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_Ico, not_not]; omega),
      mul_zero]
  by_cases hb : b ≤ 1
  · rw [nonpos_eq (by omega) hb,
      map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
      ← integral_indicator_one MeasurableSet.of_discrete, GeometricUnsignedRange.integral_eq]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [Set.indicator_of_notMem (by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_Ico, not_not]; omega),
      mul_zero]
  · rw [← integral_indicator_one MeasurableSet.of_discrete, integral_mixed (by omega) (by omega)]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Set.indicator_of_notMem (by simpa using hn), mul_zero]

/-- Integrals against the signed range distribution are finite sums over `[a, b)`. -/
theorem integral_eq_sum (hab : a < b) (g : ℤ → ℝ) :
    ∫ s, g s ∂(geometricSignedRange a b m)
      = ∑ s ∈ Finset.Ico a b, (geometricSignedRange a b m).real {s} * g s :=
  have := isProbabilityMeasure_of_lt (m := m) hab
  integral_eq_sum_of_real_compl _ (real_outside hab) g

theorem sum_real (hab : a < b) :
    ∑ s ∈ Finset.Ico a b, (geometricSignedRange a b m).real {s} = 1 := by
  have := isProbabilityMeasure_of_lt (m := m) hab
  have h := integral_eq_sum (m := m) hab fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  exact h.symm

end GeometricSignedRange

/-! ### The precision index -/

/-- The probability that the precision index is `i` when `L` precisions are available: the index
is `G mod L`, with `G` from `geometric_random_unsigneds::<usize>` (`W` the width of `usize`). -/
noncomputable def precIndexProb (W : ℕ) (mₚ : ℝ≥0) (L i : ℕ) : ℝ :=
  (geometricUnsigneds W mₚ).real {g | g % L = i}

theorem precIndexProb_nonneg (W : ℕ) (mₚ : ℝ≥0) (L i : ℕ) : 0 ≤ precIndexProb W mₚ L i :=
  measureReal_nonneg

theorem precIndexProb_eq_sum (W : ℕ) (mₚ : ℝ≥0) (L i : ℕ) :
    precIndexProb W mₚ L i
      = ∑ j ∈ range (2 ^ W), truncProb 0 (2 ^ W) mₚ j
          * ({g : ℕ | g % L = i}).indicator (1 : ℕ → ℝ) j := by
  unfold precIndexProb geometricUnsigneds
  rw [← integral_indicator_one MeasurableSet.of_discrete, GeometricUnsignedRange.integral_eq]
  simp

theorem sum_precIndexProb (W : ℕ) (mₚ : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    ∑ i ∈ range L, precIndexProb W mₚ L i = 1 := by
  rw [Finset.sum_congr rfl fun i _ => precIndexProb_eq_sum W mₚ L i, Finset.sum_comm]
  have hinner : ∀ j : ℕ, ∑ i ∈ range L, truncProb 0 (2 ^ W) mₚ j
      * ({g : ℕ | g % L = i}).indicator (1 : ℕ → ℝ) j = truncProb 0 (2 ^ W) mₚ j := by
    intro j
    rw [← Finset.mul_sum, Finset.sum_eq_single (j % L)]
    · rw [Set.indicator_of_mem (by simp), Pi.one_apply, mul_one]
    · intro i _ hne
      rw [Set.indicator_of_notMem (by simpa using hne.symm)]
    · intro h; exact absurd (mem_range.mpr (Nat.mod_lt j hL)) h
  rw [Finset.sum_congr rfl fun j _ => hinner j]
  have := GeometricUnsignedRange.sum_truncProb (a := 0) (b := 2 ^ W) (m := mₚ) (Nat.two_pow_pos W)
  simpa using this

/-- A sum over `L c` terms, in `c` blocks of `L`. -/
theorem sum_range_mul_block (g : ℕ → ℝ) (L c : ℕ) :
    ∑ j ∈ range (L * c), g j = ∑ k ∈ range c, ∑ r ∈ range L, g (L * k + r) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The precision index, by residue classes: with `2^W = L c + r`, the index `i` collects the
values `i, i + L, …` of `G`, `c` of them, and one more if `i < r`. -/
theorem precIndexProb_eq_blocks (W : ℕ) (mₚ : ℝ≥0) {L i : ℕ} (hL : 0 < L) (hi : i < L) :
    precIndexProb W mₚ L i
      = ∑ k ∈ range (2 ^ W / L), truncProb 0 (2 ^ W) mₚ (L * k + i)
        + if i < 2 ^ W % L then truncProb 0 (2 ^ W) mₚ (L * (2 ^ W / L) + i) else 0 := by
  rw [precIndexProb_eq_sum,
    Finset.sum_congr (show range (2 ^ W) = range (L * (2 ^ W / L) + 2 ^ W % L) by
      rw [Nat.div_add_mod]) fun _ _ => rfl,
    Finset.sum_range_add, sum_range_mul_block]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem (by
        simp only [Set.mem_ofPred_eq, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi),
        Pi.one_apply, mul_one]
    · intro r hr hne
      rw [Set.indicator_of_notMem (by
        simp only [Set.mem_ofPred_eq, Nat.mul_add_mod]
        rw [Nat.mod_eq_of_lt (mem_range.mp hr)]; exact hne), mul_zero]
    · intro h; exact absurd (mem_range.mpr hi) h
  · have hmod : ∀ x, x < 2 ^ W % L → (L * (2 ^ W / L) + x) % L = x := fun x hx => by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (hx.trans (Nat.mod_lt _ hL))
    by_cases hir : i < 2 ^ W % L
    · rw [ite_eq_left hir, Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; exact hmod i hir),
          Pi.one_apply, mul_one]
      · intro x hx hne
        rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq]; rw [hmod x (mem_range.mp hx)]; exact hne), mul_zero]
      · intro h; exact absurd (mem_range.mpr hir) h
    · rw [ite_eq_right hir]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := mem_range.mp hx
      rw [Set.indicator_of_notMem (by
        simp only [Set.mem_ofPred_eq]; rw [hmod x hx']; omega), mul_zero]

/-- **The precision index in closed form**: with `ρ = mₚ/(1 + mₚ)` and `2^W = L c + r`,

  `P(i) = ρ^i ((1 − ρ^(L c))/(1 − ρ^L) + [i < r] ρ^(L c)) / ((1 + mₚ)(1 − ρ^(2^W)))`. -/
theorem precIndexProb_eq (W : ℕ) (mₚ : ℝ≥0) {L i : ℕ} (hL : 0 < L) (hi : i < L) :
    precIndexProb W mₚ L i
      = ratio mₚ ^ i * ((1 - ratio mₚ ^ (L * (2 ^ W / L))) / (1 - ratio mₚ ^ L)
          + if i < 2 ^ W % L then ratio mₚ ^ (L * (2 ^ W / L)) else 0)
        / ((1 + (mₚ : ℝ)) * (1 - ratio mₚ ^ 2 ^ W)) := by
  have hρ0 := ratio_nonneg mₚ
  have hρ1 := ratio_lt_one mₚ
  have hρL : ratio mₚ ^ L ≠ 1 := (pow_lt_one₀ hρ0 hρ1 hL.ne').ne
  have hρL' : 1 - ratio mₚ ^ L ≠ 0 := sub_ne_zero.mpr hρL.symm
  have ht : ∀ j, truncProb 0 (2 ^ W) mₚ j
      = ratio mₚ ^ j / ((1 + (mₚ : ℝ)) * (1 - ratio mₚ ^ 2 ^ W)) := by
    intro j
    simp [truncProb, wrapRatio, GeometricSignedRange.rangeOffset_zero]
  rw [precIndexProb_eq_blocks W mₚ hL hi]
  simp only [ht]
  rw [← Finset.sum_div,
    Finset.sum_congr rfl fun k _ => show ratio mₚ ^ (L * k + i)
      = ratio mₚ ^ i * (ratio mₚ ^ L) ^ k by rw [pow_add, pow_mul]; ring,
    ← Finset.mul_sum, geom_sum_eq hρL, ← pow_mul]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-! ### Sci-exponents and precisions of bit patterns -/

namespace FloatFormat

variable (F : FloatFormat)

/-- The sci-exponent of the positive float with bit pattern `k`. -/
def patternSciExp (k : ℕ) : ℤ := F.minExp + Nat.log 2 (F.magUnits k)

/-- The precision of the positive float with bit pattern `k`: the bit length of the odd part of
its value in units of the least float. -/
def patternPrecision (k : ℕ) : ℕ :=
  Nat.log 2 (F.magUnits k) + 1 - padicValNat 2 (F.magUnits k)

theorem patternSciExp_mono {k k' : ℕ} (h : k ≤ k') : F.patternSciExp k ≤ F.patternSciExp k' := by
  unfold patternSciExp
  have := Nat.log_mono_right (b := 2) (F.magUnits_strictMono.monotone h)
  omega

/-- A float is at most twice the float before it. -/
theorem magUnits_succ_le (k : ℕ) (hk : 1 ≤ k) : F.magUnits (k + 1) ≤ 2 * F.magUnits k := by
  obtain ⟨e, f, hf, rfl⟩ : ∃ e f, f < F.radix ∧ k = F.radix * e + f :=
    ⟨k / F.radix, k % F.radix, Nat.mod_lt _ F.radix_pos, (Nat.div_add_mod k F.radix).symm⟩
  rw [F.magUnits_mk e hf]
  by_cases hf1 : f + 1 < F.radix
  · rw [add_assoc, F.magUnits_mk e hf1]
    rcases e with _ | e
    · simp only [↓reduceIte]
      have : 1 ≤ f := by simpa using hk
      omega
    · rw [ite_eq_right (Nat.succ_ne_zero e), ite_eq_right (Nat.succ_ne_zero e), ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  · have hfe : f + 1 = F.radix := by omega
    rw [show F.radix * e + f + 1 = F.radix * (e + 1) + 0 by
        rw [mul_add, mul_one, add_assoc, hfe, add_zero],
      F.magUnits_mk (e + 1) F.radix_pos, ite_eq_right (Nat.succ_ne_zero e),
      Nat.add_sub_cancel, add_zero]
    rcases e with _ | e
    · simp only [↓reduceIte, pow_zero, mul_one]
      have : 1 ≤ f := by simpa using hk
      omega
    · rw [ite_eq_right (Nat.succ_ne_zero e), Nat.add_sub_cancel, pow_succ]
      calc F.radix * (2 ^ e * 2) ≤ (F.radix + f) * (2 ^ e * 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((F.radix + f) * 2 ^ e) := by ring

theorem patternSciExp_succ_le (k : ℕ) (hk : 1 ≤ k) :
    F.patternSciExp (k + 1) ≤ F.patternSciExp k + 1 := by
  unfold patternSciExp
  have hpos : F.magUnits k ≠ 0 := fun h => by
    have := (F.magUnits_eq_zero_iff k).mp h; omega
  have h1 := Nat.log_mono_right (b := 2) (F.magUnits_succ_le k hk)
  rw [mul_comm, Nat.log_mul_base (by norm_num) hpos] at h1
  omega

/-- Every sci-exponent between those of `kₐ` and `k_b` occurs in between. -/
theorem exists_patternSciExp {ka kb : ℕ} (hka : 1 ≤ ka) (hab : ka ≤ kb) {s : ℤ}
    (h1 : F.patternSciExp ka ≤ s) (h2 : s ≤ F.patternSciExp kb) :
    ∃ k, ka ≤ k ∧ k ≤ kb ∧ F.patternSciExp k = s := by
  induction kb, hab using Nat.le_induction with
  | base => exact ⟨ka, le_rfl, le_rfl, le_antisymm h1 h2⟩
  | succ kb hab ih =>
    by_cases hs : s ≤ F.patternSciExp kb
    · obtain ⟨k, hk1, hk2, hk3⟩ := ih hs
      exact ⟨k, hk1, by omega, hk3⟩
    · have := F.patternSciExp_succ_le kb (by omega)
      exact ⟨kb + 1, by omega, le_rfl, by omega⟩

theorem image_patternSciExp {ka kb : ℕ} (hka : 1 ≤ ka) (hab : ka ≤ kb) :
    (Finset.Icc ka kb).image F.patternSciExp
      = Finset.Ico (F.patternSciExp ka) (F.patternSciExp kb + 1) := by
  ext s
  rw [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have := F.patternSciExp_mono hk.1
    have := F.patternSciExp_mono hk.2
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := F.exists_patternSciExp hka hab h1 (by omega)
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hk3⟩

end FloatFormat

/-! ### The positive finite range -/

/-- The sci-exponent distribution of the range of bit patterns `[kₐ, k_b]`. -/
noncomputable def specialRangeExpLaw (F : FloatFormat) (mₑ : ℝ≥0) (ka kb : ℕ) : Measure ℤ :=
  geometricSignedRange (F.patternSciExp ka) (F.patternSciExp kb + 1) mₑ

/-- Malachite's `special_random_positive_finite_float_inclusive_range(a, b, mₑ, mₚ)`, on the bit
patterns `kₐ ≤ k_b` of `a` and `b`. -/
noncomputable def specialPositiveFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0)
    (ka kb : ℕ) : Measure ℕ :=
  threeStage (Finset.Icc ka kb) F.patternSciExp F.patternPrecision
    (fun s => (specialRangeExpLaw F mₑ ka kb).real {s}) (precIndexProb W mₚ)

namespace SpecialPositiveFloatRange

variable (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {ka kb : ℕ}

theorem weight_nonneg (φ : ℕ) :
    0 ≤ stageWeight (Finset.Icc ka kb) F.patternSciExp F.patternPrecision
      (fun s => (specialRangeExpLaw F mₑ ka kb).real {s}) (precIndexProb W mₚ) φ :=
  div_nonneg (mul_nonneg measureReal_nonneg (precIndexProb_nonneg _ _ _ _)) (Nat.cast_nonneg _)

instance : IsFiniteMeasure (specialPositiveFloatRange F W mₑ mₚ ka kb) := by
  unfold specialPositiveFloatRange threeStage; infer_instance

/-- **The sci-exponent** has exactly the truncated geometric distribution on the sci-exponents
of the range. -/
theorem integral_exponent (hka : 1 ≤ ka) (hab : ka ≤ kb) (g : ℤ → ℝ) :
    ∫ k, g (F.patternSciExp k) ∂(specialPositiveFloatRange F W mₑ mₚ ka kb)
      = ∫ s, g s ∂(specialRangeExpLaw F mₑ ka kb) := by
  have hlt : F.patternSciExp ka < F.patternSciExp kb + 1 := by
    have := F.patternSciExp_mono hab; omega
  unfold specialPositiveFloatRange
  rw [ThreeStage.integral_exponent _ _ _ _ _ (fun φ _ => weight_nonneg F W mₑ mₚ φ)
      (fun L hL => sum_precIndexProb W mₚ hL), F.image_patternSciExp hka hab]
  unfold specialRangeExpLaw
  rw [GeometricSignedRange.integral_eq_sum hlt]

theorem isProbabilityMeasure (hka : 1 ≤ ka) (hab : ka ≤ kb) :
    IsProbabilityMeasure (specialPositiveFloatRange F W mₑ mₚ ka kb) := by
  have hlt : F.patternSciExp ka < F.patternSciExp kb + 1 := by
    have := F.patternSciExp_mono hab; omega
  have := GeometricSignedRange.isProbabilityMeasure_of_lt (m := mₑ) hlt
  have h := integral_exponent F W mₑ mₚ hka hab fun _ => 1
  unfold specialRangeExpLaw at h
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  constructor
  rw [← ofReal_measureReal, h, ENNReal.ofReal_one]

/-- **The probability of a float**: `P(s) · π(L, rank) / N`, with `s` its sci-exponent, `L` the
number of precisions that occur at that sci-exponent in the range, `rank` the rank of its
precision among them, and `N` the number of floats of the range with its sci-exponent and
precision. -/
theorem real_singleton {k : ℕ} (hk : k ∈ Finset.Icc ka kb) :
    (specialPositiveFloatRange F W mₑ mₚ ka kb).real {k}
      = stageWeight (Finset.Icc ka kb) F.patternSciExp F.patternPrecision
          (fun s => (specialRangeExpLaw F mₑ ka kb).real {s}) (precIndexProb W mₚ) k :=
  ThreeStage.real_singleton _ _ _ _ _ (fun φ _ => weight_nonneg F W mₑ mₚ φ) hk

end SpecialPositiveFloatRange

/-! ### Finite signed ranges, and special values -/

/-- Malachite's `special_random_finite_float_inclusive_range`, on ordered representations
`α ≤ β` of nonzero finite floats: positive floats, the negation of positive floats, or a fair
sign followed by a positive float of `(0, b]` or the negation of one of `(0, −a]`. -/
noncomputable def specialFiniteFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) (α β : ℤ) :
    Measure ℤ :=
  if (F.zeroExp : ℤ) + 2 ≤ α then
    (specialPositiveFloatRange F W mₑ mₚ (α - F.zeroExp - 1).toNat (β - F.zeroExp - 1).toNat).map
      F.posOrd
  else if β ≤ (F.zeroExp : ℤ) - 1 then
    (specialPositiveFloatRange F W mₑ mₚ (F.zeroExp - β).toNat (F.zeroExp - α).toNat).map
      F.negOrd
  else
    (2⁻¹ : ℝ≥0∞) • (specialPositiveFloatRange F W mₑ mₚ 1 (β - F.zeroExp - 1).toNat).map F.posOrd
      + (2⁻¹ : ℝ≥0∞) • (specialPositiveFloatRange F W mₑ mₚ 1 (F.zeroExp - α).toNat).map F.negOrd

/-- The special values of the range: the infinities and the zeros that lie in it. -/
def specialRangeSpecials (F : FloatFormat) (α β : ℤ) : Finset ℤ :=
  ({0, (F.largestOrd : ℤ), (F.zeroExp : ℤ), (F.zeroExp : ℤ) + 1} : Finset ℤ).filter
    fun n => α ≤ n ∧ n ≤ β

/-- The least nonzero finite float of the range. -/
def specialRangeLo (F : FloatFormat) (α : ℤ) : ℤ :=
  if α = 0 then 1
  else if α = F.zeroExp ∨ α = (F.zeroExp : ℤ) + 1 then (F.zeroExp : ℤ) + 2 else α

/-- The greatest nonzero finite float of the range. -/
def specialRangeHi (F : FloatFormat) (β : ℤ) : ℤ :=
  if β = F.largestOrd then (F.largestOrd : ℤ) - 1
  else if β = F.zeroExp ∨ β = (F.zeroExp : ℤ) + 1 then (F.zeroExp : ℤ) - 1 else β

/-- Malachite's `special_random_primitive_float_inclusive_range(a, b, mₑ, mₚ, q)`, on the ordered
representations `α ≤ β` of `a` and `b`. If the range has no nonzero finite float, one of its
special values (zeros and infinities), uniformly. Otherwise a nonzero finite float of the range
— and, if the range has special values, with probability `q` one of them instead. -/
noncomputable def specialFloatInclusiveRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) (q : ℝ)
    (α β : ℤ) : Measure ℤ :=
  if α = F.largestOrd ∨ β = 0 ∨ ((F.zeroExp : ℤ) ≤ α ∧ β ≤ (F.zeroExp : ℤ) + 1) then
    Measure.uniformOfFinset (specialRangeSpecials F α β)
  else if specialRangeSpecials F α β = ∅ then
    specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α) (specialRangeHi F β)
  else
    withSpecials (specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α) (specialRangeHi F β)) q
      (specialRangeSpecials F α β)

/-- Malachite's `special_random_primitive_float_range`: the floats of `[a, b)`. -/
noncomputable def specialFloatRange (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) (q : ℝ)
    (α β : ℤ) : Measure ℤ :=
  specialFloatInclusiveRange F W mₑ mₚ q α (β - 1)

theorem isProbabilityMeasure_uniformOfFinset {T : Finset ℤ} (hT : T.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset T) := by
  classical
  have hc : (#T : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self hc]

namespace SpecialFiniteFloatRange

variable (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {α β : ℤ}

theorem isProbabilityMeasure (hab : α ≤ β)
    (hα0 : α ≠ F.zeroExp ∧ α ≠ (F.zeroExp : ℤ) + 1)
    (hβ0 : β ≠ F.zeroExp ∧ β ≠ (F.zeroExp : ℤ) + 1) :
    IsProbabilityMeasure (specialFiniteFloatRange F W mₑ mₚ α β) := by
  have hmap : ∀ (ka kb : ℕ) (f : ℕ → ℤ), 1 ≤ ka → ka ≤ kb →
      IsProbabilityMeasure ((specialPositiveFloatRange F W mₑ mₚ ka kb).map f) :=
    fun ka kb f h1 h2 =>
      have := SpecialPositiveFloatRange.isProbabilityMeasure F W mₑ mₚ h1 h2
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this
  unfold specialFiniteFloatRange
  by_cases h1 : (F.zeroExp : ℤ) + 2 ≤ α
  · rw [ite_eq_left h1]
    exact hmap _ _ _ (by omega) (by omega)
  · rw [ite_eq_right h1]
    by_cases h2 : β ≤ (F.zeroExp : ℤ) - 1
    · rw [ite_eq_left h2]
      exact hmap _ _ _ (by omega) (by omega)
    · rw [ite_eq_right h2]
      have ha := hmap 1 (β - F.zeroExp - 1).toNat F.posOrd le_rfl (by omega)
      have hb := hmap 1 (F.zeroExp - α).toNat F.negOrd le_rfl (by omega)
      constructor
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      exact ENNReal.inv_two_add_inv_two

end SpecialFiniteFloatRange

namespace SpecialFloatInclusiveRange

variable (F : FloatFormat) (W : ℕ) (mₑ mₚ : ℝ≥0) {q : ℝ} {α β : ℤ}

/-- **A probability distribution**, in every case. -/
theorem isProbabilityMeasure (hZ : 2 ≤ F.zeroExp) (hα : 0 ≤ α) (hab : α ≤ β)
    (hβ : β ≤ F.largestOrd) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (specialFloatInclusiveRange F W mₑ mₚ q α β) := by
  have hL : (F.largestOrd : ℤ) = 2 * F.zeroExp + 1 := by
    unfold FloatFormat.largestOrd; push_cast; ring
  unfold specialFloatInclusiveRange
  by_cases h1 : α = F.largestOrd ∨ β = 0 ∨ ((F.zeroExp : ℤ) ≤ α ∧ β ≤ (F.zeroExp : ℤ) + 1)
  · rw [ite_eq_left h1]
    refine isProbabilityMeasure_uniformOfFinset ⟨α, ?_⟩
    simp only [specialRangeSpecials, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [ite_eq_right h1]
    have hfin : IsProbabilityMeasure (specialFiniteFloatRange F W mₑ mₚ (specialRangeLo F α)
        (specialRangeHi F β)) := by
      apply SpecialFiniteFloatRange.isProbabilityMeasure <;>
        (simp only [specialRangeLo, specialRangeHi]; split_ifs <;> omega)
    by_cases h2 : specialRangeSpecials F α β = ∅
    · rw [ite_eq_left h2]; exact hfin
    · rw [ite_eq_right h2]
      exact WithSpecials.isProbabilityMeasure hq0 hq1 (Finset.nonempty_iff_ne_empty.mpr h2)

end SpecialFloatInclusiveRange

end Azurite.Probability
