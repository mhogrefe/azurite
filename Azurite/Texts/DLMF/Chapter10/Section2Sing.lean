/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section2
public import Azurite.Texts.DLMF.Chapter2.Section7Rank

@[expose] public section

/-!
# DLMF §10.2(i): the singularities of Bessel's equation

In the form `w″ + (1/z) w′ + (1 − ν²/z²) w = 0` of 10.2.1 (§2.7(i)):

* `z = 0` is a regular singularity (`dlmf_10_2_1_regular`) with indices `±ν`: in the notation of
  2.7.2, `f₀ = 1`, `g₀ = −ν²`, `g₂ = 1`, and the indicial polynomial is `(α − ν)(α + ν)`
  (`dlmf_10_2_1_indices`);
* `z = ∞` is an irregular singularity of rank `1` (`dlmf_10_2_1_infinity`): 2.7.7 holds with
  `f(z) = z⁻¹`, `g(z) = 1 − ν² z⁻²` (`g₀ = 1 ≠ 0`).
-/

open Complex Filter Topology Set Metric

namespace Azurite.DLMF

/-- Finitely many nonzero coefficients: infinite radius. -/
theorem hasRadiusGE_of_finite {a : ℕ → ℂ} (S : Finset ℕ) (h : ∀ s ∉ S, a s = 0) (R : ℝ) :
    HasRadiusGE a R := by
  intro ρ hρ _
  refine ⟨∑ s ∈ S, ‖a s‖ * ρ ^ s, fun s => ?_⟩
  by_cases hs : s ∈ S
  · exact Finset.single_le_sum (f := fun s => ‖a s‖ * ρ ^ s) (fun _ _ => by positivity) hs
  · rw [h s hs, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity

/-- **DLMF §10.2(i)**: `z = 0` is a regular singularity of 10.2.1. -/
theorem dlmf_10_2_1_regular (ν : ℂ) :
    IsRegularSingularity (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) 0 := by
  refine ⟨fun h => ?_, ⟨fun _ => 1, analyticAt_const, ?_⟩, fun z => z ^ 2 - ν ^ 2, by fun_prop, ?_⟩
  · have ht : Tendsto (fun z : ℂ => z * (1 / z)) (𝓝[≠] 0) (𝓝 (0 * (1 / 0))) :=
      (continuousAt_id.mul h.1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z : ℂ => z * (1 / z)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => by
        field_simp)
    have := tendsto_nhds_unique ht h1
    norm_num at this
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp; ring
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp; ring

/-- **DLMF §10.2(i)**: at `z = 0` the indices are `±ν`: 10.2.1 has the form 2.7.2 with
`∑ fₛ zˢ = 1`, `∑ gₛ zˢ = z² − ν²`, and indicial polynomial `α(α − 1) + α − ν² = (α − ν)(α + ν)`. -/
theorem dlmf_10_2_1_indices (ν : ℂ) :
    ∃ fc gc : ℕ → ℂ, FrobeniusData (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) 0 1 fc gc ∧
      ∀ α, indicial fc gc α = (α - ν) * (α + ν) := by
  set fc : ℕ → ℂ := fun s => if s = 0 then 1 else 0
  set gc : ℕ → ℂ := fun s => if s = 0 then -ν ^ 2 else if s = 2 then 1 else 0
  have hf : ∀ z : ℂ, ∀ s ∉ ({0} : Finset ℕ), fc s * (z - 0) ^ s = 0 := fun z s hs => by
    simp only [Finset.mem_singleton] at hs; simp [fc, hs]
  have hg : ∀ z : ℂ, ∀ s ∉ ({0, 2} : Finset ℕ), gc s * (z - 0) ^ s = 0 := fun z s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; simp [gc, hs.1, hs.2]
  refine ⟨fc, gc, ⟨one_pos, fun z _ => ?_, fun z _ => ?_, fun z _ hz => ?_, fun z _ hz => ?_⟩,
    fun α => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun s hs => by rw [hf z s hs, norm_zero]
  · exact summable_of_ne_finset_zero (s := {0, 2}) fun s hs => by rw [hg z s hs, norm_zero]
  · rw [tsum_eq_sum (s := {0}) (hf z)]
    simp [fc]
  · rw [tsum_eq_sum (s := {0, 2}) (hg z), Finset.sum_pair (by norm_num)]
    simp only [gc, sub_zero, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero, one_mul]
    field_simp
    ring
  · simp only [indicial, fc, gc, ↓reduceIte]; ring

/-- **DLMF §10.2(i)**: `z = ∞` is an irregular singularity of rank `1` of 10.2.1. -/
theorem dlmf_10_2_1_infinity (ν : ℂ) :
    HasRank (infinityF fun z => 1 / z) (infinityG fun z => 1 - ν ^ 2 / z ^ 2) 0 1 ∧
      IsIrregularSingularity (infinityF fun z => 1 / z)
        (infinityG fun z => 1 - ν ^ 2 / z ^ 2) 0 := by
  set fc : ℕ → ℂ := fun s => if s = 1 then 1 else 0
  set gc : ℕ → ℂ := fun s => if s = 0 then 1 else if s = 2 then -ν ^ 2 else 0
  have hf : ∀ s ∉ ({1} : Finset ℕ), fc s = 0 := fun s hs => by
    simp only [Finset.mem_singleton] at hs; simp [fc, hs]
  have hg : ∀ s ∉ ({0, 2} : Finset ℕ), gc s = 0 := fun s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; simp [gc, hs.1, hs.2]
  have D : RankOneData (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) 1 fc gc := by
    refine ⟨one_pos, hasRadiusGE_of_finite _ hf _, hasRadiusGE_of_finite _ hg _,
      fun z _ => ?_, fun z _ => ?_⟩
    · rw [powerSeriesSum, tsum_eq_sum (s := {1}) fun s hs => by rw [hf s hs, zero_mul]]
      simp [fc]
    · rw [powerSeriesSum, tsum_eq_sum (s := {0, 2}) fun s hs => by rw [hg s hs, zero_mul],
        Finset.sum_pair (by norm_num)]
      simp only [gc, sub_zero, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero]
      field_simp
      ring
  have h : fc 0 ≠ 0 ∨ gc 0 ≠ 0 ∨ gc 1 ≠ 0 := Or.inr (Or.inl (by simp [gc]))
  exact ⟨D.hasRank_one_iff.mpr h, D.isIrregularSingularity h⟩

end Azurite.DLMF
