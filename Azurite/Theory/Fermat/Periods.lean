/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Values
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# A basis of periods

`docs/schneider_beta_plan.md`, F7.6.

* `sum_chi`: `Σ_g χ_k(g) = 0`, hence `Σ_g dU g φ = 0`: the sum of a differential of the first
  kind over the sheets vanishes.
* `beta_ne_zero`, `lam_apply_ne_zero`: the coordinates of the periods `lam g` do not vanish.
* **`exists_period_basis`**: there are `g_l` (`l : Idx N`) such that the periods `lam (g_l)` form
  a basis of `ℂ^p` (orthogonality of the characters).
* `isAlgebraic_lam`: if `B(a, b) = Bc k` is algebraic, so is the `k`-th coordinate of every
  period.
-/

namespace Azurite.Fermat

open Complex Set Module
open scoped Real

variable {N : ℕ} [NeZero N]

theorem sum_chi (k : Idx N) : ∑ g : Grp N, chi k g = 0 := by
  have h := sum_psi k.1.1 k.1.2
  simpa [chi, fst_ne_zero k] using h

theorem sum_dU (φ : ℂ) : ∑ g : Grp N, dU g φ = 0 := by
  funext k
  simp only [Finset.sum_apply, dU, Pi.zero_apply]
  rw [← Finset.sum_mul, sum_chi, zero_mul]

theorem psi_ne_one {t : ZMod N} (ht : t ≠ 0) : psi t ≠ 1 := by
  intro h
  apply ht
  have h1 : (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (0 : ZMod N) := by
    rw [AddChar.map_zero_eq_one]
    exact h
  exact ZMod.injective_stdAddChar h1

theorem chi_ne_zero (k : Idx N) (g : Grp N) : chi k g ≠ 0 := psi_ne_zero _

theorem beta_ne_zero (k : Idx N) : (PD N).beta k ≠ 0 := by
  unfold PeriodData.beta
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact sub_ne_zero.mpr (Ne.symm (psi_ne_one (fst_ne_zero k)))
  · exact sub_ne_zero.mpr (Ne.symm (psi_ne_one (snd_ne_zero k)))
  · exact_mod_cast ((PD N).hB k).ne'

theorem lam_apply_ne_zero (g : Grp N) (k : Idx N) : (PD N).lam g k ≠ 0 :=
  mul_ne_zero (chi_ne_zero k g) (beta_ne_zero k)

theorem isAlgebraic_psi (t : ZMod N) : IsAlgebraic ℚ (psi t) := by
  refine IsAlgebraic.of_pow (n := N) (Nat.pos_of_ne_zero (NeZero.ne N)) ?_
  rw [psi_pow]
  exact isAlgebraic_one

theorem isAlgebraic_lam {k : Idx N} (hk : IsAlgebraic ℚ ((Bc k : ℝ) : ℂ)) (g : Grp N) :
    IsAlgebraic ℚ ((PD N).lam g k) := by
  have hmem : ∀ {x : ℂ}, x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  rw [← hmem]
  unfold PeriodData.lam PeriodData.beta
  exact mul_mem (hmem.mpr (isAlgebraic_chi k g)) (mul_mem (mul_mem
    (sub_mem (one_mem _) (hmem.mpr (isAlgebraic_psi _)))
    (sub_mem (one_mem _) (hmem.mpr (isAlgebraic_psi _)))) (hmem.mpr hk))

theorem span_lam : Submodule.span ℂ (Set.range (PD N).lam) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have hsingle : ∀ k : Idx N, (Pi.single k 1 : Idx N → ℂ)
      ∈ Submodule.span ℂ (Set.range (PD N).lam) := by
    intro k
    have h : (Pi.single k 1 : Idx N → ℂ) = ∑ g : Grp N,
        ((starRingEnd ℂ) (chi k g) / ((N : ℂ) ^ 2 * (PD N).beta k)) • (PD N).lam g := by
      funext l
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hb := beta_ne_zero k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PeriodData.lam]
      have h1 : ∀ g : Grp N, (starRingEnd ℂ) (chi k g) / ((N : ℂ) ^ 2 * (PD N).beta k)
          * (chi l g * (PD N).beta l)
          = ((PD N).beta l / ((N : ℂ) ^ 2 * (PD N).beta k))
            * ((starRingEnd ℂ) (chi k g) * chi l g) := fun g => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, sum_conj_chi_mul_chi, Pi.single_apply]
      by_cases hkl : l = k
      · subst hkl
        simp only [↓reduceIte]
        field_simp
      · simp [hkl, Ne.symm hkl]
    rw [h]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hv : v = ∑ k, v k • (Pi.single k 1 : Idx N → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hsingle k)

/-- **A basis of periods.** -/
theorem exists_period_basis :
    ∃ (g : Idx N → Grp N) (cf : Idx N → Idx N → ℂ),
      ∀ k, (Pi.single k 1 : Idx N → ℂ) = ∑ l, cf k l • (PD N).lam (g l) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range (PD N).lam)
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : b → Idx N → ℂ)) := by
    rw [Subtype.range_coe, hspan, span_lam]
  let B : Basis b ℂ (Idx N → ℂ) := Basis.mk hli htop
  have hB : ∀ x : b, B x = (x : Idx N → ℂ) := fun x => by
    rw [Basis.coe_mk]
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card (Idx N) = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let eb : Idx N ≃ b := Fintype.equivOfCardEq hcard
  have hg : ∀ l : Idx N, ∃ g : Grp N, (PD N).lam g = (eb l : Idx N → ℂ) := fun l => hbs (eb l).2
  choose g hg using hg
  refine ⟨g, fun k l => B.repr (Pi.single k 1) (eb l), fun k => ?_⟩
  have h := B.sum_repr (Pi.single k 1 : Idx N → ℂ)
  rw [← Equiv.sum_comp eb] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB, hg]

end Azurite.Fermat
