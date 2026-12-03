/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The characters of the Fermat curve

`docs/schneider_beta_plan.md`, F4.  The Fermat curve `u^N + v^N = 1` is `N²` sheets over the
`x`-plane (`x = u^N`), indexed by `G = (ℤ/N)²`; the differential
`ω_{rs} = x^{r/N−1}(1−x)^{s/N−1}dx` is multiplied on the sheet `(i, j)` by
`χ_{rs}(i, j) = ζ^{ir+js}`.

* `Idx N`: the pairs `(r, s)` with `r, s ≥ 1`, `r + s < N` (differentials of the first kind).
* `psi`, `chi`; `sum_psi`: `Σ_{(i,j)} ψ(αi + βj) = N²·[α = β = 0]`, and the orthogonality
  relations for `χ_k` used for Riemann's relations.
-/

namespace Azurite.Fermat

open Complex

/-- The group of sheets. -/
abbrev Grp (N : ℕ) : Type := ZMod N × ZMod N

/-- The index set of the differentials of the first kind. -/
abbrev Idx (N : ℕ) : Type :=
  {x : ZMod N × ZMod N // 0 < x.1.val ∧ 0 < x.2.val ∧ x.1.val + x.2.val < N}

variable {N : ℕ} [NeZero N]

/-- `ψ(t) = exp(2πi·t/N)`. -/
noncomputable def psi (t : ZMod N) : ℂ := ZMod.stdAddChar t

theorem psi_add (s t : ZMod N) : psi (s + t) = psi s * psi t :=
  AddChar.map_add_eq_mul _ s t

theorem psi_zero : psi (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

theorem psi_neg (t : ZMod N) : psi (-t) = (starRingEnd ℂ) (psi t) :=
  AddChar.map_neg_eq_conj _ t

theorem psi_neg_mul (t : ZMod N) : psi (-t) * psi t = 1 := by
  rw [← psi_add, neg_add_cancel, psi_zero]

theorem psi_ne_zero (t : ZMod N) : psi t ≠ 0 := fun h => by
  have := psi_neg_mul t
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem psi_eq (t : ZMod N) : psi t = cexp (2 * Real.pi * I * ((t.val : ℝ) / N)) := by
  rw [psi, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

theorem psi_sub (s t : ZMod N) : psi (s - t) = psi s * (starRingEnd ℂ) (psi t) := by
  rw [sub_eq_add_neg, psi_add, psi_neg]

/-- `Σ_i ψ(α·i) = N·[α = 0]`. -/
theorem sum_psi_mul (α : ZMod N) : ∑ i : ZMod N, psi (α * i) = if α = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod N) (R' := ℂ) α (ZMod.isPrimitive_stdAddChar N)
  simp only [ZMod.card] at h
  have h' : ∑ i : ZMod N, psi (α * i) = ∑ x : ZMod N, ZMod.stdAddChar (x * α) :=
    Finset.sum_congr rfl fun i _ => by rw [psi, mul_comm]
  rw [h', h]
  split_ifs <;> simp

/-- `Σ_{(i,j)} ψ(α·i + β·j) = N²·[α = β = 0]`. -/
theorem sum_psi (α β : ZMod N) :
    ∑ g : Grp N, psi (α * g.1 + β * g.2) = if α = 0 ∧ β = 0 then (N : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [psi_add, ← Finset.mul_sum, ← Finset.sum_mul, sum_psi_mul]
  by_cases hα : α = 0 <;> by_cases hβ : β = 0 <;> simp [hα, hβ, sq]

/-- The character of the differential `k` on the group of sheets. -/
noncomputable def chi (k : Idx N) (g : Grp N) : ℂ := psi (k.1.1 * g.1 + k.1.2 * g.2)

theorem chi_zero (k : Idx N) : chi k 0 = 1 := by simp [chi, psi_zero]

theorem chi_add (k : Idx N) (g g' : Grp N) : chi k (g + g') = chi k g * chi k g' := by
  rw [chi, chi, chi, ← psi_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem chi_neg (k : Idx N) (g : Grp N) : chi k (-g) = (starRingEnd ℂ) (chi k g) := by
  rw [chi, chi, ← psi_neg]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem chi_sub (k : Idx N) (g g' : Grp N) :
    chi k (g - g') = chi k g * (starRingEnd ℂ) (chi k g') := by
  rw [sub_eq_add_neg, chi_add, chi_neg]

omit [NeZero N] in
theorem fst_ne_zero (k : Idx N) : k.1.1 ≠ 0 := fun h => by
  have := k.2.1
  rw [h, ZMod.val_zero] at this
  exact lt_irrefl _ this

omit [NeZero N] in
theorem snd_ne_zero (k : Idx N) : k.1.2 ≠ 0 := fun h => by
  have := k.2.2.1
  rw [h, ZMod.val_zero] at this
  exact lt_irrefl _ this

/-- Two indices never add up to zero. -/
theorem not_add_eq_zero (k l : Idx N) : ¬(k.1.1 + l.1.1 = 0 ∧ k.1.2 + l.1.2 = 0) := by
  rintro ⟨h1, h2⟩
  have e1 := congrArg ZMod.val h1
  have e2 := congrArg ZMod.val h2
  rw [ZMod.val_add, ZMod.val_zero] at e1 e2
  have hk := k.2
  have hl := l.2
  have d1 := Nat.dvd_of_mod_eq_zero e1
  have d2 := Nat.dvd_of_mod_eq_zero e2
  have b1 : k.1.1.val + l.1.1.val = N := by
    obtain ⟨c, hc⟩ := d1
    have : c = 1 := by
      have h3 : 0 < N * c := by omega
      have h4 : N * c < N * 2 := by omega
      have h5 : 0 < c := Nat.pos_of_mul_pos_left h3
      have h6 : c < 2 := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
      omega
    rw [hc, this, mul_one]
  have b2 : k.1.2.val + l.1.2.val = N := by
    obtain ⟨c, hc⟩ := d2
    have : c = 1 := by
      have h3 : 0 < N * c := by omega
      have h4 : N * c < N * 2 := by omega
      have h5 : 0 < c := Nat.pos_of_mul_pos_left h3
      have h6 : c < 2 := lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
      omega
    rw [hc, this, mul_one]
  omega

/-- `Σ_g χ_k(g)χ_l(g) = 0`. -/
theorem sum_chi_mul_chi (k l : Idx N) : ∑ g : Grp N, chi k g * chi l g = 0 := by
  have h : ∀ g : Grp N, chi k g * chi l g
      = psi ((k.1.1 + l.1.1) * g.1 + (k.1.2 + l.1.2) * g.2) := fun g => by
    rw [chi, chi, ← psi_add]
    congr 1
    ring
  simp only [h, sum_psi, not_add_eq_zero k l, ↓reduceIte]

/-- `Σ_g conj(χ_k(g))·χ_l(g) = N²·[k = l]`. -/
theorem sum_conj_chi_mul_chi [DecidableEq (Idx N)] (k l : Idx N) :
    ∑ g : Grp N, (starRingEnd ℂ) (chi k g) * chi l g = if k = l then (N : ℂ) ^ 2 else 0 := by
  have h : ∀ g : Grp N, (starRingEnd ℂ) (chi k g) * chi l g
      = psi ((l.1.1 - k.1.1) * g.1 + (l.1.2 - k.1.2) * g.2) := fun g => by
    rw [chi, chi, ← psi_neg, ← psi_add]
    congr 1
    ring
  simp only [h, sum_psi]
  have : (l.1.1 - k.1.1 = 0 ∧ l.1.2 - k.1.2 = 0) ↔ k = l := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
    · rintro rfl
      simp
  simp only [this]

/-- `Σ_g χ_k(0, j)·χ_l(i, j) = 0`. -/
theorem sum_chi_snd_mul_chi (k l : Idx N) : ∑ g : Grp N, chi k (0, g.2) * chi l g = 0 := by
  have h : ∀ g : Grp N, chi k (0, g.2) * chi l g
      = psi (l.1.1 * g.1 + (k.1.2 + l.1.2) * g.2) := fun g => by
    rw [chi, chi, ← psi_add]
    congr 1
    ring
  simp only [h, sum_psi, fst_ne_zero l, false_and, ↓reduceIte]

/-- `Σ_g conj(χ_k(0, j))·χ_l(i, j) = 0`. -/
theorem sum_conj_chi_snd_mul_chi (k l : Idx N) :
    ∑ g : Grp N, (starRingEnd ℂ) (chi k (0, g.2)) * chi l g = 0 := by
  have h : ∀ g : Grp N, (starRingEnd ℂ) (chi k (0, g.2)) * chi l g
      = psi (l.1.1 * g.1 + (l.1.2 - k.1.2) * g.2) := fun g => by
    rw [chi, chi, ← psi_neg, ← psi_add]
    congr 1
    ring
  simp only [h, sum_psi, fst_ne_zero l, false_and, ↓reduceIte]

end Azurite.Fermat
