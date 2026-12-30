/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MumfordTate/Laurent/Basic.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Azurite.Theory.Schanuel.MumfordTate.Laurent.Basic

set_option linter.all false -- as in the upstream build

/-!
# Laurent series basics

* `HasOrder x n`: order **at least** `n` (`n : ℤ`).
* `mapHom`: coefficient ring hom.
* `expand`: substitute `X ↦ X^e`.
* `rescale`: substitute `X ↦ u * X`.

All based directly on Mathlib `LaurentSeries` (abbreviation `HahnSeries ℤ`).
`R⸨X⸩` notation. `HahnSeries.single i a` for monomials (annotate exponent or
result type if ambiguous); `HahnSeries.C` for constants; `HahnSeries.ofPowerSeries ℤ R`
also written coercion.

## Import convention

Please import this module and **open scoped LaurentSeries** everywhere Laurent series
are used. This scope corrects a Mathlib diamond otherwise affecting `Algebra R R⸨X⸩`
(to agree definitionally with scalar action; algebraMap = HahnSeries.C).
As in Mathlib generally, beware instantiating non-canonical algebra structures
(e.g. `Algebra R[X] R` would conflict with the canonical `Algebra R[X] R⸨X⸩`).
Use `algebraMap`, not coercion, from polynomials to Laurent series
(coercion may go through `RatFunc` for field coefficients; not definitionally equal).
-/

@[expose] public section
noncomputable section

namespace LaurentSeries
attribute [scoped instance low] HahnSeries.powerSeriesAlgebra
end LaurentSeries

namespace LaurentSeries

open scoped PowerSeries
open HahnSeries

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

section Algebra
open scoped Polynomial RatFunc

scoped instance [Algebra S R] : IsScalarTower S R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun s => ((ofPowerSeriesAlg ℤ S).commutes s).symm

scoped instance : IsScalarTower R[X] R⟦X⟧ R⸨X⸩ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance [Algebra S K] : IsScalarTower S K⟮X⟯ K⸨X⸩ :=
  .to₁₃₄ S K[X] K⟮X⟯ K⸨X⸩

scoped instance : FaithfulSMul R R⸨X⸩ :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr C_injective

scoped instance (p : ℕ) [CharP R p] : CharP R⸨X⸩ p :=
  charP_of_injective_ringHom (C_injective (R := R)) _

end Algebra

/-! ## Lower bounds on the order -/

variable {x y : R⸨X⸩} {m n : ℤ}

lemma HasOrder.smul {α : Type*} [SMulZeroClass α R]
    (hx : HasOrder x n) (r : α) : HasOrder (r • x) n :=
  le_trans hx (orderTop_le_orderTop_smul ..)

lemma hasOrder_prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {g : ι → ℤ}
    (h : ∀ i ∈ s, HasOrder (f i) (g i)) :
    HasOrder (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (hasOrder_one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

@[simp]
lemma constantCoeff_regularPart (x : R⸨X⸩) :
    PowerSeries.constantCoeff (regularPart x) = x.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularPart, Nat.cast_zero]

@[simp]
lemma regularPart_coe (f : R⟦X⟧) : regularPart (f : R⸨X⸩) = f := by
  ext i; rw [coeff_regularPart, coeff_coe_powerSeries]

lemma hasOrder_single_one_mul_iff :
    HasOrder (single m 1 * x) n ↔ HasOrder x (n-m) := by
  constructor
  · intro h
    have := (hasOrder_single (-m) 1).mul h
    rw [← mul_assoc, single_mul_single, neg_add_cancel, one_mul,
        show single (0:ℤ) (1:R) = 1 from rfl, one_mul] at this
    exact this.mono (by omega)
  · intro h
    exact ((hasOrder_single _ _).mul h).mono (by omega)

lemma isUnit_single_one (m : ℤ) : IsUnit (single m (1:R)) :=
  IsUnit.of_mul_eq_one (single (-m) 1) (by simp)

lemma HasOrder.isUnit (hx : HasOrder x m) (hu : IsUnit (x.coeff m)) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := hx.exists_single_mul_eq
  rw [coeff_single_mul, one_mul, sub_self, ← Nat.cast_zero, coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff] at hu
  exact (isUnit_single_one m).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr hu).map _)

@[simp]
lemma coeff_mkOfBound (a : ℤ → R) (n : ℤ) (h) (i : ℤ) :
    (mkOfBound a n h).coeff i = a i := rfl

lemma hasOrder_mkOfBound (a : ℤ → R) (n : ℤ) (h) :
    HasOrder (mkOfBound a n h) n := hasOrder_iff.mpr h

/-! ## Coefficient maps -/

variable (f : R →+* S)

private lemma hasOrder_map (hx : HasOrder x m) : HasOrder (x.map f) m :=
  hasOrder_iff.mpr fun i hi =>
    show f (x.coeff i) = 0 by rw [hx.coeff_eq_zero hi, map_zero]

/-- Coefficient ring hom. -/
def mapHom (f : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _
  map_one' := by
    ext i
    change f ((1 : R⸨X⸩).coeff i) = _
    simp [coeff_one, apply_ite f]
  map_mul' x y := by
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    ext i
    change f ((x*y).coeff i) = _
    rw [hx.coeff_mul hy, map_sum, (hasOrder_map f hx).coeff_mul (hasOrder_map f hy)]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _

@[simp]
lemma coeff_mapHom (x : R⸨X⸩) (i : ℤ) :
    (mapHom f x).coeff i = f (x.coeff i) := rfl

@[simp]
lemma mapHom_single (i : ℤ) (r : R) :
    mapHom f (single i r) = single i (f r) := by
  ext; rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp

lemma mapHom_C (r : R) : mapHom f (C r) = C (f r) :=
  mapHom_single ..

lemma mapHom_algebraMap (r : R) :
    mapHom f (algebraMap R R⸨X⸩ r) = algebraMap S S⸨X⸩ (f r) :=
  mapHom_C ..

lemma mapHom_coe (g : R⟦X⟧) :
    mapHom f (g : R⸨X⸩) = PowerSeries.map f g := by
  ext; rw [coeff_mapHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split
  · exact map_zero _
  · exact (PowerSeries.coeff_map ..).symm

lemma mapHom_comp (g : S →+* T) (x : R⸨X⸩) :
    mapHom (g.comp f) x = mapHom g (mapHom f x) := rfl

@[simp]
lemma mapHom_id (x : R⸨X⸩) : mapHom (RingHom.id R) x = x := rfl

lemma HasOrder.mapHom (hx : HasOrder x n) : HasOrder (mapHom f x) n :=
  hasOrder_map f hx

variable {f}

lemma mapHom_injective (hf : Function.Injective f) :
    Function.Injective (mapHom f) := by
  intro x y h; ext
  apply hf
  rw [← coeff_mapHom, ← coeff_mapHom, h]

lemma hasOrder_mapHom_iff (hf : Function.Injective f) :
    HasOrder (mapHom f x) n ↔ HasOrder x n := by
  simp [hasOrder_iff, map_eq_zero_iff f hf]

lemma HasOrder.exists_mapHom {y : S⸨X⸩} (hy : HasOrder y n)
    (h : ∀ i, y.coeff i ∈ Set.range f) :
    ∃ x, HasOrder x n ∧ LaurentSeries.mapHom f x = y := by
  choose a ha using h
  refine ⟨mkOfBound (fun i => if i < n then 0 else a i) n (fun _ h => ite_eq_left h),
    hasOrder_mkOfBound .., ?_⟩
  ext i
  rw [coeff_mapHom, coeff_mkOfBound]; split
  · rw [map_zero, hy.coeff_eq_zero ‹_›]
  · exact ha i

lemma mem_range_mapHom {y : S⸨X⸩} :
    y ∈ Set.range (mapHom f) ↔ ∀ i, y.coeff i ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x.coeff i, rfl⟩
  · intro h
    obtain ⟨x, -, hx⟩ := (hasOrder_order y).exists_mapHom h
    exact ⟨x,hx⟩

lemma mapHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) :=
  fun _ => mem_range_mapHom.mpr fun _ => hf _

/-- Algebra hom version of `mapHom`. -/
def mapAlgHom [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) :
    R⸨X⸩ →ₐ[T] S⸨X⸩ where
  __ := mapHom φ.toRingHom
  commutes' r := (mapHom_C _ (algebraMap T R r)).trans (congrArg C (φ.commutes r))

@[simp]
lemma mapAlgHom_apply [Algebra T R] [Algebra T S] (φ : R →ₐ[T] S) (x : R⸨X⸩) :
    mapAlgHom φ x = mapHom φ.toRingHom x := rfl

/-! ## Expansion `X ↦ X^e` -/

variable (e d : ℕ+)

@[simp]
lemma expand_one (x : R⸨X⸩) : expand 1 x = x := by
  ext; simp [coeff_expand]

lemma expand_mul (x : R⸨X⸩) : expand (e*d) x = expand e (expand d x) := by
  have h : ((e*d:ℕ+) : ℤ) = (e:ℤ)*(d:ℤ) := by simp
  ext i
  by_cases hi : ((e*d:ℕ+) : ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_expand_mul, h, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ hi]
  by_cases hi' : (e:ℤ) ∣ i
  · obtain ⟨j,rfl⟩ := hi'
    rw [coeff_expand_mul, coeff_expand_of_not_dvd]
    rw [h] at hi
    exact fun hj => hi (mul_dvd_mul_left _ hj)
  · rw [coeff_expand_of_not_dvd _ _ hi']

lemma mapHom_expand (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (expand e x) = expand e (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_expand, coeff_expand]
  split <;> simp

/-- Select coefficients at multiples of `e`, then divide their exponents by `e`. -/
def contract (e : ℕ+) (x : R⸨X⸩) : R⸨X⸩ :=
  mkOfBound (fun i => x.coeff ((e : ℤ)*i)) (min 0 x.order) (by
    intro i hi
    obtain ⟨hi0,hix⟩ := lt_min_iff.mp hi
    apply coeff_eq_zero_of_lt_order
    have he : 1 ≤ (e : ℤ) := by have := e.pos; omega
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonpos_right he hi0.le) hix)

@[simp]
lemma coeff_contract (x : R⸨X⸩) (i : ℤ) :
    (contract e x).coeff i = x.coeff ((e : ℤ)*i) := rfl

@[simp]
lemma contract_expand (x : R⸨X⸩) : contract e (expand e x) = x := by
  ext; rw [coeff_contract, coeff_expand_mul]

lemma mem_range_expand :
    x ∈ Set.range (expand e) ↔ ∀ i, ¬ (e : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ i; exact coeff_expand_of_not_dvd e x
  · intro h
    refine ⟨contract e x, ?_⟩
    ext i; rw [coeff_expand]
    split
    · rw [coeff_contract, Int.mul_ediv_cancel' ‹_›]
    · exact (h i ‹_›).symm

/-! ## Rescaling `X ↦ u * X` -/

namespace RescaleAux

end RescaleAux

variable (u v : Rˣ)

lemma rescale_C (r : R) : rescale u (C r) = C r :=
  (rescale u).commutes r

@[simp]
lemma hasOrder_rescale_iff : HasOrder (rescale u x) n ↔ HasOrder x n := by
  simp only [hasOrder_iff, coeff_rescale, Units.mul_right_eq_zero]

lemma HasOrder.rescale (hx : HasOrder x n) : HasOrder (rescale u x) n :=
  RescaleAux.hasOrder_aux u hx

@[simp]
lemma rescale_one (x : R⸨X⸩) : rescale 1 x = x := by
  ext; simp

lemma rescale_mul (x : R⸨X⸩) :
    rescale (u*v) x = rescale u (rescale v x) := by
  ext; simp [mul_zpow, mul_assoc]

/-- Rescale as an algebra automorphism. -/
def rescaleEquiv (u : Rˣ) : R⸨X⸩ ≃ₐ[R] R⸨X⸩ where
  __ := rescale u
  invFun := rescale u⁻¹
  left_inv x := by change rescale u⁻¹ (rescale u x) = x; simp [← rescale_mul]
  right_inv x := by change rescale u (rescale u⁻¹ x) = x; simp [← rescale_mul]

@[simp]
lemma rescaleEquiv_apply (x : R⸨X⸩) :
    rescaleEquiv u x = rescale u x := rfl

@[simp]
lemma rescaleEquiv_symm : (rescaleEquiv u).symm = rescaleEquiv u⁻¹ :=
  AlgEquiv.ext fun _ => rfl

lemma rescale_injective : Function.Injective (rescale u) :=
  (rescaleEquiv u).injective

lemma rescale_coe (g : R⟦X⟧) :
    rescale u (g : R⸨X⸩) = PowerSeries.rescale (u : R) g := by
  ext i
  rw [coeff_rescale, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  · rw [PowerSeries.coeff_rescale, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        Int.natAbs_of_nonneg (by omega)]

lemma rescale_expand (x : R⸨X⸩) :
    rescale u (expand e x) = expand e (rescale (u ^ (e : ℕ)) x) := by
  ext i
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split
  · rw [coeff_rescale, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' ‹_›]
  · rw [mul_zero]

lemma mapHom_rescale (f : R →+* S) (x : R⸨X⸩) :
    mapHom f (rescale u x) = rescale (Units.map (f : R →* S) u) (mapHom f x) := by
  ext; rw [coeff_mapHom, coeff_rescale, map_mul, coeff_rescale, ← map_zpow]
  rfl

end LaurentSeries
