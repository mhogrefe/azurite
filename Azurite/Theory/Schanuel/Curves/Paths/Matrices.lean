/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Paths/Matrices.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Exact.Basic
public import Azurite.Theory.Schanuel.Curves.Paths.PathBasis
public import Azurite.Theory.Schanuel.Shared.Matrix.BlockUnitriangular
public import Azurite.Theory.Schanuel.Geo.Gauge.Basis

set_option linter.all false -- as in the upstream build

/-!
# Matrices in word bases, and triangularity

Matrices act on columns. The associated graded map of a lift of
a path series consists of tensor powers of the map on single
letters. In particular, lift is bijective when the map on single
letters is.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Function Matrix

variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}

namespace Series
variable [CommRing R]

section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]

/-- Matrix in word coordinates. -/
abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)

variable (f : TWords R α n →ₗ[R] TWords R β m)

theorem toMatrix_apply (v : Word β m) (w : Word α n) :
    toMatrix f v w = f (W w) v := by
  simp [toMatrix, LinearMap.toMatrix_apply]

theorem toMatrix_mulVec (x : TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff := by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x

theorem isUnit_toMatrix (g : TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)

theorem toMatrix_map_iff [CommRing S] (g : TWords S α n →ₗ[S] TWords S β m)
    (φ : R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x, map φ (f x) = g (map φ x) := by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i, j]
    | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
    | word l hl =>
      ext q hq
      rw [map_W, map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q, hq⟩ ⟨l, hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, ← map_apply, h, map_W]

/-- Square case: invertible matrix of a linear equivalence in word coordinates. -/
abbrev toGL (e : TWords R α n ≃ₗ[R] TWords R α n) : GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e

variable (e d : TWords R α n ≃ₗ[R] TWords R α n)

end

/-! ## Leading terms -/

theorem OrderGE.mul_append {f g : Series R α b} {l q : List α}
    (hf : f.OrderGE l.length) (hg : g.OrderGE q.length)
    (h : b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q := by
  rw [mul_apply _ _ h, sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hg _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]

theorem OrderGE.leading_mul_left {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (g * f) l = aug g * f l := by
  by_cases h : b.Allows l.length
  · exact OrderGE.mul_append (l := []) (orderGE_zero _) hf h
  · rw [apply_long _ h, apply_long _ h, mul_zero]

theorem OrderGE.leading_mul_right {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (f * g) l = f l * aug g := by
  by_cases h : b.Allows l.length
  · simpa [aug_apply] using hf.mul_append (q := []) (orderGE_zero g) (by simpa)
  · rw [apply_long _ h, apply_long _ h, zero_mul]

theorem mul_single_letter (f g : Series R α b) (i : α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g := by
  by_cases h : b.Allows [i].length
  · simp [mul_apply _ _ h, sum_splits_cons, aug_apply]
  · simp [apply_long _ h]

theorem prod_leading {x : α → Series R β b} (hx : ∀ i, aug (x i) = 0)
    {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l := [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq

theorem prod_triangle [DecidableEq α]
    {x : α → Series R α b} (hx : ∀ i, aug (x i) = 0)
    {r : R} (hd : b.Allows 1 → ∀ j i, x i [j] = if j = i then r else 0)
    {l q : List α} (he : q.length ≤ l.length) (hq : b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0 := by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he, ite_eq_right (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons, List.prod_cons, hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h : j = i <;> simp [h, pow_succ']

theorem subst_single [Fintype α]
    (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (j : β) :
    subst x hx f [j] = ∑ i, x i [j] * f [i] := by
  have ht (i : α) : aug (tail i f) = f [i] := tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter, hx, ht]

/-! ## Invertibility by linear terms -/

theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x : α → TWords R α n) (hx : ∀ i, aug (x i) = 0)
    (hd : 1 ≤ n → ∀ j i, x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx) := by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b := fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply, AlgHom.toLinearMap_apply, subst_W, Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]

/-! ## Left regular representation -/

section
variable [Finite α] [DecidableEq α]

/-- Left multiplication matrix as an algebra homomorphism. -/
abbrev leftMatrix : TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)

variable (f : TWords R α n)

theorem leftMatrix_apply (v w : Word α n) :
    leftMatrix f v w = (f * W w : TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _

theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _

theorem map_leftMatrix [CommRing S] (φ : R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f) := by
  ext; simp [leftMatrix_apply, ← map_apply]

theorem blockUnitriangular_leftMatrix (hf : aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length) := by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R := R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf, Matrix.one_apply, BWord.ext_iff, eq_comm]

end

end Series

open Series

variable {C : Type*} [TopologicalSpace C] [CommRing R]

namespace PathBasis

section
variable (b : PathBasis C α) (s : PathSeries C R β n)

/-- Matrix on the first graded piece (zero if truncated before length one). -/
def firstMatrix (x : C) : Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])

private theorem single_gen_sub (x : C) (j : β) (i : α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i := by
  simp [firstMatrix]

theorem liftLoop_single [Fintype α] (x : C) (f : TWords R α n) (j : β) :
    b.liftLoop s x f [j] = ∑ i, b.firstMatrix s x j i * f [i] := by
  simp only [liftLoop, subst_single, single_gen_sub]

variable [Finite α] [Finite β] [DecidableEq α]

theorem tri_lift (s : PathSeries C R α n) (x y : C) {r : R}
    (hd : 1 ≤ n → ∀ j i, b.firstMatrix s x j i = if j = i then r else 0)
    (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    toMatrix (b.lift s x y) v w = if v = w then r ^ w.val.length else 0 := by
  rw [toMatrix_apply, lift_apply, liftLoop,
      ((orderGE_W _).subst _ _ |>.mono he).leading_mul_left, s.aug_app, one_mul,
      subst_W, prod_triangle (r := r) (by simp) _ he v.isLe]
  · simp only [BWord.ext_iff]
  · simpa only [single_gen_sub, Bound.fin_allows] using hd

end

/-! ## A basis of actual paths

When assigning word coordinates, `W l` represents an integral linear combination
of paths (expand each letter as class of generator minus 1). It can also be
useful to have a basis of *single* paths.
-/

section
variable (b : PathBasis C α)

/-- Path corresponding to a positive word. -/
def wordPath (x y : C) (l : List α) : πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)

@[simp] theorem equiv_wordPath (x y : C) (l : List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _

@[simp] theorem wordPath_nil (x y : C) :
    b.wordPath x y [] = b.refPath x y := rfl

theorem wordPath_cons (x y : C) (i : α) (l : List α) :
    b.wordPath x y (i :: l) = (b.wordPath x y l).trans (b.gen y i) :=
  b.equiv.injective (by simp)

theorem betti_wordPath (x y : C) (l : List α) :
    b.betti R n (b.wordPath x y l) =
      (l.map (fun i => 1 + X i)).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [wordPath_cons, betti_trans, betti_gen, ih, List.map_cons, List.prod_cons]

end

end PathBasis

namespace Series

theorem positiveWord_tri [DecidableEq α]
    (l q : List α) (he : l.length ≤ q.length) (hq : q.length ≤ n) :
    ((l.map (fun i => 1 + X i)).prod : TWords R α n) q = if q = l then 1 else 0 := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    have hne : j :: q ≠ l := by rintro rfl; simp at he
    rw [List.map_cons, List.prod_cons, add_mul, one_mul, Series.add_apply,
        ih _ (by simp; omega) hq, ite_eq_right hne, zero_add,
        X_mul_apply_cons _ _ _ (Bound.fin_allows.mpr hq), ih _ he (le_trans (by simp) hq)]
    by_cases h : i = j <;> simp [h, Ne.symm]

variable [Finite α]

theorem bijective_positiveWord :
    Bijective (constr (R := R) (n := n)
      (fun w : Word α n => ((w.val.map (fun i => 1 + X i)).prod : TWords R α n))) := by
  classical
  apply (isUnit_toMatrix _).mp
  apply BlockUnitriangular.isUnit (b := fun w => w.val.length)
  intro v w h
  rw [toMatrix_apply, constr_W _ w.isLe,
      positiveWord_tri _ _ (le_of_not_gt h) v.isLe, Matrix.one_apply]
  simp [BWord.ext_iff]

/-- Alternative integral basis using single paths. -/
def positiveWordBasis (R α : Type*) [CommRing R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  (basis R α n).map (.ofBijective _ bijective_positiveWord)

theorem positiveWordBasis_apply (w : Word α n) :
    positiveWordBasis R α n w = (w.val.map (fun i => 1 + X i)).prod := by
  rw [positiveWordBasis, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      basis_apply, constr_W _ w.isLe]

end Series

namespace PathBasis

variable (b : PathBasis C α) [Finite α]

theorem betti_wordPath_basis (x y : C) (w : Word α n) :
    b.betti R n (b.wordPath x y w) = positiveWordBasis R α n w := by
  rw [positiveWordBasis_apply, betti_wordPath]

theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩

theorem matrix_ext (x y : C) {A B : Matrix β (Word α n) R}
    (h : ∀ p : πpath x y, A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := (coeffEquivₗ R).surjective (Pi.single i (1 : R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add, mulVec_add, mulVec_add, i, j]
  | smul _ _ i => rw [map_smul, mulVec_smul, mulVec_smul, i]
  | path p => exact h p

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
