/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Rect.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Shared.PolyAction.Basic
public import Azurite.Theory.OddZeta.Shared.PolyAction.Span
public import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option linter.all false -- as in the upstream build

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

open Classical in
def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

/-- Embed rectangular indices into joint degree indices. -/
def fuse (h : a+b ≤ d) : Mon σ a × Mon τ b ↪ Mon (σ ⊕ τ) d where
  toFun mn := ⟨mn.1.val.sumElim mn.2.val, by
    rw [degree_sumElim]
    exact (add_le_add mn.1.le mn.2.le).trans h⟩
  inj' := by
    intro p q e
    have : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
      Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (congrArg Mon.val e)
    exact Prod.ext (Mon.ext (congrArg Prod.fst this)) (Mon.ext (congrArg Prod.snd this))

lemma degree_fuse (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val.degree = mn.1.val.degree + mn.2.val.degree :=
  degree_sumElim _ _

/-- Embed joint degree indices into rectangular indices. -/
def split : Mon (σ ⊕ τ) d ↪ Mon σ d × Mon τ d where
  toFun m :=
    let p := Finsupp.sumFinsuppEquivProdFinsupp m.val
    have h : p.1.degree + p.2.degree ≤ d := by
      rw [← degree_sumElim, show p.1.sumElim p.2 = m.val from
        Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _]
      exact m.le
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  inj' := by
    intro m m' e
    apply Mon.ext
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (congrArg (Prod.map Mon.val Mon.val) e)

/-- Rectangular evaluation vector. -/
def ev [CommMonoid R] (a b : ℕ) (x : σ → R) (y : τ → R)
    (mn : Mon σ a × Mon τ b) : R :=
  evalVec a x mn.1 * evalVec b y mn.2

section
variable [CommSemiring R]

lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse, ev, evalVec_prod, Fintype.prod_sum_type]

lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type]

lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

end

lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  have : A * select K (fuse le_rfl) = B * select K (fuse le_rfl) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext
  rw [← mul_select_apply A (fuse le_rfl), this, mul_select_apply]

end OAI.NumberTheory.ZetaValues.PolyAction.Rect
