/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Paths/PathBasis.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Punctured
public import Azurite.Theory.Schanuel.Curves.Paths.TWordsBasis
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.FreeGroup.Basic

set_option linter.all false -- as in the upstream build

/-!
# Free bases for path torsors; Betti paths

`PathBasis C α` gives a concrete multiplicative trivialization of all
path homotopy classes on `C` by a free group. It amounts to picking free
generators at one basepoint, plus paths to all other points (the space
is typically nonempty).

Given a basis we model all truncated Betti path torsors (linearized
path classes modulo the (n+1)-st power of the augmentation ideal) by
a **single** module `TWords R α n`, with path classes mapping in via
the Magnus expansion. We give some universal properties in this file.
Always multiply in **reverse chronological** order.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Series

/-- A free basis for the fundamental groupoid. -/
@[ext]
structure PathBasis (C : Type*) [TopologicalSpace C] (α : Type*) where
  equiv {x y : C} : πpath x y ≃ FreeGroup α
  equiv_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    equiv (p.trans q) = equiv q * equiv p

attribute [simp] PathBasis.equiv_trans

variable {C D α β R S : Type*} [TopologicalSpace C] [TopologicalSpace D]
variable {a x y z : C} {n : ℕ}

namespace PathBasis

variable (b : PathBasis C α)

@[simp] theorem equiv_cast (p : πpath x y) {u v : C} (hx : u = x) (hy : v = y) :
    b.equiv (p.cast hx hy) = b.equiv p := by subst u v; simp

/-- The identification on loops. -/
def loops (x : C) : FundamentalGroup C x ≃* FreeGroup α where
  toFun p := b.equiv p.toPath
  invFun g := .fromPath (b.equiv.symm g)
  left_inv _ := by simp [FundamentalGroup.fromPath, FundamentalGroup.toPath,
    FundamentalGroup.toArrow]
  right_inv _ := b.equiv.apply_symm_apply _
  map_mul' p q := b.equiv_trans q.toPath p.toPath

@[simp] theorem equiv_refl (x : C) : b.equiv (refl x) = 1 :=
  map_one (b.loops x)

@[simp] theorem equiv_symm (p : πpath x y) :
    b.equiv p.symm = (b.equiv p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← equiv_trans, trans_symm, equiv_refl])

/-- Reference path. -/
def refPath (x y : C) : πpath x y := b.equiv.symm 1

@[simp] theorem equiv_refPath (x y : C) : b.equiv (b.refPath x y) = 1 :=
  b.equiv.apply_symm_apply _

@[simp] theorem refPath_self (x : C) : b.refPath x x = refl x :=
  b.equiv.injective (by simp)

@[simp] theorem refPath_trans (x y z : C) :
    (b.refPath x y).trans (b.refPath y z) = b.refPath x z :=
  b.equiv.injective (by simp)

/-- Generating loops. -/
def gen (x : C) (i : α) : πpath x x := b.equiv.symm (FreeGroup.of i)

@[simp] theorem equiv_gen (x : C) (i : α) :
    b.equiv (b.gen x i) = FreeGroup.of i := b.equiv.apply_symm_apply _

/-- Two representations of the fundamental group are equal if they
agree on generators. -/
theorem hom_ext {M : Type*} [Monoid M] {f g : FundamentalGroup C x →* M}
    (h : ∀ i, f (.fromPath (b.gen x i)) = g (.fromPath (b.gen x i))) : f = g := by
  let e := (b.loops x).symm
  have he : f.comp e.toMonoidHom = g.comp e.toMonoidHom := FreeGroup.ext_hom _ _ h
  exact MonoidHom.ext fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    exact DFunLike.congr_fun he q

end PathBasis

/-! ## Multiplicative series indexed by paths -/

/-- A representation of path classes by truncated series with
constant term one, e.g. a generating series of iterated integrals. -/
@[ext]
structure PathSeries (C : Type*) [TopologicalSpace C] (R : Type*) [CommRing R]
    (β : Type*) (n : ℕ) where
  app {x y : C} : πpath x y → TWords R β n
  aug_app {x y : C} (p : πpath x y) : aug (app p) = 1
  app_trans {x y z : C} (p : πpath x y) (q : πpath y z) :
    app (p.trans q) = app q * app p

attribute [simp] PathSeries.app_trans PathSeries.aug_app

namespace PathSeries

variable [CommRing R] (s : PathSeries C R β n)

theorem isUnit_app (p : πpath x y) : IsUnit (s.app p) := isUnit_of_aug_one (s.aug_app p)

@[simp] theorem app_refl (x : C) : s.app (refl x) = 1 :=
  (s.isUnit_app (refl x)).mul_left_cancel (by rw [← app_trans, refl_trans, mul_one])

def loopHom (x : C) : FundamentalGroup C x →* TWords R β n where
  toFun p := s.app p.toPath
  map_one' := s.app_refl x
  map_mul' p q := s.app_trans q.toPath p.toPath

/-- Pull back a series along a continuous map. -/
def pull (f : C(D,C)) : PathSeries D R β n where
  app p := s.app (p.map f)
  aug_app := by simp
  app_trans := by simp

@[simp] theorem pull_app (f : C(D,C)) {x y : D} (p : πpath x y) :
    (s.pull f).app p = s.app (p.map f) := rfl

end PathSeries

/-! ## Magnus expansion and Betti paths -/

namespace Series

variable [CommRing R] {d : Bound}

/-- Magnus representation, with values in the principal units. -/
def magnusPrincipal (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* principal R α d :=
  FreeGroup.lift (fun i => ⟨1 + X i, by simp⟩)

/-- Magnus expansion: `gᵢ ↦ 1 + Xᵢ`. -/
def magnus (R : Type*) [CommRing R] (d : Bound) :
    FreeGroup α →* Series R α d :=
  (principal R α d).subtype.comp (magnusPrincipal R d)

@[simp] theorem aug_magnus (g : FreeGroup α) :
    aug (magnus R d g) = 1 := aug_principal (magnusPrincipal R d g)

@[simp] theorem magnus_of (i : α) :
    magnus R d (FreeGroup.of i) = 1 + X i := by
  simp [magnus, magnusPrincipal]

@[simp] theorem trunc_magnus {c : Bound} (h : c ≤ d) (g : FreeGroup α) :
    trunc h (magnus R d g) = magnus R c g :=
  DFunLike.congr_fun (f := (trunc h).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g

@[simp] theorem map_magnus [CommRing S] (φ : R →+* S) (g : FreeGroup α) :
    map φ (magnus R d g) = magnus S d g :=
  DFunLike.congr_fun (f := (map φ).toMonoidHom.comp (magnus R d))
    (FreeGroup.ext_hom _ _ (by simp)) g

end Series

namespace PathBasis

variable (b : PathBasis C α)

/-- Class of a Betti path, linearized and truncated, in coordinates. -/
def betti (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : TWords R α n :=
  magnus R _ (b.equiv p)

variable [CommRing R]

@[simp] theorem aug_betti (p : πpath x y) : aug (b.betti R n p) = 1 := aug_magnus _

@[simp] theorem betti_refl (x : C) : b.betti R n (refl x) = 1 := by simp [betti]

@[simp] theorem betti_refPath (x y : C) : b.betti R n (b.refPath x y) = 1 := by simp [betti]

@[simp] theorem betti_gen (x : C) (i : α) : b.betti R n (b.gen x i) = 1 + X i := by simp [betti]

@[simp] theorem betti_trans (p : πpath x y) (q : πpath y z) :
    b.betti R n (p.trans q) = b.betti R n q * b.betti R n p := by simp [betti]

@[simp] theorem map_betti [CommRing S] (φ : R →+* S) (p : πpath x y) :
    Series.map φ (b.betti R n p) = b.betti S n p := map_magnus φ _

@[simp] theorem trunc_betti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : πpath x y) :
    trunc h (b.betti R n p) = b.betti R m p := trunc_magnus h _

def bettiSeries (R : Type*) [CommRing R] (n : ℕ) : PathSeries C R α n where
  app := b.betti R n
  aug_app := b.aug_betti
  app_trans := b.betti_trans

@[simp] theorem bettiSeries_app (p : πpath x y) :
    (b.bettiSeries R n).app p = b.betti R n p := rfl

variable [Finite α]

/-- Betti paths span, for any fixed endpoints. -/
@[elab_as_elim]
theorem betti_induction (x y : C) ⦃R : Type*⦄ [CommRing R] {n : ℕ}
    {P : TWords R α n → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (path : ∀ p : πpath x y, P (b.betti R n p))
    (f : TWords R α n) : P f := by
  refine Series.induction ?_ add smul ?_ f
  · simpa using smul 0 _ (path (b.refPath x y))
  · intro l hl
    clear hl
    suffices h : ∀ p : πpath x y, P (b.betti R n p * W l) by
      simpa using h (b.refPath x y)
    induction l with
    | nil => simpa
    | cons i l ih =>
      intro p
      have h := add _ _ (ih ((b.gen x i).trans p)) (smul (-1) _ (ih p))
      rw [betti_trans, betti_gen, mul_add, mul_one, add_mul, neg_one_smul,
          add_comm _ (_ * _ * _), add_assoc, add_neg_cancel, add_zero, mul_assoc,
          ← W_cons] at h
      exact h

theorem betti_ext (x y : C) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : πpath x y, f (b.betti R n p) = g (b.betti R n p)) : f = g := by
  refine LinearMap.ext fun u => ?_
  induction u using b.betti_induction x y with
  | add _ _ i j => rw [map_add, map_add, i, j]
  | smul _ _ i => rw [map_smul, map_smul, i]
  | path p => exact h p

/-! ## Universal property for representations in series -/

section
variable (s : PathSeries C R β n)

/-- Loop extension, by substitution. The image of `X i` is the
image of the i-th loop minus one. -/
def liftLoop (x : C) : TWords R α n →ₐ[R] TWords R β n :=
  Series.subst (fun i => s.app (b.gen x i) - 1) (by simp)

@[simp] theorem liftLoop_X (x : C) (i : α) :
    b.liftLoop s x (X i) = s.app (b.gen x i) - 1 := subst_X ..

@[simp] theorem liftLoop_betti (p : πpath x x) :
    b.liftLoop s x (b.betti R n p) = s.app p := by
  have h : (b.liftLoop s x).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      s.loopHom x := by
    apply b.hom_ext
    intro i
    change b.liftLoop s x (b.betti R n _) = s.app _
    simp [FundamentalGroup.toPath, FundamentalGroup.toArrow]
  exact DFunLike.congr_fun h (FundamentalGroup.fromPath p)

/-- Linear extension of a multiplicative path series with
augmentation one, via Betti paths. -/
def lift (x y : C) : TWords R α n →ₗ[R] TWords R β n :=
  (LinearMap.mulLeft R (s.app (b.refPath x y))).comp (b.liftLoop s x).toLinearMap

theorem lift_apply (x y : C) (f : TWords R α n) :
    b.lift s x y f = s.app (b.refPath x y) * b.liftLoop s x f := rfl

@[simp] theorem lift_betti (p : πpath x y) :
    b.lift s x y (b.betti R n p) = s.app p := by
  have h : b.betti R n p = b.betti R n (p.trans (b.refPath y x)) := by simp
  rw [h, lift_apply, liftLoop_betti, ← s.app_trans]
  simp

/-- Compatibility with mapping coefficients (fixed endpoints). -/
theorem map_lift [CommRing S] (s' : PathSeries C S β n) (φ : R →+* S)
    (x y : C) (h : ∀ p : πpath x y, Series.map φ (s.app p) = s'.app p)
    (f : TWords R α n) :
    Series.map φ (b.lift s x y f) = b.lift s' x y (Series.map φ f) := by
  induction f using b.betti_induction x y with
  | add _ _ i j => simp only [map_add, i, j]
  | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
  | path _ => rw [lift_betti, h, map_betti, lift_betti]

end

/-! ## Functoriality -/

/-! ## Change of coordinates -/

variable [Finite β]

/-- Change of coordinates representing path classes from `x` to `y`. -/
def changeBasis (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C β)
    (x y : C) : TWords R α n ≃ₗ[R] TWords R β n :=
  LinearEquiv.ofLinearMap (b.lift (b'.bettiSeries R n) x y) (b'.lift (b.bettiSeries R n) x y)
    (b'.betti_ext x y (by simp)) (b.betti_ext x y (by simp))

section
variable (b' : PathBasis C β)
variable {γ : Type*} [Finite γ]

theorem changeBasis_apply (x y : C) (v : TWords R α n) :
    b.changeBasis R n b' x y v = b.lift (b'.bettiSeries R n) x y v := rfl

end

/-! ## Transport -/

variable (b' : PathBasis C β)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
