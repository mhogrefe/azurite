/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Azurite.Theory.Schanuel.Tensor.Layout.Basic
public import Azurite.Theory.Schanuel.Tensor.Robust.AmplifierSpec
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

set_option linter.all false -- as in the upstream build

/-!
# Frobenius estimates with signed permutations

For an additive tensor with subgroup target, consider random
signed permutations that preserve that target. We specialize
to alphabets of exponent two, so all characters are signs.

Two uses, both adaptations of paper I §S.6 and the robust Euclidean
paper §§shared labels and modular approximation of shared labels:

* A table with Frobenius estimates survives pushing through a
  routing kernel that separates in each coset of the subgroup.
  Indeed we can transform the table by a signed permutation to
  get desirable row estimates after the push. This will show,
  using `not_ready_of_discount`, that there cannot be a modular
  approximation with a saving — with archimedean error measured
  in relative Frobenius norm.
* We can use the signed permutations to convert a fixed noisy
  target to an exponentially good approximation to the target,
  by averaging after taking powers (next file).

Throughout, squared norms are more convenient than norms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

/-- Squared Frobenius norm. -/
def energy (T : X → ℂ) : ℝ := ∑ x, ‖T x‖ ^ 2

theorem energy_nonneg (T : X → ℂ) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end Energy

/-! ## Additive layouts -/

variable {X : Type} [AddCommGroup X]

/-- Index group of exponent two, translations local. -/
structure Binary (L : Layout Plane X) : Prop where
  double (x : X) : x + x = 0
  translate (x : X) : L.Local L (· + x)

namespace Binary

variable {L : Layout Plane X}

theorem map (h : Binary L) (f : Plane → Plane) : Binary (L.map f) where
  double := h.double
  translate x := (h.translate x).map f

theorem array {I : Type} {L : I → Layout Plane X}
    (h : ∀ i, Binary (L i)) : Binary (Layout.pi L) where
  double _ := funext fun i => (h i).double _
  translate x _ _ _ e i := (h i).translate (x i) _ (e i)

theorem rel_add (h : Binary L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Binary L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Binary L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · rfl
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

theorem sign (h : Binary L) (χ : AddChar X ℂ) (x : X) :
    χ x = 1 ∨ χ x = -1 := by
  have : χ x ^ 2 = 1 := by
    rw [sq, ← χ.map_add_eq_mul, h.double, χ.map_zero_eq_one]
  exact sq_eq_one_iff.mp this

end Binary

/-! ## Twirling -/

namespace Twirl

variable (H : AddSubgroup X)

/-- Uniform randomness for twirling. -/
abbrev Seed := H × AddChar (X ⧸ H) ℂ

def phase (s : Seed H) : AddChar X ℂ :=
  s.2.compAddMonoidHom (QuotientAddGroup.mk' H)

/-- Monomial matrix (signed permutation in exponent two) preserving the subgroup indicator. -/
def run (s : Seed H) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun T x := T (x + s.1.val) * phase H s x
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem run_apply (s : Seed H) (T : X → ℂ) (x : X) :
    run H s T x = T (x + s.1.val) * s.2 (x : X ⧸ H) := rfl

theorem run_ind (s : Seed H) :
    run H s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  funext x
  rw [run_apply, AddSubgroup.add_mem_cancel_right (H := H) s.1.property]
  by_cases hx : x ∈ H
  · simp [hx, (QuotientAddGroup.eq_zero_iff x).mpr hx]
  · simp [hx]

variable [Fintype X]

/-- Orthogonality across different support cosets. -/
theorem cross (T : X → ℂ) {x y : X} (h : x - y ∉ H) :
    𝔼 s : Seed H, conj (run H s T y) * run H s T x = 0 := by
  have e (s : Seed H) :
      conj (run H s T y) * run H s T x =
        (conj (T (y + s.1.val)) * T (x + s.1.val)) * s.2 ((x - y : X) : X ⧸ H) := by
    simp [run_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [e, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, QuotientAddGroup.eq_zero_iff]
  simp [h]

/-- On a transversal, mean-square of sum is at most the relative energy.
This estimate prevents dimension-dependent losses during routing. -/
theorem expect_sq_sum_le (T : X → ℂ) (t : Finset X)
    (h : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 ≤ energy T / Fintype.card H := by
  have e :
      𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 =
        𝔼 s : Seed H, ∑ x ∈ t, ‖run H s T x‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy ?_
    exact fun x hx hne => cross H T (hne ∘ h x hx y hy)
  rw [e, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one, Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : H × X => z.2 + z.1.val
  have hf : Set.InjOn f (Finset.univ ×ˢ t : Finset (H × X)) := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change x + a.val = y + b.val at e
    have hd : x - y = b.val - a.val := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have eq := h x (Finset.mem_product.mp hx).2 y (Finset.mem_product.mp hy).2
      (hd ▸ H.sub_mem b.property a.property)
    subst y
    exact Prod.ext (Subtype.ext (add_left_cancel e)) rfl
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun x => ‖T x‖ ^ 2) hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Twirl

/-! ## Frobenius table estimates -/

/-! ## Power compatibility -/

/-- Pointwise subgroup in a power. -/
def many (H : AddSubgroup X) (U : Type) : AddSubgroup (U → X) where
  carrier := { x | ∀ u, x u ∈ H }
  add_mem' hx hy u := H.add_mem (hx u) (hy u)
  zero_mem' _ := H.zero_mem
  neg_mem' hx u := H.neg_mem (hx u)

def manyEquiv (H : AddSubgroup X) (U : Type) : (many H U) ≃ (U → H) where
  toFun x u := ⟨x.val u, x.property u⟩
  invFun y := ⟨fun u => (y u).val, fun u => (y u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem many_card (H : AddSubgroup X) (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (many H U) = Fintype.card H ^ Fintype.card U := by
  rw [Fintype.card_congr (manyEquiv ..), Fintype.card_fun]

end Robust
end OAI.NumberTheory.Transcendence.Tensor
