/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Cover/Frame.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Cover.Branch
public import Azurite.Theory.Schanuel.LinearAlgebra.SpanMap
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Polynomial.Basis
import Azurite.Theory.Schanuel.Fields.Automorphism

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero
/-!
# Existence of frames

We prove the splitting theorem surprisingly directly. Use a single fiber at a
finite point x that has not been removed. Evaluation is defined using raw
coordinates of an auxiliary basis (the fiber need not split over k). Lift an
evaluation basis as cheaply as possible for the W filtration. Each section in
W(n) now has its evaluation reproduced by sections of weight at most n;
the difference divides by (t-x) into W(n-1). So these lifts generate, with
the required bounds.
Frames and W spaces are absolute under scalar extension. For that we
descend invariant subspaces under automorphisms of an algebraically closed
extension. In detail, W(n) after base change is a finite-dimensional space,
separated by coordinates in any basis changed from downstairs. It is carried
to itself when these coordinates are moved by automorphisms. A pivot basis
therefore has fixed coordinates; these descend by the characteristic zero
fixed-field theorem.

Main API (in `Cover`):

* `A.frame`, `A.exists_frame_mem`: latter chooses a frame within prescribed
  spanning sets for each W(n). Another construction: `frame_of_specialization`.
* `A.finite_W`, `A.finrank_W_le`.
* `Change.frame`, `Change.span_W`, `Change.isBC_W`, `Change.isChange_reg`.
  For instance `(u.isBC_W n).basis b` base changes a basis of `A.W n`.
* `divide_d`: recognition of d times all sections of a given twist, from
  local orders at all punctures (including infinity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module

variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries

lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)

theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h

theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩

theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]

variable {I : Type}

section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))

/-- Construct a frame by bounding coordinates of sections. -/
def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)

end

variable [Fintype I]

theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i

/-- It suffices for sections to generate after reduction modulo one ordinary fiber. -/
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence

open Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]

/-- Given sets of generators of different costs in the natural numbers,
one can choose a basis among them such that each generator uses only
basis vectors of no higher cost. -/
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module

variable {k : Type} [Field k] {L : Line k} (A : Cover L)

namespace Eval

variable {x : k} (hx : L.d.eval x ≠ 0)

def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit

theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl

theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd

def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl

theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩

theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]

theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩

end Eval

variable [CharZero k]

theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty

def frame : A.Frame (Fin A.deg) := A.exists_frame.some

theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n

end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}


/-- Choose a basis with pivot coordinates in a separating family. -/
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl

theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]

end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}

theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)

theorem IsBC.isChange (h : IsBC σ f) : IsChange σ f := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have hm (x y : S ⊗[R] A) : h.equiv (x*y) = h.equiv x * h.equiv y := by
    induction x with
    | add => simp [add_mul, *]
    | tmul s a =>
      induction y with
      | add => simp [mul_add, *]
      | tmul => simp [Algebra.smul_def, mul_mul_mul_comm]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofLinearEquiv h.equiv
    (show h.equiv (1 ⊗ₜ[R] 1) = 1 by simp) hm
  exact .of_tensorEquiv e h.equiv_apply

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}

theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩

namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)

def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g

@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..

variable [CharZero k] (n : ℤ)

omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC

variable {I : Type} (F : A.Frame I)

end Cover.Change

end OAI.NumberTheory.Transcendence.Curves
