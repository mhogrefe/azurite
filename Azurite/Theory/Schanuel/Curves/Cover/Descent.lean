/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Cover/Descent.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Cover.Tame
public import Azurite.Theory.Schanuel.Curves.Localization.Defs
import Azurite.Theory.Schanuel.MumfordTate.M.RHPV
public import Azurite.Theory.Schanuel.Curves.Cover.Frame
public import Azurite.Theory.Schanuel.Curves.Paths.BasisSpec
import Mathlib.RingTheory.Etale.Descent
import Azurite.Theory.Schanuel.Fields.Automorphism
public import Azurite.Theory.Schanuel.Geo.QC.BaseChangeExact

set_option linter.all false -- as in the upstream build

section

/-!
# Full faithfulness and complex existence

We show the functor to finite covering spaces is fully faithful over
algebraically closed fields. And (using the separation lemma) we
show essential surjectivity when working over ℂ; descent will follow.
-/

@[expose] public section
noncomputable section

open Filter Topology Module

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

namespace OAI.NumberTheory.Transcendence.Curves.Cover

variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k}

variable (A : Cover L) {ι : k →+* ℂ}

lemma pt_mem_range (p : A.Pt ι) (h : A.z p ∈ Set.range ι) (a : A) :
    p a ∈ Set.range ι := by
  obtain ⟨x,hx⟩ := h
  have hne : L.d.eval₂ (RingHom.id k) x ≠ 0 := by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂, hx, map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g : A.Fiber (RingHom.id k) x → A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc := (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩

lemma algebraize_ground {f : A.Pt ι → ℂ} (h : TameFn A.z f)
    (hf : ∀ p, A.z p ∈ Set.range ι → f p ∈ Set.range ι) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  let B := A.map ι
  let e : Change ι A B := A.change ι
  let g : B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι := e.homeo rfl
  have hz p : A.z (g p) = B.z p := e.z_homeo rfl p
  obtain ⟨b,hb⟩ := B.algebraize (h.comp g.continuous hz)
  have ge p a : g p a = p (e a) := e.homeo_apply rfl p a
  let := ι.toAlgebra
  obtain ⟨r,hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x : ℂ) (hx : x ∈ Set.range ι) : ι (r x) = x := by
    obtain ⟨y,rfl⟩ := hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t : B) : ∃ a : A, ∀ p, A.z (g p) ∈ Set.range ι → g p a = ι (r (p t)) := by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨a+c, fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩ := A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def, map_mul, Sol.commutes, Algebra.smul_def, map_mul, Sol.commutes,
        ← ge, ← hy, RingHom.id_apply, mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  obtain ⟨a, ha⟩ := aux b
  have he : e a = b := by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge, ha p hp, hb p]
    exact proj _ (hf _ hp)
  refine ⟨a, fun q => ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective q
  rw [ge, he]
  exact hb p

theorem existsUnique_pull {A B : Cover L} (f : B.Pt ι → A.Pt ι)
    (hf : Continuous f) (hz : ∀ p, A.z (f p) = B.z p) :
    ∃! g : A →ₐ[L.R] B, pull g = f := by
  choose g hg using fun a => B.algebraize_ground ((A.tame_eval ι a).comp hf hz)
    (fun p hp => A.pt_mem_range (f p) ((hz p).symm ▸ hp) a)
  change ∀ a p, p (g a) = f p a at hg
  let G : A →ₐ[L.R] B := {
    toFun := g
    map_one' := B.pt_ext ι fun p => by simp [hg]
    map_mul' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    map_zero' := B.pt_ext ι fun p => by simp [hg]
    map_add' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    commutes' := fun r => B.pt_ext ι fun p => by
      have e : A.res (f p) = B.res p := L.sol_ext (hz p)
      rw [hg]; exact DFunLike.congr_fun e r }
  have h : pull G = f := funext fun p => Sol.ext fun a => hg a p
  exact ⟨G,h,fun _ e => pull_injective ι (Eq.trans e h.symm)⟩

open MumfordTate.M.RH in
theorem Clopen.assemblyStep : Clopen where
  exists_idempotent A ι S h := by
    classical
    let f (p : A.Pt ι) : ℂ := if p ∈ S then 1 else 0
    have hf : TameFn A.z f := by
      constructor
      · intro s x hs _
        by_cases hx : s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (ite_eq_left h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (ite_eq_right h).symm)
      · intro s x _
        refine (Moderate.const (1 : ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy : s y ∈ S <;> simp [f,hy]
    have hr (p : A.Pt ι) : f p ∈ Set.range ι := by
      by_cases hp : p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩ := A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp : p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace OAI.NumberTheory.Transcendence.Curves

namespace Line

lemma baseEval_ext {L : Line ℂ} {r s : L.R}
    (h : ∀ z, L.baseEval z r = L.baseEval z s) : r = s := by
  refine sub_eq_zero.mp (L.zero_of_eval (RingHom.id ℂ) Set.infinite_univ
    (fun z _ hz => ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨z, mt (L.mem_poles ..).mp hz.ne_zero⟩)

open MumfordTate.M.RH in
lemma unit_of_eval_ne {L : Line ℂ} {r : L.R} (h : ∀ z, L.baseEval z r ≠ 0) :
    IsUnit r := by
  have ht : TameFn Subtype.val (fun z => (L.baseEval z r)⁻¹) := by
    constructor
    · intro s a hs ha
      exact ((L.tame_baseEval r).hol hs ha).inv (h _)
    · intro s a ha
      refine .of_meromorphicAt (L.meromorphicAt_eval (s := L.baseEval ∘ s) ?_ r).inv
      simpa using! ha
  obtain ⟨t,e⟩ := L.rational ht
  exact isUnit_iff_exists_inv.mpr ⟨t,baseEval_ext (fun z => by simp [e,h])⟩

end Line

namespace Realization

variable (L : Line ℂ) {X : Type} [TopologicalSpace X]

-- Package parameter so fields depend definitionally on proof hp.
structure Model where
  proj : X → L.Base
  fin : FinCovering proj
  sep : Kernel.SeparatorClaim.{0}

namespace Model
variable {L} (m : Model L (X := X))

def A : Type := ↥(tameAlgebra (Subtype.val ∘ m.proj))

instance : CommRing m.A := by unfold A; infer_instance

def ev (x : X) : m.A →+* ℂ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma ext {a b : m.A} (h : ∀ x, m.ev x a = m.ev x b) : a = b :=
  Subtype.ext (funext h)

instance : Algebra L.R m.A := RingHom.toAlgebra {
  toFun r := ⟨_, (L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one' := m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero' := m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b := m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b := m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }

lemma ev_algebraMap (x : X) (r : L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r := rfl

instance (y : L.Base) : Fintype (Pfiber m.proj y) :=
  letI := m.fin.finite y
  Fintype.ofFinite _
open MumfordTate.M.RH in
lemma separates (y : L.Base) [DecidableEq (Pfiber m.proj y)] (i : Pfiber m.proj y) :
    ∃ a : m.A, ∀ j : Pfiber m.proj y, m.ev j.val a = if j = i then 1 else 0 := by
  have hp := m.fin.covering
  let T := Covering.action hp
  obtain ⟨F,hi,hj,hF,d,B,-,hB⟩ := m.sep T.act T.act_refl (fun p q => Equiv.ext (T.act_trans p q)) y i
  let f (x : X) := F (m.proj x) ⟨x,rfl⟩
  have e z (j : Pfiber m.proj z) : f j.val = F z j := by
    obtain ⟨j,hj⟩ := j
    change m.proj j = z at hj
    subst z
    rfl
  have hf : TameFn (Subtype.val ∘ m.proj) f := by
    constructor
    · intro s a hs h
      refine ((hF (m.proj (s a)) ⟨s a,rfl⟩).comp (x := a) (f := (Subtype.val ∘ m.proj) ∘ s) h).congr ?_
      filter_upwards [hs.eventually (hp.eventually_monodromy_direct (s a))] with z hz
      refine (congrArg (fun b => F b ((T.act (direct (m.proj (s a)) b)) ⟨s a,rfl⟩))
        (toU_coe (m.proj (s z)))).trans ?_
      exact (e _ _).symm.trans (congrArg (fun q => f q.val) hz)
    · intro s a h
      refine ((Moderate.const B).mul (((Moderate.const 1).add
        (Moderate.of_meromorphicAt h).norm).pow d)).of_isBigO
        (.of_bound 1 (.of_forall fun z => ?_))
      rw [one_mul]
      exact (hB _ _).trans (le_abs_self _)
  refine ⟨⟨f,hf⟩, fun j => (e _ j).trans ?_⟩
  split_ifs with h
  · rw [h,hi]
  · exact hj _ h

lemma trace_exists :
    ∃ t : m.A →ₗ[L.R] L.R, ∀ a y,
      L.baseEval y (t a) = ∑ x : Pfiber m.proj y, m.ev x.val a := by
  have aux (a : m.A) : ∃ r, ∀ y, L.baseEval y r = ∑ x : Pfiber m.proj y, m.ev x.val a := by
    simpa only [finsum_eq_sum_of_fintype] using!
      L.rational ((show TameFn _ (fun x => m.ev x a) from a.property).trace m.fin)
  choose t ht using aux
  refine ⟨⟨⟨t,?_⟩,?_⟩, ht⟩
  · intro a b
    exact Line.baseEval_ext fun y => by simp [ht, Finset.sum_add_distrib]
  · intro r a
    refine Line.baseEval_ext fun y => ?_
    rw [smul_eq_mul,map_mul,ht,ht, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ev_algebraMap, show m.proj x.val = y from x.property]
    rfl

lemma injection (y : L.Base) :
    ∃ t : m.A →ₗ[L.R] (Pfiber m.proj y → L.R), Function.Injective t := by
  classical
  obtain ⟨t,ht⟩ := m.trace_exists
  choose b hb using m.separates y
  let G := Matrix.of fun i j => t (b i * b j)
  have hG : G.det ≠ 0 := by
    have h : (L.baseEval y).toRingHom.mapMatrix G = 1 := by
      ext i j
      simp [G,ht,hb,Matrix.one_apply]
      simp [eq_comm]
    apply mt (congrArg (L.baseEval y).toRingHom)
    rw [RingHom.map_det, h, Matrix.det_one, map_zero]
    exact one_ne_zero
  let mul (a : m.A) : m.A →ₗ[L.R] m.A :=
    { toFun := fun z => a * z
      map_add' := mul_add a
      map_smul' := fun r z => mul_smul_comm r a z }
  refine ⟨LinearMap.pi (fun i => t.comp (mul (b i))),
    (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  have hk i : t (b i * a) = 0 := congrFun ha i
  have aux (z : L.Base) (hz : L.baseEval z G.det ≠ 0) (x : Pfiber m.proj z) :
      m.ev x.val a = 0 := by
    let e := (Covering.action m.fin.covering).act (direct y z)
    let M := Matrix.of fun i j => m.ev (e j).val (b i)
    have hg : (L.baseEval z).toRingHom.mapMatrix G = M * M.transpose := by
      ext i j
      simp [G,ht, Matrix.mul_apply, M]
      rw [← e.sum_comp]
    change (L.baseEval z).toRingHom G.det ≠ 0 at hz
    rw [RingHom.map_det,hg,Matrix.det_mul] at hz
    obtain ⟨j,rfl⟩ := e.surjective x
    by_contra h
    apply (left_ne_zero_of_mul hz)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m.ev (e k).val a,
      mt (congrFun · j) h, ?_⟩
    funext i
    have h := ht (b i * a) z
    rw [hk, map_zero, ← e.sum_comp] at h
    simp only [map_mul] at h
    exact h.symm
  apply m.ext
  intro x
  obtain ⟨u,hu⟩ := m.separates (m.proj x) ⟨x,rfl⟩
  have h : t (u * a) = 0 := by
    suffices G.det * t (u * a) = 0 from (mul_eq_zero.mp this).resolve_left hG
    refine Line.baseEval_ext fun z => ?_
    rw [map_zero, map_mul, mul_eq_zero, ht]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, aux z hz i, mul_zero]
  simpa [h,hu] using (ht (u * a) (m.proj x)).symm

instance : Module.Finite L.R m.A :=
  let ⟨t, ht⟩ := m.injection (toU _ 0)
  .of_injective t ht

instance : Module.Free L.R m.A :=
  let ⟨t,ht⟩ := m.injection (toU _ 0)
  Free.of_equiv (LinearEquiv.ofInjective t ht).symm

def pt (y : L.Base) (x : Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom := m.ev x.val
  commutes' r := (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)

lemma splitting (y : L.Base) : Sol.IsSplitting (m.pt y) := by
  classical
  have hi : Function.Injective (m.pt y) := by
    intro x x' h
    obtain ⟨a,ha⟩ := m.separates y x'
    by_contra hne
    have e : m.ev x.val a = m.ev x'.val a := DFunLike.congr_fun h a
    rw [ha,ha,ite_eq_right hne,ite_eq_left rfl] at e
    exact zero_ne_one e
  have := Sol.finite (A := m.A) (L.baseEval y).toRingHom
  let := Fintype.ofFinite (Sol (L.baseEval y).toRingHom m.A)
  refine .of_injective hi (le_antisymm
    ((Fintype.card_le_of_injective _ hi).trans (Sol.card_le _)) ?_)
  obtain ⟨_,ht⟩ := m.injection y
  simpa using LinearMap.finrank_le_finrank_of_injective ht

instance : Algebra.Etale L.R m.A := by
  let b := Module.finBasis L.R m.A
  rw [EtaleTrace.etale_iff_discr b]
  refine Line.unit_of_eval_ne fun y => ?_
  have hs := m.splitting y
  have h := hs.reindex (Fintype.equivFinOfCardEq hs.card).symm
  change (L.baseEval y).toRingHom _ ≠ 0
  rw [h.discr b]
  exact pow_ne_zero _ ((Sol.IsSplitting.iff_isUnit_det b).mp h).ne_zero

lemma realizes :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = m.proj x := by
  let C := Cover.ofRing L m.A
  let f (x : X) : C.Pt (RingHom.id ℂ) := {
    toRingHom := m.ev x
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply ℂ L.R C]
      exact (m.ev_algebraMap x _).trans ((L.baseEval _).commutes _) }
  have hz x : C.z (f x) = m.proj x :=
    (m.ev_algebraMap x _).trans (L.baseEval_t _)
  have hz' : IsLocalHomeomorph (Subtype.val ∘ m.proj) :=
    ((isOpen_U _).isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      m.fin.covering.isLocalHomeomorph
  have hc : Continuous f :=
    (Sol.continuous_iff f).mpr fun a => (show TameFn (Subtype.val ∘ m.proj)
      (fun x => f x a) from (a : m.A).property).continuous hz'
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : m.proj x = m.proj y := Subtype.ext (by rw [← hz, ← hz,h])
      have : (⟨x,e⟩ : Pfiber m.proj (m.proj y)) = ⟨y,rfl⟩ :=
        (m.splitting _).injective (Sol.ext fun a => DFunLike.congr_fun h a)
      exact congrArg Subtype.val this
    · intro q
      let y : L.Base := C.proj _ q
      have r : C.res q = L.baseEval y := L.sol_ext (L.baseEval_t y).symm
      let q' : Sol (L.baseEval y).toRingHom m.A :=
        ⟨q.toRingHom, fun r₀ => DFunLike.congr_fun r r₀⟩
      obtain ⟨x,hx⟩ := (m.splitting y).bijective.2 q'
      exact ⟨x.val, Sol.ext fun a => DFunLike.congr_fun hx a⟩
  rw [← show C.z ∘ f = Subtype.val ∘ m.proj from funext hz] at hz'
  have ho := (hz'.of_comp (C.isLocalHomeomorph_z _) hc).isOpenMap
  exact ⟨C,IsHomeomorph.homeomorph f ⟨hc,ho,hf⟩,hz⟩

end Model

theorem exists_cover_complex (hs : Kernel.SeparatorClaim.{0}) (p : X → L.Base) (hp : FinCovering p) :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = p x :=
  Model.realizes ⟨p,hp,hs⟩

end Realization
end OAI.NumberTheory.Transcendence.Curves
end
end

end

/-!
# Riemann existence: descent

We mark finitely many points above rational bases, chosen so evaluations
give coordinates on a sufficiently large normalized piece (`W`). Topology
classifies covers with such markings by a finite set. Full faithfulness
transports this to algebra. For each pair of Galois conjugates getting the
same classification key, we thus have an isomorphism respecting markings.
These collectively give semilinear self-transformations of the original
cover; they preserve `W` and act through its marked coordinates.

The transformations have fixed field finite over the ground field (by
the key property). On the other hand the invariant subring spans the
cover (the pivot basis of `W` consists of invariants). So the invariant
subring realizes descent.
-/

@[expose] public section
noncomputable section

open Module

namespace OAI.NumberTheory.Transcendence.Curves


variable {K F V : Type*} [Field K] [Field F] [Algebra F K]

theorem li_invariants [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    {S I : Type*} (g : S → K →+* K)
    (hg : ∀ x, (∀ s, g s x = x) → x ∈ Set.range (algebraMap F K))
    (f : ∀ s, V →ₛₗ[g s] V)
    (v : I → V) (hv : ∀ s i, f s (v i) = v i)
    (h : LinearIndependent F v) : LinearIndependent K v := by
  rw [linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro t
  let P : Submodule K (t → K) := {
    carrier := {a | ∑ i : t, a i • v i = 0}
    zero_mem' := by simp
    add_mem' := by simp [add_smul, Finset.sum_add_distrib]; intros; simp [*]
    smul_mem' := by simp [mul_smul, ← Finset.smul_sum]; intros; simp [*] }
  have hs := span_fixed_coordinates g
    (fun i => (LinearMap.proj i).comp P.subtype)
    (fun x hx => Subtype.ext (funext hx)) (by
      rintro s ⟨a,ha⟩
      refine ⟨⟨fun i => g s (a i), ?_⟩, fun _ => rfl⟩
      change ∑ i : t, a i • v i = 0 at ha
      simpa [map_sum,hv] using! congrArg (f s) ha)
  have h0 : (⊤ : Submodule K P) ≤ ⊥ := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro ⟨a,ha⟩ hfix
    choose b hb using fun i => hg (a i) (fun s => hfix s i)
    have hu : ∑ i : t, b i • v i = 0 := by
      simp_rw [← IsScalarTower.algebraMap_smul K (b _), hb]
      exact ha
    refine Submodule.mem_bot _ |>.mpr (Subtype.ext (funext fun i => ?_))
    show a i = 0
    rw [← hb, Fintype.linearIndependent_iff.mp (h t) b hu i, map_zero]
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  have he : (⟨a,ha⟩ : P) = 0 := (Submodule.mem_bot _).mp (h0 trivial)
  exact congrArg (fun x => x.val i) he

variable {k : Type} [Field k] [Algebra k ℂ]

/-- The common-values field of a finite partition of Galois is finite. -/
theorem finite_field_keys {I : Type} [Finite I] (key : (ℂ ≃ₐ[k] ℂ) → I)
    (E : IntermediateField k ℂ)
    (h : ∀ σ τ, key σ = key τ → ∀ x ∈ E, σ x = τ x) : FiniteDimensional k E := by
  let G := ℂ ≃ₐ[k] ℂ
  let g (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom
  have : CharZero k := CharZero.of_module ℂ
  let f (σ : G) : (G → ℂ) →ₛₗ[g σ] (G → ℂ) := {
    toFun v τ := σ (v (σ⁻¹ * τ))
    map_add' _ _ := funext fun _ => map_add σ _ _
    map_smul' _ _ := funext fun _ => map_mul σ _ _ }
  let b := Free.chooseBasis k E
  let v : E →ₗ[k] (G → ℂ) :=
    LinearMap.pi fun σ => σ.toLinearMap.comp E.val.toLinearMap
  have hv σ x : f σ (v x) = v x := funext fun τ => σ.apply_symm_apply (τ x)
  have vi : Function.Injective v := fun _ _ e => Subtype.ext (congrFun e 1)
  have ht := li_invariants g (fun x => (Fields.fixed_iff k x).mp) f
    _ (fun σ i => hv σ (b i)) (b.linearIndependent.map' v (LinearMap.ker_eq_bot.mpr vi))
  let u (x : E) (i : I) : ℂ := Function.invFun key i x
  let T : (I → ℂ) →ₗ[ℂ] G → ℂ := LinearMap.pi fun σ => LinearMap.proj (key σ)
  have hu (x : E) : T (u x) = v x :=
    funext fun σ => h _ σ (Function.invFun_eq ⟨σ,rfl⟩) _ x.property
  simp_rw [← hu] at ht
  have : LinearIndependent ℂ (fun i => u (b i)) := .of_comp T ht
  have := this.finite
  exact Module.Finite.of_basis b

namespace Cover

variable {L : Line k} {M : Line ℂ}

open scoped TensorProduct in
lemma descend_algebra (e : Line.Change (algebraMap k ℂ) L M)
    {D : Type} [CommRing D] [Algebra L.R D] [Algebra k D] [IsScalarTower k L.R D]
    {A : Cover M} (f : D →+* A) (hf : IsChange (algebraMap k ℂ) f)
    (he : ∀ r, f (algebraMap L.R D r) = algebraMap M.R A (e.hom r)) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := e.hom.toAlgebra
  have hc : IsChange (algebraMap L.R M.R) f := e.isChange.of_vertical hf he
  have hb : IsChange (algebraMap k L.R) (algebraMap ℂ M.R) := isChange_base e
  have : Module.Free L.R M.R := Module.Free.of_basis (hb.basis (Free.chooseBasis k ℂ))
  have : Module.Finite M.R (M.R ⊗[L.R] D) :=
    .equiv hc.tensorEquiv.symm.toLinearEquiv
  have : Algebra.Etale M.R (M.R ⊗[L.R] D) := .of_equiv hc.tensorEquiv.symm
  have : Module.Finite L.R D := .of_finite_tensorProduct_of_faithfullyFlat M.R
  have : Algebra.Etale L.R D := .of_etale_tensorProduct_of_faithfullyFlat M.R
  exact ⟨Cover.ofRing L D, ⟨⟨f,e,hc⟩⟩⟩

lemma descend_invariants (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {S : Type*} (g : S → ℂ →+* ℂ)
    (hg : ∀ x, (∀ s, g s x = x) ↔ x ∈ Set.range (algebraMap k ℂ))
    (t : ∀ s, Change (g s) A A)
    (hs : Submodule.span M.R {x | ∀ s, t s x = x} = ⊤) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := Algebra.compHom A e.hom
  let := Algebra.compHom A (algebraMap k ℂ)
  have : IsScalarTower k ℂ A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L.R A :=
    .of_algebraMap_eq fun x => by
      change algebraMap ℂ A _ = algebraMap M.R A (e.hom _)
      rw [e.hom_base, ← IsScalarTower.algebraMap_apply ℂ M.R]
  let D : Subalgebra L.R A := {
    carrier := {x | ∀ s, t s x = x}
    add_mem' := fun hx hy s => by rw [map_add,hx s,hy s]
    mul_mem' := fun hx hy s => by rw [map_mul,hx s,hy s]
    algebraMap_mem' := fun r s => by
      have h : (t s).line.hom.comp e.hom = e.hom :=
        L.hom_ext (fun x => by simp [(hg _).mpr ⟨x,rfl⟩]) (by simp)
      exact ((t s).map_L _).trans (congrArg _ (DFunLike.congr_fun h r)) }
  let b := Free.chooseBasis k D
  let v := D.val.toLinearMap.restrictScalars k
  have hi : LinearIndependent ℂ (v ∘ b) :=
    li_invariants g (fun x => (hg x).mp) (fun s => (t s).isBC.linearMap)
      _ (fun s i => (b i).property s) (b.linearIndependent.map' v
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  let P := Submodule.span ℂ (Set.range (v ∘ b))
  have hD : ∀ x : D, v x ∈ P := by
    have h : (⊤ : Submodule k D) ≤ Submodule.comap v (P.restrictScalars k) := by
      rw [← b.span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩)
    exact fun _ => h trivial
  have hp : ⊤ ≤ P := by
    intro x hx; clear hx
    have hx := hs.ge (Set.mem_univ x)
    suffices ∀ r : M.R, r • x ∈ P by simpa using this 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => exact fun r => by rw [smul_add]; exact P.add_mem (hx r) (hy r)
    | smul _ _ _ hx => exact fun r => by rw [smul_smul]; exact hx _
    | mem x hx =>
      intro r
      induction r using e.isChange.induction with
      | add _ _ hr hs => rw [add_smul]; exact P.add_mem hr hs
      | smul c r =>
        rw [smul_assoc]
        apply P.smul_mem
        have he : v (r • (⟨x,hx⟩ : D)) = e.hom r • x := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        exact he ▸ hD _
  let w : D →ₛₗ[algebraMap k ℂ] A :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun c x => by rw [map_smul, IsScalarTower.algebraMap_smul] }
  refine descend_algebra e D.val.toRingHom (IsBC.isChange ?_) (fun _ => rfl)
  exact IsBC.of_basis b (.mk hi hp) w fun i => by rw [Basis.coe_mk]; rfl

end Cover

lemma finite_marked_keys [FreeLine] {S : Finset ℂ} {G J : Type} [Finite J]
    {X : G → Type} [∀ i, TopologicalSpace (X i)]
    (p : ∀ i, X i → U S) (hp : ∀ i, FinCovering (p i))
    (d : ℕ) (hd : ∀ i x, Nat.card (Pfiber (p i) x) = d)
    (y : J → U S) (q : ∀ i, J → X i) (hq : ∀ i j, p i (q i j) = y j) :
    ∃ I : Type, Finite I ∧ ∃ key : G → I, ∀ i k, key i = key k →
      ∃ f : X i ≃ₜ X k, (∀ x, p k (f x) = p i x) ∧ ∀ j, f (q i j) = q k j := by
  classical
  obtain ⟨b⟩ := FreeLine.basis_U S
  let x := toU S 0
  let t i := Covering.action (hp i).covering
  let e i : Pfiber (p i) x ≃ Fin d :=
    have := (hp i).finite x
    letI := Fintype.ofFinite (Pfiber (p i) x)
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hd])
  let ρ i := (Equiv.permCongrHom (e i)).toMonoidHom.comp ((t i).loops x)
  let m i j : Pfiber (p i) (y j) := ⟨q i j,hq i j⟩
  let label i j := e i ((t i).act (direct _ _) (m i j))
  refine ⟨_, ?_, fun i => (fun s => ρ i (.fromPath (b.gen x s)), label i), ?_⟩
  · infer_instance
  intro i k hik
  have he : ρ i = ρ k := b.hom_ext (congrFun (congrArg Prod.fst hik))
  let w := (e i).trans (e k).symm
  obtain ⟨a,ha⟩ := (t i).isoOfLoops (t k) w (by
    intro γ z
    have h := DFunLike.congr_fun
      (DFunLike.congr_fun he (FundamentalGroup.fromPath γ)) (e i z)
    change e i ((t i).act γ ((e i).symm (e i z))) = e k ((t k).act γ (w z)) at h
    rw [(e i).symm_apply_apply] at h
    exact ((e k).eq_symm_apply).mpr h.symm)
  obtain ⟨f, hf, hf'⟩ := Covering.exists_homeo (hp i).covering (hp k).covering a
  refine ⟨f,hf, fun j => (hf' _ (m i j)).trans (congrArg Subtype.val (show _ = m k j from ?_))⟩
  change a.e _ (m i j) = m k j
  apply ((t k).act (direct _ x)).injective
  rw [a.commutes, ha]
  exact (e k).symm_apply_eq.mpr (congrFun (congrArg Prod.snd hik) j)

namespace Cover

local notation "G" => ℂ ≃ₐ[k] ℂ
local notation "ι" => RingHom.id ℂ

abbrev AutHom (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom

variable {M : Line ℂ}

lemma twist_point {A B : Cover M} {σ : G} (t : Change (AutHom σ) A B) (x : A.Pt ι) :
    ∃ y : B.Pt ι, ∀ a, y (t a) = σ (x a) :=
  ⟨(t.pt ι).symm (x.map (AutHom σ)), t.pt_symm_apply ι _⟩

lemma twist_keys [FreeLine] (L : Line k) (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {J : Type} [Finite J] (x : J → A.Pt ι)
    (hx : ∀ j, A.z (x j) ∈ Set.range (algebraMap k ℂ)) :
    ∃ I : Type, Finite I ∧ ∃ key : G → I, ∀ σ τ, key σ = key τ →
      ∃ t : Change (AutHom (τ⁻¹ * σ)) A A, ∀ j a, x j (t a) = (τ⁻¹ * σ) (x j a) := by
  let d (σ : G) := e.of_factor e (AutHom σ) (DFunLike.ext _ _ σ.commutes)
  let B σ := A.mapTo (d σ)
  let u σ : Change _ A (B σ) := A.changeTo (d σ)
  choose q hq using fun σ j => twist_point (u σ) (x j)
  obtain ⟨I,hI,key,h⟩ := finite_marked_keys (fun σ => (B σ).proj ι)
    (fun σ => (B σ).proj_finCovering ι) A.deg
    (fun σ z => ((B σ).card_fiber_proj ..).trans (u σ).deg)
    (fun j => A.proj ι (x j)) q (by
      intro σ j
      apply Subtype.ext
      change q σ j (B σ).t = x j A.t
      obtain ⟨a,ha : _ = x j A.t⟩ := hx j
      rw [← (u σ).map_t, hq, ← ha, AlgEquiv.commutes])
  refine ⟨I,hI,key,fun σ τ hστ => ?_⟩
  obtain ⟨f,hz,hq'⟩ := h τ σ hστ.symm
  obtain ⟨v,hv⟩ := exists_equiv_of_full f (fun z => congrArg Subtype.val (hz z))
    fun g hg hg' => (existsUnique_pull g hg hg').exists
  let w := (u τ).ofFactor (Change.id A) (AutHom τ⁻¹)
    (DFunLike.ext _ _ τ.symm_apply_apply)
  refine ⟨w.comp ((Change.ofEquiv v).comp (u σ)), fun j a => ?_⟩
  change x j (w (v (u σ a))) = τ.symm (σ (x j a))
  have hw b : x j (w b) = τ.symm (q τ j b) := by
    obtain ⟨r,rfl⟩ := (u τ).surjective τ.surjective b
    unfold w
    rw [Change.ofFactor_apply, hq τ j r, τ.symm_apply_apply]; rfl
  rw [hw, ← hq, ← hq', ← hv]
  rfl

theorem descend_finite [FreeLine] (L : Line k)
    (e : Line.Change (algebraMap k ℂ) L M) (A : Cover M) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∃ B : Cover (L.map (algebraMap k E)), Nonempty (Change (algebraMap E ℂ) B A) := by
  classical
  have : CharZero k := CharZero.of_module ℂ
  let n : ℤ := (Finset.univ.sup A.frame.wt : ℕ)
  let X := {p : A.Pt ι // A.z p ∈ Set.range (algebraMap k ℂ)}
  let f (p : X) : Module.Dual ℂ (A.W n) := {
    toFun a := p.val a.val
    map_add' _ _ := map_add _ _ _
    map_smul' c a := by
      change p.val (c • a.val) = c * _
      rw [Algebra.smul_def, map_mul, Sol.commutes]; rfl }
  have := A.finite_W n
  obtain ⟨b,x,hb⟩ := exists_basis_pivot f (fun a h => Subtype.ext (by
    refine A.eq_of_eval ι (Set.infinite_range_of_injective (algebraMap k ℂ).injective) ?_
    intro p hp
    exact (h ⟨p,hp⟩).trans (map_zero p).symm))
  change ∀ a i, b.repr a i = (x i).val a.val at hb
  obtain ⟨I,hI,key,h⟩ := twist_keys L e A (fun j => (x j).val) (fun j => (x j).property)
  let S := {p : (G) × (G) // key p.1 = key p.2}
  let g (s : S) := s.val.2⁻¹ * s.val.1
  choose t ht using (fun s : S => h _ _ s.property)
  let E : IntermediateField k ℂ := {
    carrier := {z | ∀ s, g s z = z}
    add_mem' := fun ha hb s => by rw [map_add,ha s,hb s]
    mul_mem' := fun ha hb s => by rw [map_mul,ha s,hb s]
    algebraMap_mem' := fun x s => (g s).commutes x
    inv_mem' := fun _ ha s => by rw [map_inv₀,ha s] }
  refine ⟨E,finite_field_keys key E (fun σ τ he z hz => ?_), ?_⟩
  · have h : τ.symm (σ z) = z := hz ⟨⟨σ,τ⟩,he⟩
    rw [← τ.apply_symm_apply (σ z), h]
  refine descend_invariants ((L.change _).of_factor e (algebraMap E ℂ) rfl)
    A (fun s => AutHom (g s)) (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by
      rintro ⟨z,rfl⟩; exact z.property⟩) t ?_
  have inv i s : t s (b i).val = (b i).val := by
    have he : (⟨_, (t s).W_iff.mpr (b i).property⟩ : A.W n) = b i := by
      apply b.repr.injective
      ext j
      rw [hb, ht, ← hb]
      simp [Finsupp.single_apply]
    exact congrArg Subtype.val he
  let P := Submodule.span M.R {a | ∀ s, t s a = a}
  have hsub : (⊤ : Submodule ℂ (A.W n)) ≤
      Submodule.comap (A.W n).subtype (P.restrictScalars ℂ) := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact show (b i).val ∈ P from Submodule.subset_span (inv i)
  apply top_unique
  rw [← A.frame.toBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have hw : (A.frame.wt i : ℤ) ≤ n :=
    Int.ofNat_le.mpr (Finset.le_sup (f := A.frame.wt) (Finset.mem_univ i))
  exact hsub (show (⟨_,A.W_mono hw (A.frame.mem_W i)⟩ : A.W n) ∈ (⊤ : Submodule ℂ _) from trivial)

end Cover

theorem Cover.RET.assemblyStep [FreeLine] (hs : Kernel.SeparatorClaim.{0}) : Cover.RET where
  full := Cover.existsUnique_pull
  ess_surj_finite {F} _ _ L {X} _ p hp hf := by
    let M := L.map (algebraMap F ℂ)
    have h : L.poles (algebraMap F ℂ) = M.poles (RingHom.id ℂ) := (L.poles_map (algebraMap F ℂ) (RingHom.id ℂ)).symm
    revert p
    rw [h]
    intro p hp hf
    obtain ⟨A,f,hf⟩ := Realization.exists_cover_complex M hs p ⟨hp,hf⟩
    obtain ⟨E,hE,B,⟨t⟩⟩ := A.descend_finite L (L.change _)
    exact ⟨E,hE,B,f.trans (t.homeo rfl),fun x => (t.z_homeo rfl _).trans (hf x)⟩

end OAI.NumberTheory.Transcendence.Curves
