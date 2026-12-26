/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Integrals/Basic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Azurite.Theory.Schanuel.Geo.Analytic.Models
public import Azurite.Theory.Schanuel.Geo.An.Sol
public import Azurite.Theory.Schanuel.Curves.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Topology.Subpath
public import Azurite.Theory.Schanuel.Geo.Analytic.Chart
import Mathlib.Analysis.Complex.HasPrimitives
public import Azurite.Theory.Schanuel.Curves.Integrals.OneForm

set_option linter.all false -- as in the upstream build

section

/-!
# Monodromy from local solution systems

A predicate on functions, with existence and uniqueness of solutions with any given
initial value on basis opens, defines transport along path classes.
This is a small wrapper around `IsCoveringMap.monodromy`; the caller need not set up
bundles explicitly.

Used below for iterated integrals on curves.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace LocalSolve

variable {X : Type*} {S : X → Type*}

/-- A domain where values correspond bijectively to solutions.
Functions are total, but uniqueness refers only to the domain. -/
structure IsDomain (ok : (∀ x, S x) → X → Prop) (U : Set X) : Prop where
  existence : ∀ x ∈ U, ∀ s : S x, ∃ f, (∀ y ∈ U, ok f y) ∧ f x = s
  uniqueness : ∀ {f g}, (∀ y ∈ U, ok f y) → (∀ y ∈ U, ok g y) →
    ∀ x ∈ U, f x = g x → ∀ y ∈ U, f y = g y

end LocalSolve

/-- A notion of local solutions, valued in `S`, giving a local system.
We only need the predicate `ok` and a strong enough existence/uniqueness property.
Users should choose arbitrary values outside the solution domain; this total-function
representation is intended for applications where each `S x` is nonempty. -/
structure LocalSolve (X : Type*) [TopologicalSpace X] (S : X → Type*) where
  ok : (∀ x, S x) → X → Prop
  domains : ∀ x U, IsOpen U → x ∈ U →
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ LocalSolve.IsDomain ok V

namespace LocalSolve

variable {X : Type*} [TopologicalSpace X] {S : X → Type*}
  (P : LocalSolve X S) {x y z : X} {U V : Set X} {f g : (x : X) → S x}

/-- Two solutions agreeing at a point agree nearby. -/
theorem eventually_eq (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) (hg : ∀ y ∈ U, P.ok g y)
    (hx : x ∈ U) (he : f x = g x) : ∀ᶠ y in 𝓝 x, f y = g y := by
  obtain ⟨V, hxV, hV, hVU, h⟩ := P.domains x U hU hx
  exact Filter.eventually_of_mem (hV.mem_nhds hxV)
    (h.uniqueness (fun y hy => hf y (hVU hy)) (fun y hy => hg y (hVU hy)) x hxV he)

/-- Étale space of solutions. -/
structure Space (P : LocalSolve X S) where
  base : X
  val : S base

/-- Projection. -/
def proj : P.Space → X := Space.base

/-- Graph of a function. -/
def graph (f : ∀ x, S x) (x : X) : P.Space := ⟨x, f x⟩

instance : TopologicalSpace P.Space where
  IsOpen W := ∀ (U : Set X), IsOpen U → ∀ f, (∀ y ∈ U, P.ok f y) →
    ∀ x ∈ U, P.graph f x ∈ W → ∀ᶠ y in 𝓝 x, P.graph f y ∈ W
  isOpen_univ := by simp
  isOpen_inter _ _ hw hw' _ hu _ hf _ hx h :=
    (hw _ hu _ hf _ hx h.1).and (hw' _ hu _ hf _ hx h.2)
  isOpen_sUnion _ h _ hu _ hf _ hx := by
    rintro ⟨s, hs, hxs⟩
    exact (h s hs _ hu _ hf _ hx hxs).mono fun _ hh => ⟨s, hs, hh⟩

theorem proj_continuous : Continuous P.proj := by
  apply continuous_def.2
  intro W hW U _ f _ x _ hx
  exact hW.mem_nhds hx

theorem graph_continuous (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    ContinuousOn (P.graph f) U := by
  rw [hU.continuousOn_iff]
  intro x hx
  rw [continuousAt_def]
  intro W hW
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hW
  exact (hV U hU f hf x hx hxV).mono fun _ hh => hVW hh

theorem graph_open (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpen (P.graph f '' U) := by
  rintro V hV g hg x hx ⟨y, hy, h⟩
  have e : y = x := congrArg P.proj h
  subst y
  have hxfg : f x = g x := by simpa [graph] using h
  have he := P.eventually_eq (hU.inter hV)
    (fun y hy => hf y hy.1) (fun y hy => hg y hy.2) ⟨hy, hx⟩ hxfg
  filter_upwards [hU.mem_nhds hy, he] with y hy hef
  exact ⟨y, hy, by simp [graph, hef]⟩

theorem graph_isOpenMap (hU : IsOpen U) (hf : ∀ y ∈ U, P.ok f y) :
    IsOpenMap (fun x : U => P.graph f x) := by
  intro V hV
  rw [← image_image]
  exact P.graph_open (hU.isOpenMap_subtype_val V hV)
    (by rintro _ ⟨x, _, rfl⟩; exact hf x x.property)

private lemma isOpenMap_pair {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h : A × B → C) (hh : ∀ b, IsOpenMap fun a => h (a, b)) :
    IsOpenMap h := by
  intro U hU
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨⟨a, b⟩, ha, rfl⟩
  have hopen : IsOpen ((fun a => h (a, b)) '' ((fun a => (a, b)) ⁻¹' U)) :=
    hh b _ (hU.preimage (continuous_id.prodMk continuous_const))
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨a, ha, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨(u, b), hu, rfl⟩

theorem covering : IsCoveringMap P.proj := by
  intro x
  obtain ⟨U, hx, hU, _, h⟩ := P.domains x univ isOpen_univ (mem_univ x)
  choose f hf hinit using h.existence x hx
  let j : U × S x → P.proj ⁻¹' U :=
    fun (y, s) => ⟨P.graph (f s) y, y.property⟩
  have hbij : Function.Bijective j := by
    constructor
    · rintro ⟨y, s⟩ ⟨z, t⟩ he
      have eq : y = z := Subtype.ext (congrArg (P.proj ∘ Subtype.val) he)
      subst z
      have eq : f s y = f t y := by simpa [j, graph] using he
      have eq := h.uniqueness (hf s) (hf t) y y.property eq x hx
      simpa [hinit] using eq
    · rintro ⟨⟨y, t⟩, hy⟩
      obtain ⟨g, hg, hgy⟩ := h.existence y hy t
      refine ⟨(⟨y, hy⟩, g x), Subtype.ext ?_⟩
      change P.graph (f (g x)) y = _
      have eq := h.uniqueness (hf (g x)) hg x hx (hinit _) y hy
      simp [graph, eq, hgy]
  let : TopologicalSpace (S x) := ⊥
  have : DiscreteTopology (S x) := ⟨rfl⟩
  have hc : Continuous j := continuous_prod_of_discrete_right.2 fun s =>
    (P.graph_continuous hU (hf s)).domRestrict.subtype_mk _
  have ho : IsOpenMap j := isOpenMap_pair _ fun s =>
    (P.graph_isOpenMap hU (hf s)).subtype_mk _
  let e := (Equiv.ofBijective j hbij).toHomeomorphOfContinuousOpen hc ho
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S x)
  refine ⟨inferInstance, U, hx, hU, hU.preimage P.proj_continuous, e.symm, ?_⟩
  intro t
  obtain ⟨a, rfl⟩ := e.surjective t
  rw [e.symm_apply_apply]
  rfl

def fiber (x : X) : S x ≃ P.proj ⁻¹' {x} :=
  Equiv.ofBijective (fun s => ⟨⟨x, s⟩, rfl⟩) <| by
    constructor
    · intro a b he
      have h := congrArg Subtype.val he
      exact eq_of_heq (Space.mk.inj h).2
    · rintro ⟨⟨y, s⟩, hy⟩
      change y = x at hy
      subst y
      exact ⟨s, rfl⟩

/-- Transport of solution values along a homotopy class. -/
def transport (p : Path.Homotopic.Quotient x y) : S x ≃ S y :=
  (P.fiber x).trans ((Equiv.ofBijective _ (P.covering.monodromy_bijective p)).trans
    (P.fiber y).symm)

theorem fiber_transport (p : Path.Homotopic.Quotient x y) (s : S x) :
    P.fiber y (P.transport p s) = P.covering.monodromy p (P.fiber x s) := by simp [transport]

@[simp]
theorem transport_refl (x : X) (s : S x) :
    P.transport (.refl x) s = s := (P.fiber x).injective <| by
  rw [P.fiber_transport, P.covering.monodromy_refl, id_eq]

theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (s : S x) :
    P.transport (p.trans q) s = P.transport q (P.transport p s) :=
  (P.fiber z).injective <| by
    rw [P.fiber_transport, P.covering.monodromy_trans_apply, P.fiber_transport, P.fiber_transport]

/-- On any path staying in the domain of a solution, transport recovers the solution. -/
theorem transport_solution (p : Path x y) (hU : IsOpen U) (hp : ∀ t, p t ∈ U)
    (hf : ∀ y ∈ U, P.ok f y) : P.transport (.mk p) (f x) = f y := by
  let q : Path (P.graph f x) (P.graph f y) :=
    p.map' <| (P.graph_continuous hU hf).mono (by rintro _ ⟨t, rfl⟩; exact hp t)
  apply (P.fiber y).injective
  rw [P.fiber_transport]
  apply P.covering.monodromy_eq_of_map_eq (.mk q)
  erw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

end LocalSolve
end OAI.NumberTheory.Transcendence.Curves
end
end

end

section

/-!
# Differentiating functions on path classes

Analytic continuation naturally lives on path classes (the universal cover).
Instead of topologizing a universal cover we use predicates about functions
on path classes directly.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  {x y z : C}

/-- A function of paths with fixed source `x`. -/
abbrev PathFn (x : C) (A : Type*) := ∀ ⦃y : C⦄, πpath x y → A

variable {A B : Type*} {F : PathFn x A} {g : C → A} {γ : πpath x y}

/-- Near the end of the path, `F` is represented by the function `g` on the base,
for short continuations. -/
def Continues (F : PathFn x A) (γ : πpath x y) (g : C → A) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ ⦃z : C⦄ (p : Path y z), (∀ t, p t ∈ U) → F (γ.trans (.mk p)) = g z

namespace Continues

theorem self (h : Continues F γ g) : g y = F γ := by
  obtain ⟨U, hU, h⟩ := h
  have := (h (Path.refl y) (fun _ => mem_of_mem_nhds hU)).symm
  simpa using this

theorem congr (h : Continues F γ g) {g' : C → A} (e : g =ᶠ[𝓝 y] g') :
    Continues F γ g' := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, inter_mem hU e, fun z p hp =>
    (h p (fun t => (hp t).1)).trans ?_⟩
  simpa using (hp 1).2

theorem comp (h : Continues F γ g) (f : A → B) :
    Continues (fun _ δ => f (F δ)) γ (fun x => f (g x)) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U, hU, fun _ p hp => congrArg f (h p hp)⟩

theorem comp₂ {E : Type*} {F' : PathFn x B} {g' : C → B}
    (h : Continues F γ g) (h' : Continues F' γ g') (f : A → B → E) :
    Continues (fun _ δ => f (F δ) (F' δ)) γ (fun x => f (g x) (g' x)) := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  exact ⟨U ∩ V, inter_mem hU hV, fun _ p hp =>
    congrArg₂ f (h p (fun t => (hp t).1)) (h' p (fun t => (hp t).2))⟩

theorem unique [LocallyPathConnectedSpace C] {g' : C → A}
    (h : Continues F γ g) (h' : Continues F γ g') :
    g =ᶠ[𝓝 y] g' := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨V, hV, h'⟩ := h'
  filter_upwards [pathComponentIn_mem_nhds (inter_mem hU hV)] with z hz
  obtain ⟨p, hp⟩ := hz
  exact (h p (fun t => (hp t).1)).symm.trans (h' p (fun t => (hp t).2))

theorem propagate (h : Continues F γ g) :
    ∃ U ∈ 𝓝 y, ∀ ⦃z⦄ (p : Path y z), (∀ t, p t ∈ U) →
      Continues F (γ.trans (.mk p)) g := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨U, hUV, hU, hy⟩ := mem_nhds_iff.mp hV
  refine ⟨U, hU.mem_nhds hy, fun z p hp =>
    ⟨U, hU.mem_nhds (by simpa using hp 1), fun t q hq => ?_⟩⟩
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
  apply h
  rw [← range_subset_iff, Path.trans_range]
  exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq) |>.trans hUV

theorem exists_eventually [LocallyPathConnectedSpace C] (h : Continues F γ g) :
    ∀ᶠ z in 𝓝 y, ∃ δ : πpath y z, Continues F (γ.trans δ) g := by
  obtain ⟨U, hU, hu⟩ := h.propagate
  filter_upwards [pathComponentIn_mem_nhds hU] with z hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨_, hu p hp⟩

end Continues

section

variable {T : Type*} [TopologicalSpace T] {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}

/-- Continuity in branch coordinates: as the endpoint varies, our paths vary only
by a small path near this endpoint. -/
def BranchAt (p : T → C) (q : ∀ t, πpath x (p t)) (t : T) : Prop :=
  ∀ U ∈ 𝓝 (p t), ∀ᶠ s in 𝓝 t, ∃ r : Path (p t) (p s),
    (∀ u, r u ∈ U) ∧ q s = (q t).trans (.mk r)

theorem Continues.branch (h : Continues F (q t) g) (hq : BranchAt p q t) :
    ∀ᶠ s in 𝓝 t, F (q s) = g (p s) := by
  obtain ⟨U, hU, hu⟩ := h
  filter_upwards [hq U hU] with s hs
  obtain ⟨r, hr, eq⟩ := hs
  rw [eq, hu r hr]

theorem BranchAt.comp {S : Type*} [TopologicalSpace S] {f : S → T} {s}
    (hq : BranchAt p q (f s)) (hf : ContinuousAt f s) :
    BranchAt (p ∘ f) (fun s => q (f s)) s :=
  fun U hU => hf.tendsto.eventually (hq U hU)

end

open unitInterval

theorem branchAt_subpath (p : Path x y) (a t : I) :
    BranchAt p (fun s => .mk (p.subpath a s)) t := by
  intro U hU
  have hc : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), p.subpath t s u ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto (t, u)).eventually (by simpa [Path.subpath_self] using hU)
  filter_upwards [h] with s hs
  refine ⟨p.subpath t s, fun u => hs u trivial, ?_⟩
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩).symm

/-- It suffices to consider paths of the form `p.subpath 0 1`. -/
@[elab_as_elim]
theorem full_subpath_induction {motive : ∀ {x y : C}, Path x y → Prop}
    (h : ∀ ⦃x y⦄ (p : Path x y), motive (p.subpath 0 1)) (p : Path x y) : motive p := by
  have step : ∀ {a b} (hx : a = x) (hy : b = y), motive (p.cast hx hy) → motive p := by
    rintro _ _ rfl rfl; exact id
  have := h p
  rw [Path.subpath_zero_one] at this
  exact step _ _ this

theorem PathFn.constant
    (h : ∀ ⦃y⦄ (γ : πpath x y), Continues F γ (fun _ => F γ)) :
    F γ = F (.refl x) := by
  induction γ using Path.Homotopic.Quotient.ind with
  | _ p =>
    induction p using full_subpath_induction with
    | _ p =>
      have hl : IsLocallyConstant (fun t => F (.mk (p.subpath 0 t))) :=
        (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
          (h _).branch (branchAt_subpath p 0 t)
      simpa [Path.subpath_self] using hl.apply_eq_of_preconnectedSpace 1 0

variable [Plots C]

/-- Differentiating at a path. The derivative is specified as a function on plots. -/
def HasPathDerivAt (F : PathFn x ℂ) (γ : πpath x y) (ω : (ℂ → C) → ℂ → ℂ) : Prop :=
  ∃ g, Continues F γ g ∧ ∀ ⦃p z⦄, p z = y → HolAt p z →
    HasDerivAt (fun t => g (p t)) (ω p z) z

namespace HasPathDerivAt

variable {F G : PathFn x ℂ} {ω η : (ℂ → C) → ℂ → ℂ}

protected theorem congr (h : HasPathDerivAt F γ ω)
    (he : ∀ p z, p z = y → HolAt p z → ω p z = η p z) : HasPathDerivAt F γ η := by
  obtain ⟨g, hg, d⟩ := h
  exact ⟨g, hg, fun p z e hp => he p z e hp ▸ d e hp⟩

protected theorem const (γ : πpath x y) (c : ℂ) :
    HasPathDerivAt (fun _ _ => c) γ (fun _ _ => 0) :=
  ⟨fun _ => c, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun _ _ _ _ => hasDerivAt_const ..⟩

protected theorem add (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ + G δ) γ (fun p z => ω p z + η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· + ·), fun _ _ e hp => (dg e hp).add (df e hp)⟩

protected theorem sub (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ - G δ) γ (fun p z => ω p z - η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  exact ⟨_, hg.comp₂ hf (· - ·), fun _ _ e hp => (dg e hp).sub (df e hp)⟩

protected theorem mul (h : HasPathDerivAt F γ ω) (k : HasPathDerivAt G γ η) :
    HasPathDerivAt (fun _ δ => F δ * G δ) γ (fun p z => ω p z * G γ + F γ * η p z) := by
  obtain ⟨g, hg, dg⟩ := h
  obtain ⟨f, hf, df⟩ := k
  refine ⟨_, hg.comp₂ hf (· * ·), fun p z e hp => ?_⟩
  simpa only [e, hf.self, hg.self] using! (dg e hp).mul (df e hp)

protected theorem mul_const (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => F δ * c) γ (fun p z => ω p z * c) := by
  simpa using h.mul (.const γ c)

protected theorem const_mul (h : HasPathDerivAt F γ ω) (c : ℂ) :
    HasPathDerivAt (fun _ δ => c * F δ) γ (fun p z => c * ω p z) := by
  simpa using (HasPathDerivAt.const γ c).mul h

protected theorem sum {ι : Type*} {F : ι → PathFn x ℂ} {ω : ι → (ℂ → C) → ℂ → ℂ}
    {s : Finset ι} (h : ∀ i ∈ s, HasPathDerivAt (F i) γ (ω i)) :
    HasPathDerivAt (fun _ δ => ∑ i ∈ s, F i δ) γ (fun p z => ∑ i ∈ s, ω i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .const ..
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem deriv [LocallyPathConnectedSpace C] (h : HasPathDerivAt F γ ω)
    {g : C → ℂ} (hg : Continues F γ g)
    {p : ℂ → C} {t} (hp : HolAt p t) (e : p t = y) :
    HasDerivAt (fun u => g (p u)) (ω p t) t := by
  obtain ⟨f, hf, df⟩ := h
  apply (df e hp).congr_of_eventuallyEq
  exact hp.continuousAt.tendsto.eventually (e ▸ hg.unique hf)

theorem branch {p : ℂ → C} {q : ∀ t, πpath x (p t)} {t : ℂ}
    (h : HasPathDerivAt F (q t) ω) (hp : HolAt p t) (hq : BranchAt p q t) :
    HasDerivAt (fun u => F (q u)) (ω p t) t := by
  obtain ⟨g, hg, d⟩ := h
  exact (d rfl hp).congr_of_eventuallyEq (hg.branch hq)

theorem along {δ : πpath y z} (h : HasPathDerivAt F (γ.trans δ) ω) :
    HasPathDerivAt (fun _ p => F (γ.trans p)) δ ω := by
  obtain ⟨g, ⟨U, hU, c⟩, d⟩ := h
  exact ⟨g, ⟨U, hU, fun _ p hp => by
    beta_reduce
    rw [← Path.Homotopic.Quotient.trans_assoc, c p hp]⟩, d⟩

end HasPathDerivAt
end OAI.NumberTheory.Transcendence.Curves
end
end

end

/-!
# Iterated integrals on complex curves

Via analytic continuation and the initial value problem for iterated integrals.
Reverse chronological convention: the leading letter is integrated **last**.
We only need the definition on spaces with complex curve charts; to keep the
chart existence proof out of types, we specify arbitrary values elsewhere.

* `iteratedIntegral`: a complex number attached to a path class and a list of
  holomorphic 1-forms.
* `iteratedIntegral_deriv`: the key characterization by differentiation.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic

/-- A (not necessarily connected) complex analytic curve. Here we only require
a cover by charts, without any countability or separation hypothesis. -/
class IsAnalyticCurve (C : Type*) [TopologicalSpace C] [Plots C] : Prop where
  charts (x : C) : ∃ e : Chart C ℂ, x ∈ e.source

variable {C : Type*} [TopologicalSpace C] [Plots C]

instance : IsAnalyticCurve ℂ := ⟨fun _ => ⟨RegChart.refl .., mem_univ _⟩⟩

theorem isAnalyticCurve_iff : IsAnalyticCurve C ↔ PureDim C 1 := by
  constructor
  · intro h x
    obtain ⟨e, hx⟩ := h.charts x
    exact (e.hasDim_iff hx).mp (pureDim_complex _)
  · intro h
    constructor
    intro x
    obtain ⟨e, hx⟩ := h x
    obtain ⟨L : Cn 1 ≃L[ℂ] ℂ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (𝕜 := ℂ) (E := Cn 1) (F := ℂ) (by simp [Cn])
    refine ⟨e.trans (Chart.ofCLE L), ?_⟩
    simpa using hx

namespace IsAnalyticCurve

theorem of_isOpen [h : IsAnalyticCurve C] {U : Set C} (hU : IsOpen U) :
    IsAnalyticCurve U :=
  isAnalyticCurve_iff.mpr ((isAnalyticCurve_iff.mp h).subtype hU)

variable [IsAnalyticCurve C]

/-- Neighborhood basis of charts mapping onto open disks. -/
theorem disk (x : C) {U : Set C} (hU : U ∈ 𝓝 x) :
    ∃ (e : Chart C ℂ) (r : ℝ), x ∈ e.source ∧ e.source ⊆ U ∧
      e.target = Metric.ball (e x) r := by
  obtain ⟨f, hx⟩ := charts x
  have hf : f.target ∩ (f.symm ⁻¹' U) ∈ 𝓝 (f x) := inter_mem
    (f.open_target.mem_nhds (f.map_source hx))
    ((f.symm.continuousAt (f.map_source hx)) (by rwa [f.left_inv hx]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨(f.symm.restr (Metric.ball (f x) r)).symm, r, ?_, ?_, ?_⟩
  · simpa [Metric.isOpen_ball.interior_eq] using And.intro hx hr
  · simp only [RegChart.symm_source, RegChart.restr_target, RegChart.symm_target,
      RegChart.symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy, hfy⟩
    have : f.symm (f y) ∈ U := (h hfy).2
    rwa [f.left_inv hy] at this
  · simp only [RegChart.symm_target, RegChart.restr_source,
      Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)

theorem locally : LocallyPathConnectedSpace C := by
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩⟩
  · obtain ⟨e, _, hx, hsub, ht⟩ := disk x hU
    refine ⟨e.source, ⟨e.open_source.mem_nhds hx, ?_⟩, hsub⟩
    have he : Convex ℝ e.target := ht ▸ convex_ball ..
    have := (he.isPathConnected ⟨_, e.map_source hx⟩).image' e.symm.regOn.continuousOn
    rw [← show _ = e.source from e.symm.image_source_eq_target]; exact this
  · rintro ⟨_, ⟨h, _⟩, h'⟩
    exact mem_of_superset h h'

end IsAnalyticCurve

theorem chart_const {e : Chart C ℂ} (hc : IsPreconnected e.target)
    {g : C → ℂ}
    (hd : ∀ (p : ℂ → C) z, p z ∈ e.source → HolAt p z →
      HasDerivAt (fun t => g (p t)) 0 z)
    {x y : C} (hx : x ∈ e.source) (hy : y ∈ e.source) :
    g x = g y := by
  have h : ∀ z ∈ e.target, HasDerivAt (fun t => g (e.symm t)) 0 z :=
    fun _ hz => hd _ _ (e.map_target hz) (e.symm_regAt hz)
  have := e.open_target.is_const_of_deriv_eq_zero hc
    (fun _ hz => (h _ hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h _ hz).deriv) (e.map_source hx) (e.map_source hy)
  rwa [e.left_inv hx, e.left_inv hy] at this

section

variable [IsAnalyticCurve C] {x : C}

theorem PathFn.const_of_deriv_zero {F : PathFn x ℂ}
    (h : ∀ ⦃y⦄ (γ : πpath x y), HasPathDerivAt F γ (fun _ _ => 0))
    {y} (γ : πpath x y) : F γ = F (.refl x) := by
  have : LocallyPathConnectedSpace C := IsAnalyticCurve.locally
  apply constant
  intro y γ
  obtain ⟨g, hg, _⟩ := h γ
  obtain ⟨e, _, hy, hsub, ht⟩ := IsAnalyticCurve.disk y hg.exists_eventually
  apply hg.congr
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  refine (chart_const ?_ ?_ hz hy).trans hg.self
  · exact ht ▸ (convex_ball ..).isPreconnected
  · intro p t hpt hp
    obtain ⟨δ, hδ⟩ := hsub hpt
    exact (h _).deriv hδ hp rfl

theorem PathFn.unique (F G : PathFn x ℂ)
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω)
    {y} (γ : πpath x y) : F γ = G γ := by
  rw [← sub_eq_zero]
  refine (const_of_deriv_zero (F := fun _ δ => F δ - G δ) ?_ γ).trans (sub_eq_zero.mpr hx)
  intro y δ
  obtain ⟨_, h₁, h₂⟩ := h δ
  simpa using h₁.sub h₂

/-- Useful when proving the `∀ γ` form, by `apply`, since F and G can be inferred. -/
theorem PathFn.unique_all {F G : PathFn x ℂ}
    (hx : F (.refl x) = G (.refl x))
    (h : ∀ ⦃y⦄ (γ : πpath x y), ∃ ω, HasPathDerivAt F γ ω ∧ HasPathDerivAt G γ ω) :
    ∀ ⦃y⦄ (γ : πpath x y), F γ = G γ :=
  fun _ γ => unique F G hx h γ

end

namespace Iterated

/-- The word derivatives required by the ODE, evaluated at a plot. -/
def rhs (s : List (OneForm C) → ℂ) (l : List (OneForm C)) (p : ℂ → C) (z : ℂ) : ℂ :=
  match l with
  | [] => 0
  | ω :: t => ω.eval p z * s t

def Solves (g : C → List (OneForm C) → ℂ) (x : C) : Prop :=
  ∀ ⦃p z⦄, p z = x → HolAt p z → ∀ l,
    HasDerivAt (fun t => g (p t) l) (rhs (g x) l p z) z

private theorem disk_solution
    (p : ℂ → C) (B : Set ℂ) (hB : ∃ a r, B = Metric.ball a r) (hp : HolOn p B)
    (z₀ : ℂ) (s : List (OneForm C) → ℂ) :
    ∃ f : ℂ → List (OneForm C) → ℂ, f z₀ = s ∧
      ∀ l z, z ∈ B → HasDerivAt (fun t => f t l) (rhs (f z) l p z) z := by
  let D := {g : ℂ → ℂ // DifferentiableOn ℂ g B}
  have step (g : D) (ω : OneForm C) (c : ℂ) :
      ∃ h : D, h.1 z₀ = c ∧ ∀ z ∈ B, HasDerivAt h.1 (ω.eval p z * g.1 z) z := by
    have hd : DifferentiableOn ℂ (fun z => ω.eval p z * g.1 z) B :=
      (fun z hz =>
        (ω.analytic (hp hz)).differentiableAt.differentiableWithinAt.mul (g.2 z hz))
    obtain ⟨a, r, rfl⟩ := hB
    obtain ⟨h, h₀, hh⟩ := hd.isExactOn_ball.with_val_at z₀ c
    exact ⟨⟨h, fun z hz => (hh z hz).differentiableAt.differentiableWithinAt⟩, h₀, hh⟩
  choose stepFn init der using step
  let f : List (OneForm C) → D := List.rec
    ⟨fun _ => s [], differentiableOn_const _⟩
    (fun ω t g => stepFn g ω (s (ω :: t)))
  refine ⟨fun z l => (f l).1 z, ?_, ?_⟩
  · funext l
    cases l with
    | nil => rfl
    | cons ω t => exact init (f t) ω _
  · rintro (_|⟨ω, t⟩) z hz
    · exact hasDerivAt_const ..
    · exact der (f t) ω _ z hz

private theorem domain {e : Chart C ℂ} (ht : ∃ a r, e.target = Metric.ball a r) :
    LocalSolve.IsDomain (S := fun _ => _) Solves e.source := by
  constructor
  · intro x hx s
    obtain ⟨f, hfx, hf⟩ := disk_solution e.symm e.target ht e.symm.regOn (e x) s
    refine ⟨fun y => f (e y), ?_, hfx⟩
    rintro _ hy p z rfl hp l
    let q := fun t => e (p t)
    have hq : AnalyticAt ℂ q z := ((e.regAt hy).comp hp).analyticAt
    have hqz : q z ∈ e.target := e.map_source hy
    have eq : p =ᶠ[𝓝 z] e.symm ∘ q :=
      (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hy)).mono fun _ h => h.symm
    have dr : rhs (f (q z)) l p z = rhs (f (q z)) l e.symm (q z) * deriv q z := by
      cases l with
      | nil => simp [rhs]
      | cons ω t =>
        simp only [rhs]
        rw [ω.congr hp eq, ω.comp (e.symm_regAt hqz) hq]
        ring
    rw [dr]
    exact (hf l _ hqz).comp z hq.differentiableAt.hasDerivAt
  · intro f g hf hg x hx he y hy
    funext l
    have aux (l : List (OneForm C)) (hr : ∀ p z, p z ∈ e.source →
        rhs (f (p z)) l p z = rhs (g (p z)) l p z) (y) (hy : y ∈ e.source) :
        f y l = g y l := by
      have hc : IsPreconnected e.target := by
        obtain ⟨a, r, eq⟩ := ht
        exact eq ▸ (convex_ball ..).isPreconnected
      rw [← sub_eq_zero, chart_const (g := fun y => f y l - g y l) hc _ hy hx, he, sub_self]
      intro p z hzp hp
      have := (hf _ hzp rfl hp l).sub (hg _ hzp rfl hp l)
      rw [hr p z hzp, sub_self] at this
      exact this
    induction l generalizing y with
    | nil => exact aux [] (fun _ _ _ => rfl) y hy
    | cons ω l ih =>
      exact aux _ (fun p z h => by simp [rhs, ih (p z) h]) y hy

/-- The local differential equation gives transport of word values. -/
def ode [IsAnalyticCurve C] : LocalSolve C (fun _ => List (OneForm C) → ℂ) where
  ok := Solves
  domains x _ h hx := by
    obtain ⟨e, r, hxe, hsub, ht⟩ := IsAnalyticCurve.disk x (h.mem_nhds hx)
    exact ⟨e.source, hxe, e.open_source, hsub, domain ⟨_, r, ht⟩⟩

def initial : List (OneForm C) → ℂ
  | [] => 1
  | _ :: _ => 0

end Iterated

open Iterated
variable {x y : C}

open Classical in
/-- Iterated integral along a path class, in reverse chronological word order.
Defined on any complex analytic curve (extended by zero off this class of spaces). -/
def iteratedIntegral (γ : πpath x y) : List (OneForm C) → ℂ :=
  if _ : IsAnalyticCurve C then ode.transport γ initial else 0

variable [IsAnalyticCurve C]

theorem iteratedIntegral_eq (γ : πpath x y) :
    iteratedIntegral γ = ode.transport γ initial :=
  dite_eq_left (show IsAnalyticCurve C from inferInstance)

theorem iteratedIntegral_refl (x : C) :
    iteratedIntegral (.refl x) = initial := by
  rw [iteratedIntegral_eq, LocalSolve.transport_refl]

@[simp] theorem iteratedIntegral_refl_cons (x : C) (ω : OneForm C) (l) :
    iteratedIntegral (.refl x) (ω :: l) = 0 := by rw [iteratedIntegral_refl]; rfl

/-- Differentiation along any branch has the expected terminal-letter rule. -/
theorem iteratedIntegral_deriv (γ : πpath x y) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ l) γ (rhs (iteratedIntegral γ) l) := by
  obtain ⟨U, hy, hU, _, h⟩ := ode.domains y univ isOpen_univ (mem_univ y)
  obtain ⟨g, hg, init⟩ := h.existence y hy (iteratedIntegral γ)
  refine ⟨fun x => g x l, ⟨U, hU.mem_nhds hy, ?_⟩, ?_⟩
  · intro _ p hp
    beta_reduce
    rw [iteratedIntegral_eq, LocalSolve.transport_trans, ← iteratedIntegral_eq,
      ← init, ode.transport_solution p hU hp hg]
  · rw [← init]
    exact fun _ _ e hp => hg y hy e hp l

theorem iteratedIntegral_deriv_cons (γ : πpath x y) (ω : OneForm C) (l) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ (ω :: l)) γ
      (fun p z => ω.eval p z * iteratedIntegral γ l) :=
  iteratedIntegral_deriv γ _

@[simp] theorem iteratedIntegral_nil (γ : πpath x y) :
    iteratedIntegral γ [] = 1 := by
  refine (PathFn.const_of_deriv_zero
    (fun _ δ => iteratedIntegral_deriv δ []) γ).trans ?_
  rw [iteratedIntegral_refl]
  rfl

theorem iteratedIntegral_add (γ : πpath x y) (u : List (OneForm C)) (ω η : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (ω + η) :: v) =
      iteratedIntegral γ (u ++ ω :: v) + iteratedIntegral γ (u ++ η :: v) := by
  induction u generalizing y with
  | nil | cons α u ih =>
    simp only [List.nil_append, List.cons_append]
    refine PathFn.unique_all (by simp) (fun y γ => ⟨_, iteratedIntegral_deriv_cons ..,
      ((iteratedIntegral_deriv_cons ..).add (iteratedIntegral_deriv_cons ..)).congr
        (fun _ _ _ _ => by simp [*, add_mul, mul_add])⟩) γ

theorem iteratedIntegral_smul (γ : πpath x y) (u : List (OneForm C)) (c : ℂ) (ω : OneForm C)
    (v : List (OneForm C)) :
    iteratedIntegral γ (u ++ (c • ω) :: v) =
      c * iteratedIntegral γ (u ++ ω :: v) := by
  induction u generalizing y with
  | nil | cons α u ih =>
    simp only [List.nil_append, List.cons_append]
    refine PathFn.unique_all (by simp) (fun y γ => ⟨_, iteratedIntegral_deriv_cons ..,
      ((iteratedIntegral_deriv_cons ..).const_mul c).congr
        (fun _ _ _ _ => by simp [*, mul_assoc, mul_left_comm])⟩) γ

/-- Linear in one slot, surrounded by fixed lists. -/
def iteratedSlot (γ : πpath x y) (u v : List (OneForm C)) : OneForm C →ₗ[ℂ] ℂ where
  toFun ω := iteratedIntegral γ (u ++ ω :: v)
  map_add' _ _ := iteratedIntegral_add ..
  map_smul' _ _ := iteratedIntegral_smul ..

/-! ## Single integrals -/

theorem single_deriv (γ : πpath x y) (ω : OneForm C) :
    HasPathDerivAt (fun _ δ => iteratedIntegral δ [ω]) γ ω.eval :=
  (iteratedIntegral_deriv_cons γ ω []).congr fun _ _ _ _ => by simp

theorem single_trans {z : C} (γ : πpath x y) (δ : πpath y z) (ω : OneForm C) :
    iteratedIntegral (γ.trans δ) [ω] = iteratedIntegral γ [ω] + iteratedIntegral δ [ω] := by
  revert z
  apply PathFn.unique_all
  · simp
  · intro _ δ
    exact ⟨_, (single_deriv ..).along,
      ((HasPathDerivAt.const ..).add (single_deriv ..)).congr
        (fun _ _ _ _ => by simp)⟩

omit [IsAnalyticCurve C] in
theorem pathDeriv_of_hol (f : C → ℂ) (hf : ∀ x, HolAt f x) (γ : πpath x y) :
    HasPathDerivAt (fun z _ => f z) γ (OneForm.d f hf).eval := by
  refine ⟨f, ⟨_, univ_mem, fun _ _ _ => rfl⟩, fun p z _ hp => ?_⟩
  rw [OneForm.d_eval _ _ hp]
  exact ((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt

theorem single_d (γ : πpath x y) (f : C → ℂ) (hf : ∀ x, HolAt f x) :
    iteratedIntegral γ [OneForm.d f hf] = f y - f x := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    exact ⟨_, single_deriv ..,
      ((pathDeriv_of_hol f hf γ).sub (.const ..)).congr (fun _ _ _ _ => by simp)⟩

end OAI.NumberTheory.Transcendence.Curves
