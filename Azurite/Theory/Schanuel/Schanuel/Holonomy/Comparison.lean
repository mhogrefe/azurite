/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Holonomy/Comparison.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Holonomy.Words
public import Azurite.Theory.Schanuel.Curves.Integrals.Line
public import Azurite.Theory.Schanuel.Curves.Paths.TopRealize
import Azurite.Theory.Schanuel.Curves.Paths.Cuts

set_option linter.all false -- as in the upstream build

section

/-!
# Endpoint branch space

A dot is an ordinary point of the universal cover of the complex line
minus `0` and a rational auxiliary pole, based at `1`. We retain an
explicit path-class representative as its second coordinate (used to
write comparison matrices and arithmetic transports). Topology from
`PathAction.sheafEquiv`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

open Filter Set Topology

structure Pole where
  a : ℚ
  ne_zero : a ≠ 0
  ne_one : a ≠ 1

/-- Safe endpoint. -/
def Safe (p : Pole) {K : Type*} [Field K] (z : K) : Prop :=
  z ≠ 0 ∧ z ≠ p.a

namespace Pole

variable (p : Pole)

def emb : Bool ↪ ℚ where
  toFun := fun b => if b then p.a else 0
  inj' := by intro x y; cases x <;> cases y <;> simp [p.ne_zero, p.ne_zero.symm]

@[simp] lemma emb_false : p.emb false = 0 := rfl
@[simp] lemma emb_true : p.emb true = p.a := rfl

abbrev line : Line ℚ := poleLine p.emb
abbrev C := Sol (algebraMap ℚ ℂ) p.line.R
def z (x : p.C) : ℂ := x p.line.t

abbrev punct := poleMap p.emb (algebraMap ℚ ℂ)

lemma safe_iff (w : ℂ) : Safe p w ↔ w ∈ poleDomain p.punct := by
  simp [punct, Safe, mem_poleDomain]

abbrev equiv : p.C ≃ₜ poleDomain p.punct :=
  poleEquiv p.emb (algebraMap ℚ ℂ)

lemma open_z : IsOpenEmbedding p.z :=
  (poleDomain_open p.punct).isOpenEmbedding_subtypeVal.comp p.equiv.isOpenEmbedding

lemma inj_z : Function.Injective p.z := p.open_z.injective

lemma safe_z (x : p.C) : Safe p (p.z x) :=
  (p.safe_iff _).mpr (p.equiv x).property

def oneQ : Sol (RingHom.id ℚ) p.line.R :=
  polePt p.emb (RingHom.id ℚ) 1 (by simp [sub_ne_zero, p.ne_one.symm])

def one : p.C := p.oneQ.map (algebraMap ℚ ℂ)

@[simp] lemma oneQ_t : p.oneQ p.line.t = 1 :=
  polePt_t ..

@[simp] lemma z_one : p.z p.one = 1 := by
  change algebraMap ℚ ℂ (p.oneQ p.line.t) = _
  simp

open Classical in
def point (w : ℂ) : p.C :=
  if h : Safe p w then p.equiv.symm ⟨w,(p.safe_iff _).mp h⟩ else p.one

lemma z_point {w} (h : Safe p w) : p.z (p.point w) = w := by
  rw [point, dite_eq_left h]
  exact congrArg Subtype.val (p.equiv.apply_symm_apply _)

@[simp] lemma point_z (x : p.C) : p.point (p.z x) = x :=
  p.inj_z (p.z_point (p.safe_z x))

lemma safe_open : IsOpen {w : ℂ | Safe p w} := by
  simp_rw [p.safe_iff]
  exact poleDomain_open _

lemma point_cont {w} (h : Safe p w) : ContinuousAt p.point w := by
  rw [p.open_z.isInducing.continuousAt_iff]
  exact continuousAt_id.congr <| (p.safe_open.eventually_mem h).mono
    (fun _ hx => (p.z_point hx).symm)

instance : StronglyLocallyContractibleSpace p.C := by
  have := Analytic.CManifold.slc ℂ
  exact p.open_z.stronglyLocallyContractibleSpace

instance : PathConnectedSpace p.C := pathConnected_poleLine ..

open Path.Homotopic.Quotient

def action : PathAction (πpath p.one) where
  act q := ⟨(·.trans q), (·.trans q.symm), fun _ => by simp, fun _ => by simp⟩
  act_trans _ _ _ := (trans_assoc ..).symm

def sheets := PathAction.sheafEquiv p.action

end Pole

abbrev Loop (p : Pole) := FundamentalGroup p.C p.one

/-- A lifted endpoint, marked by path class. -/
abbrev Dot (p : Pole) : Type := p.sheets.val.Total

open Path.Homotopic.Quotient

namespace Dot

variable {p : Pole}

noncomputable abbrev pt (d : Dot p) : p.C := Sheets.Total.base d
noncomputable abbrev path (d : Dot p) : πpath p.one d.pt := Sheets.Total.fiber d
def z (d : Dot p) : ℂ := p.z d.pt

instance : One (Dot p) := ⟨⟨p.one,.refl _⟩⟩

lemma covering : IsCoveringMap (pt (p := p)) := p.sheets.property.covering

lemma monodromy (d : Dot p) {x} (γ : πpath d.pt x) :
    (covering.monodromy γ ⟨d,rfl⟩).val = ⟨x, d.path.trans γ⟩ := by
  have h := congrArg Subtype.val (p.sheets.property.tr_eq γ d.path)
  have ha : PathAction.ofSheaf p.sheets.property = p.action :=
    PathAction.sheafEquiv.symm_apply_apply _
  rw [← PathAction.act_ofSheaf, ha] at h
  exact h.symm

/-- The appended path class between two dots. -/
def link (d e : Dot p) : πpath d.pt e.pt := d.path.symm.trans e.path

noncomputable def projection : C(Dot p,p.C) := ⟨pt, covering.continuous⟩

lemma proj_path {d e : Dot p} (γ : πpath d e) :
    γ.map projection = d.link e := by
  have h : covering.monodromy (γ.map projection) ⟨d,rfl⟩ = ⟨e,rfl⟩ :=
    (Covering.monodromy_eq_iff ..).mpr ⟨γ,(by simp [projection])⟩
  have hm := (congrArg Subtype.val h.symm).trans (monodromy d (γ.map projection))
  have : e.path = d.path.trans (γ.map projection) := by
    cases e
    exact eq_of_heq (Sheets.Total.mk.inj hm).2
  let q : πpath d.pt e.pt := γ.map projection
  change q = _
  change e.path = d.path.trans q at this
  simp [link, this]

instance : SimplyConnectedSpace (Dot p) := by
  refine simply_connected_iff_paths_homotopic.mpr
    ⟨⟨⟨1⟩, ?_⟩, fun b c => ⟨fun q r => covering.injective_path_homotopic_map b c
      ((proj_path q).trans (proj_path r).symm)⟩⟩
  intro b c
  have h : covering.monodromy (b.link c) ⟨b,rfl⟩ = ⟨c,rfl⟩ := by
    apply Subtype.ext
    rw [monodromy]
    simp [link]
  obtain ⟨q,-⟩ := (Covering.monodromy_eq_iff ..).mp h
  exact ⟨Quotient.out q⟩

instance : LocallyPathConnectedSpace (Dot p) := Covering.locallyPath covering
instance : T2Space (Dot p) := Covering.t2Space covering

lemma lh : IsLocalHomeomorph (z (p := p)) :=
  p.open_z.isLocalHomeomorph.comp covering.isLocalHomeomorph

@[fun_prop] lemma continuous_z : Continuous (z (p := p)) := lh.continuous

lemma safe (d : Dot p) : Safe p d.z := p.safe_z _

lemma path_one : (1 : Dot p).path = .refl _ := rfl
@[simp] lemma z_one : (1 : Dot p).z = 1 := p.z_one

lemma eq_of_path {d e : Dot p} (h : e.pt = d.pt)
    (k : d.path.cast rfl h = e.path) : d = e := by
  cases d; cases e
  cases h
  simp at k
  cases k
  rfl

/-- Right deck action. -/
abbrev twist (d : Dot p) (g : Loop p) : Dot p :=
  ⟨d.pt, Path.Homotopic.Quotient.trans g.toPath d.path⟩

variable (d e : Dot p) (g h : Loop p)

lemma path_twist : (d.twist g).path = Path.Homotopic.Quotient.trans g.toPath d.path := rfl
@[simp] lemma z_twist : (d.twist g).z = d.z := rfl

@[simp] lemma twist_one : d.twist 1 = d := by
  refine eq_of_path rfl ?_
  rw [path_twist, FundamentalGroup.one_def]
  simp [FundamentalGroup.toPath, FundamentalGroup.toArrow]

def deck (k : d.z = e.z) : Loop p :=
  .fromPath ((e.path.cast rfl (p.inj_z k)).trans d.path.symm)

@[simp] lemma twist_deck (k : d.z = e.z) :
    d.twist (d.deck e k) = e := by
  refine (eq_of_path (e := d.twist _) (show d.pt = e.pt from p.inj_z k) ?_).symm
  rw [path_twist, deck]
  simp [FundamentalGroup.fromPath, FundamentalGroup.toPath, FundamentalGroup.toArrow]

@[simp] lemma deck_twist : d.deck (d.twist g) rfl = g := by
  unfold deck
  rw [path_twist]
  simp

lemma eq_deck (k : d.twist g = e) :
    g = d.deck e (by rw [← k]; rfl) := by
  subst e
  simp

@[fun_prop] lemma continuous_twist : Continuous (fun d => twist d g) := by
  apply (Sheets.map_iff_continuous (a := p.sheets.val) (b := p.sheets.val)
    (f := fun _ => Path.Homotopic.Quotient.trans g.toPath)).mp
  apply (PathAction.map_ofSheaf_iff p.sheets.property p.sheets.property).mp
  rw [show PathAction.ofSheaf p.sheets.property = p.action from
    PathAction.sheafEquiv.symm_apply_apply _]
  intro _ _ _ _
  exact (trans_assoc ..)

/-! ## Straight endpoint movement -/

/-- Whole segment to indicated point avoids the punctures. -/
def Sees (w : ℂ) : Prop := segment ℝ d.z w ⊆ {v | Safe p v}
@[simp] lemma sees_self : d.Sees d.z := by simpa [Sees] using d.safe

lemma sees_open : IsOpen {a : Dot p × ℂ | a.1.Sees a.2} :=
  (isOpen_segment_subset p.safe_open).preimage
    ((continuous_z.comp continuous_fst).prodMk continuous_snd)

section
open scoped unitInterval

/-- Joint continuous lift of visible straight segments. -/
lemma exists_fly :
    ∃ f : Dot p → ℂ → I → Dot p,
     ∀ d w, d.Sees w →
       f d w 0 = d ∧
       ∀ t, (f d w t).z = Path.segment d.z w t ∧
         ContinuousAt (fun a : I × Dot p × ℂ => f a.2.1 a.2.2 a.1) (t,d,w) := by
  classical
  let S := {a : Dot p × ℂ | a.1.Sees a.2}
  let seg (x : I × S) : ℂ := Path.segment x.2.val.1.z x.2.val.2 x.1
  have safe_seg (x : I × S) : Safe p (seg x) := x.2.property (by
    rw [← Path.range_segment]
    exact mem_range_self _)
  have cs : Continuous seg := by
    unfold seg
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    fun_prop
  let H : C(I × S,p.C) := ⟨fun x => p.point (seg x),
    continuous_iff_continuousAt.mpr fun x => (p.point_cont (safe_seg _)).comp cs.continuousAt⟩
  let G : C(S,Dot p) := ⟨fun y => y.val.1, by fun_prop⟩

  have h0 : ∀ y, H (0,y) = (G y).pt := by
    intro y
    exact (congrArg p.point (Path.segment ..).source).trans (p.point_z _)
  let L := covering.liftHomotopy H G h0
  refine ⟨fun d w t => if h : d.Sees w then L (t,⟨(d,w),h⟩) else d, ?_⟩
  intro d w h
  dsimp only
  simp only [dite_eq_left h]
  refine ⟨covering.liftHomotopy_zero .., fun t => ⟨?_,?_⟩⟩
  · exact (congrArg p.z (congrFun (covering.liftHomotopy_lifts H G h0)
      (t,⟨(d,w),h⟩))).trans (p.z_point (safe_seg _))
  · apply ContinuousOn.continuousAt (s := Prod.snd ⁻¹' S)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (L.continuous.comp
        (show Continuous (fun x : (Prod.snd ⁻¹' S : Set _) =>
            (x.val.1, (⟨x.val.2, x.property⟩ : S))) from
          (continuous_subtype_val.fst).prodMk
            (continuous_subtype_val.snd.subtype_mk fun x => x.property))).congr ?_
      intro x
      simp only [Function.comp_apply, Set.domRestrict_apply]
      rw [dite_eq_left (show x.val.2.1.Sees x.val.2.2 from x.property)]
    · exact ((sees_open.preimage continuous_snd).mem_nhds h)

def fly := (exists_fly (p := p)).choose

/-- The terminal dot after straight segment lift. Only used if `d.Sees w`. -/
def go (w : ℂ) := d.fly w 1

variable {d} {w : ℂ}

lemma fly_zero (h : d.Sees w) : d.fly w 0 = d :=
  (exists_fly.choose_spec d w h).1

lemma z_fly (h : d.Sees w) (t) :
    (d.fly w t).z = Path.segment d.z w t :=
  ((exists_fly.choose_spec d w h).2 t).1

lemma continuousAt_fly (h : d.Sees w) (t) :
    ContinuousAt (fun a : I × Dot p × ℂ => a.2.1.fly a.2.2 a.1) (t,d,w) :=
  ((exists_fly.choose_spec d w h).2 t).2

lemma continuous_fly (h : d.Sees w) : Continuous (d.fly w) :=
  continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_fly h t).comp (f := fun x => (x,d,w)) (continuousAt_id.prodMk continuousAt_const)

lemma continuousAt_go (h : d.Sees w) :
    ContinuousAt (fun a : Dot p × ℂ => a.1.go a.2) (d,w) :=
  (continuousAt_fly h 1).comp (continuousAt_const.prodMk continuousAt_id)

def flight (h : d.Sees w) : Path d (d.go w) :=
  ⟨⟨_, continuous_fly h⟩, fly_zero h, rfl⟩

lemma z_go (h : d.Sees w) : (d.go w).z = w :=
  (z_fly h 1).trans (Path.segment ..).target

lemma eq_of_z_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → Dot p} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, (f a).z = (g a).z) {a} (h0 : f a = g a) :
    f = g :=
  covering.eq_of_comp_eq hf hg (funext fun x => p.inj_z (h x)) a h0

@[simp] lemma go_self (d : Dot p) : d.go d.z = d := by
  have h : d.fly d.z = fun _ => d := by
    refine eq_of_z_eq (continuous_fly d.sees_self) continuous_const
      (fun t => ?_) (fly_zero d.sees_self)
    rw [z_fly d.sees_self, Path.segment_same]
    rfl
  exact congrFun h 1

lemma go_twist (h : d.Sees w) :
    (d.twist g).go w = (d.go w).twist g := by
  have h' : (d.twist g).Sees w := h
  have hs : (d.twist g).fly w = fun t => (d.fly w t).twist g := by
    refine eq_of_z_eq (continuous_fly h') ((continuous_twist _).comp (continuous_fly h))
      (fun t => ?_) (a := 0) ?_
    · rw [z_twist, z_fly h', z_fly h,z_twist]
    rw [fly_zero h', fly_zero h]
  exact congrFun hs 1

end

lemma eventually_sees : ∀ᶠ w in 𝓝 d.z, d.Sees w :=
  eventually_segment_subset p.safe_open d.sees_self

end Dot

/-- All endpoints of an `ι`-product. -/
abbrev Site (p : Pole) (ι : Type) := Coord ι → Dot p
abbrev LoopFamily (p : Pole) (ι : Type) := Coord ι → Loop p

namespace Site

variable {p : Pole} {ι : Type}
variable (d e : Site p ι) (g h : LoopFamily p ι)

def z : Coord ι → ℂ := fun i => (d i).z

lemma safe (i) : Safe p (d.z i) := (d i).safe

@[fun_prop] lemma continuous_z : Continuous (z (p := p) (ι := ι)) :=
  continuous_pi fun i => Dot.continuous_z.comp (continuous_apply i)

def twist : Site p ι := fun i => (d i).twist (g i)

@[simp] lemma twist_one : d.twist 1 = d := funext fun i => (d i).twist_one

def Sees (w : Coord ι → ℂ) : Prop := ∀ i, (d i).Sees (w i)
def go (w : Coord ι → ℂ) : Site p ι := fun i => (d i).go (w i)

@[simp] lemma sees_self : d.Sees d.z := fun i => (d i).sees_self

lemma eventually_sees [Finite ι] : ∀ᶠ w in 𝓝 d.z, d.Sees w :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    ((d i).eventually_sees)

@[simp] lemma go_self : d.go d.z = d :=
  funext fun i => (d i).go_self

variable {d} {w : Coord ι → ℂ}

lemma z_go (hw : d.Sees w) : (d.go w).z = w :=
  funext fun i => Dot.z_go (hw i)

lemma continuousAt_go (hw : d.Sees w) :
    ContinuousAt (fun x : Site p ι × (Coord ι → ℂ) => x.1.go x.2) (d,w) :=
  continuousAt_pi.mpr fun i =>
    (Dot.continuousAt_go (hw i)).comp (f := fun x : Site p ι × (Coord ι → ℂ) =>
      (x.1 i,x.2 i)) (x := (d,w))
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd)).continuousAt

end Site

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
end
end

end

/-!
# Betti and comparison frames

Comparison matrices for marked paths `d → e` in the punctured line.
Marking specifies the paths to *both* endpoints from the basepoint,
not just their difference. Changing both markings simultaneously
changes both coordinates of the loop inserted at the basepoint.
The Betti matrix on a change is `rho1` (two-sided regular
representation in truncated free words).

We use Curves path bases and their linear extension theorem. Comparison
matrices act on the Betti word coordinates of loops at the basepoint,
returning the de Rham word-coordinates (dlog iterated integrals) of the
resulting paths between the two endpoints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

variable {ι : Type} {p : Pole}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {μ : Type*} {n : ℕ}

namespace Pole
variable (p : Pole)

/-- dlog series on the punctured line. -/
def series (n : ℕ) : PathSeries p.C ℂ Bool n :=
  (holonomySeries n (poleForm p.punct)).pull p.equiv.toContinuousMap

lemma series_app (n : ℕ) {x y} (q : πpath x y) :
    (p.series n).app q = holonomy (.fin n) (poleForm p.punct) (q.map p.equiv.toContinuousMap) := rfl

lemma exists_basis :
    ∃ b : PathBasis p.C Bool, ∀ x i j,
       iteratedIntegral ((b.gen x j).map p.equiv.toContinuousMap) [poleForm p.punct i] =
         if i = j then tatePeriod else 0 := by
  have := Bipartite.assemblyStepFreeLine
  obtain ⟨b,h⟩ := exists_normal_pole_basis p.punct
  refine ⟨b.comapHomeo p.equiv, fun x i j => ?_⟩
  rw [b.map_comapHomeo_gen]
  exact h ..

/-- Normalized free path basis. -/
def basis := p.exists_basis.choose

lemma basis_norm (x i j) :
    iteratedIntegral ((p.basis.gen x j).map p.equiv.toContinuousMap) [poleForm p.punct i] =
      if i = j then tatePeriod else 0 :=
  p.exists_basis.choose_spec x i j

lemma basis_first (hn : 1 ≤ n) (x i j) :
    p.basis.firstMatrix (p.series n) x i j =
      if i = j then tatePeriod else 0 := by
  change (p.series n).app _ [i] = _
  rw [series_app, holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
  exact p.basis_norm ..

end Pole

/-- Loop inserted between markings as an endpoint path. -/
def thru (d e : Dot p) (g : Loop p) : πpath d.pt e.pt :=
  d.path.symm.trans (Path.Homotopic.Quotient.trans g.toPath e.path)

lemma thru_twist (d e : Dot p) (g h l : Loop p) :
    thru (d.twist g) (e.twist h) l = thru d e (h*l*g⁻¹) := by
  rw [FundamentalGroup.mul_def]
  simp only [thru, Dot.path_twist, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp [FundamentalGroup.toPath, FundamentalGroup.toArrow,
    Path.Homotopic.Quotient.trans_assoc]

section
variable (p R n)

/-- Magnus expansion. -/
def bet : Loop p →* Words R n := (p.basis.bettiSeries R n).loopHom _

lemma bet_def (g : Loop p) : bet p R n g = p.basis.betti R n g.toPath := rfl

@[simp] lemma aug_bet (g : Loop p) : Series.aug (bet p R n g) = 1 :=
  PathBasis.aug_betti ..

def bettiUnit : Loop p →* Ones R n :=
  (bet p R n).codRestrict _ (aug_bet p R n)

lemma bettiUnit_val (g : Loop p) : (bettiUnit p R n g).val = bet p R n g := rfl

theorem surjective_toPath :
    Function.Surjective (FundamentalGroup.toPath (X := p.C) (x := p.one)) :=
  fun q => ⟨.fromPath q, rfl⟩

lemma span_bet :
    Submodule.span R (Set.range fun g => (bet p R n g).coeff) = ⊤ := by
  rw [show (Set.range fun g : Loop p => (bet p R n g).coeff) =
      Set.range (fun q : πpath p.one p.one => (p.basis.betti R n q).coeff) from
    (surjective_toPath p).range_comp
      (fun q : πpath p.one p.one => (p.basis.betti R n q).coeff)]
  exact p.basis.span_betti_coeff ..

variable {R n}

lemma bet_test {A B : Matrix μ (W n) R}
    (h : ∀ g, A *ᵥ (bet p R n g).coeff = B *ᵥ (bet p R n g).coeff) : A = B :=
  p.basis.matrix_ext _ _ (fun q => h (.fromPath q))

@[simp] lemma map_bet (φ : R →+* S) (g : Loop p) :
    Series.map φ (bet p R n g) = bet p S n g := PathBasis.map_betti ..

end

section
variable (n)
variable (g h : Loop p)

/-- Two-sided regular action (separate source and target). -/
def rho1 : GL (W n) ℤ := switch (bettiUnit p ℤ n g, bettiUnit p ℤ n h)

lemma rho1_one : rho1 n 1 (1 : Loop p) = 1 := by
  simp only [rho1, map_one, ← Prod.one_eq_mk]

lemma rho1_mul (g' h') : rho1 n (g*g') (h*h') = rho1 n g h * rho1 n g' h' := by
  simp only [rho1, map_mul, ← Prod.mk_mul_mk]

lemma baseChange_rho1 (R : Type*) [CommRing R] :
    GeneralLinearGroup.map (Int.castRingHom R) (rho1 n g h) =
      switch (bettiUnit p R n g, bettiUnit p R n h) := by
  rw [rho1, map_switch]
  exact congrArg _ (Prod.ext (Subtype.ext (map_bet ..)) (Subtype.ext (map_bet ..)))

variable (R)

lemma rho1_bet (l) :
    (rho1 n g h).val.map (Int.castRingHom R) *ᵥ (bet p R n l).coeff =
      (bet p R n (h*l*g⁻¹)).coeff := by
  change (GeneralLinearGroup.map _ _).val *ᵥ _ = _
  rw [baseChange_rho1, switch_mulVec]
  simp only [← map_inv, bettiUnit_val, map_mul, mul_assoc]

end

section
variable (n)

/-- dlog holonomy, augmented. -/
def hol {x y : p.C} (q : πpath x y) : Ones ℂ n :=
  ⟨_, (p.series n).aug_app q⟩

variable {x y z : p.C} (q : πpath x y)

@[simp] lemma hol_refl : hol n (.refl x) = 1 :=
  Subtype.ext ((p.series n).app_refl x)

lemma hol_trans (r : πpath y z) : hol n (q.trans r) = hol n r * hol n q :=
  Subtype.ext ((p.series n).app_trans q r)

lemma hol_symm : hol n q.symm = (hol n q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hol_trans]
  simp

variable (p)
def rootMat : Matrix (W n) (W n) ℂ :=
  Series.toMatrix (p.basis.lift (p.series n) p.one p.one)

lemma rootMat_bet (g : Loop p) :
    rootMat p n *ᵥ (bet p ℂ n g).coeff = (hol n g.toPath).val.coeff := by
  rw [rootMat, Series.toMatrix_mulVec, bet_def, PathBasis.lift_betti]
  rfl

lemma gradedScaling_rootMat : GradedScaling len tatePeriod (rootMat p n) := by
  intro v w hvw
  rw [rootMat, p.basis.tri_lift _ _ _ (fun hn => p.basis_first hn _) _ _ hvw]
  split
  · subst w; rfl
  · rfl

def rootGL : GL (W n) ℂ := ((gradedScaling_rootMat p n).isUnit tatePeriod_ne_zero).unit

lemma rootGL_val : (rootGL p n).val = rootMat p n := rfl

end

section
variable (n)
variable (d e : Dot p)

/-- Comparison matrix between endpoint dots. -/
def cmp1 : GL (W n) ℂ :=
  switch (hol n d.path, hol n e.path) * rootGL p n

lemma gradedScaling_cmp1 : GradedScaling len tatePeriod (cmp1 n d e).val := by
  rw [cmp1, Units.val_mul, rootGL_val]
  exact (one_mul tatePeriod) ▸ ((gradedScaling_switch _).mul (gradedScaling_rootMat p n))

lemma cmp1_bet (g : Loop p) :
    (cmp1 n d e).val *ᵥ (bet p ℂ n g).coeff = (hol n (thru d e g)).val.coeff := by
  rw [cmp1, Units.val_mul, ← mulVec_mulVec, rootGL_val, rootMat_bet, switch_mulVec]
  simp only [thru, hol_trans, hol_symm, Submonoid.coe_mul, mul_assoc]

lemma cmp1_twist (g h : Loop p) :
    cmp1 n (d.twist g) (e.twist h) =
      cmp1 n d e * GeneralLinearGroup.map (Int.castRingHom ℂ) (rho1 n g h) := by
  apply Units.ext
  change _ = _ * ((rho1 ..).val.map _)
  apply bet_test p
  intro l
  rw [cmp1_bet, thru_twist, ← mulVec_mulVec, rho1_bet, cmp1_bet]

lemma cmp1_move (d' e') :
    cmp1 n d' e' =
      switch (hol n (d.link d'), hol n (e.link e')) * cmp1 n d e := by
  unfold cmp1
  rw [← mul_assoc, ← map_mul]
  simp only [Dot.link, hol_trans, hol_symm, Prod.mk_mul_mk, inv_mul_cancel_right]

end

/-! ## Product frames -/

variable [Fintype ι]

section
variable (R n)

def bettiTensor (g : ι → Loop p) : Ix n ι → R :=
  piKVec (fun i => (bet p R n (g i)).coeff)

variable {R n}

lemma map_bettiTensor (φ : R →+* S) (g : ι → Loop p) :
    φ ∘ bettiTensor R n g = bettiTensor S n g := by
  rw [bettiTensor, ← piKVec_map, bettiTensor]
  simp_rw [← map_bet p φ]
  congr 1
  ext
  simp only [Function.comp_apply, Series.coeff_eq, Series.map_apply]

end

section
variable (ι p R n)
open PiTensorProduct

/-- Product basis of positive words. -/
def posMany : Module.Basis (Ix n ι) R (Ix n ι → R) :=
  (Basis.piTensorProduct (fun _ => (Series.positiveWordBasis R Bool n).map
    (Series.coeffEquivₗ R))).map piKVecEquiv

lemma posMany_eq (w : Ix n ι) :
    posMany ι R n w =
      bettiTensor R n (fun i => .fromPath (p.basis.wordPath p.one p.one (w i).val)) := by
  simp only [posMany, Module.Basis.map_apply, Basis.piTensorProduct_apply, piKVecEquiv_tprod,
    bettiTensor, bet_def, p.basis.betti_wordPath_basis, Series.coeffEquivₗ_apply]

lemma span_bettiTensor :
    Submodule.span R (Set.range (bettiTensor (p := p) (ι := ι) R n)) = ⊤ := by
  apply top_unique
  rw [← (posMany ι R n).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨_, (posMany_eq ι p R n w).symm⟩

end

variable [DecidableEq ι]

lemma bettiTensor_test (p : Pole) {A B : Matrix μ (Ix n ι) R}
    (h : ∀ g : ι → Loop p, A *ᵥ bettiTensor R n g = B *ᵥ bettiTensor R n g) : A = B := by
  apply toLin'.injective
  apply LinearMap.ext_on (span_bettiTensor ι p R n)
  rintro _ ⟨g,rfl⟩; exact h g

variable (n)

/-- Deck group representation. -/
def rho : LoopFamily p ι →* GL (Ix n ι) ℤ where
  toFun g := tensorFamily (fun i => rho1 n (g (i,false)) (g (i,true)))
  map_one' := by
    simp only [Pi.one_apply, rho1_one]
    exact map_one tensorFamily
  map_mul' := by
    intro g h
    simp only [Pi.mul_apply, rho1_mul]
    exact tensorFamily_mul ..

lemma rho_apply (g : LoopFamily p ι) :
    rho n g = tensorFamily (fun i => rho1 n (g (i,false)) (g (i,true))) := rfl

/-- Product comparison matrix. -/
def cmp (t : Site p ι) : GL (Ix n ι) ℂ :=
  tensorFamily (fun i => cmp1 n (t (i,false)) (t (i,true)))

lemma gradedScaling_cmp (t : Site p ι) : GradedScaling deg tatePeriod (cmp n t).val :=
  GradedScaling.kron (fun _ => gradedScaling_cmp1 n _ _)

lemma cmp_twist (t : Site p ι) (g) :
    cmp n (t.twist g) =
      cmp n t * GeneralLinearGroup.map (Int.castRingHom ℂ) (rho n g) := by
  simp only [cmp, Site.twist, cmp1_twist, tensorFamily_mul, rho_apply, map_tensorFamily]

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
