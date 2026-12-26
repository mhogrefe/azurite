/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PathTransport/Cost.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Pairing.Polynomial
public import Azurite.Theory.Schanuel.OAI.Analysis.BlockShear
public import Azurite.Theory.Schanuel.OAI.Combinatorics.DirectedWalk
public import Azurite.Theory.Schanuel.OAI.Analysis.PermutationMatrix
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Steps
import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.FiniteCover
import Azurite.Theory.Schanuel.Schanuel.Places.Height
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Approximation
import Azurite.Theory.Schanuel.Arcs.Scene

set_option linter.all false -- as in the upstream build

section

/-!
# Composition of polynomial matrices

Cost bounds imply that the doubled construction can be realized even when the input
polynomial matrices are singular.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Polynomial Matrix Calibration OAI.Analysis.BlockShear OAI.Combinatorics Filter
open scoped Kronecker

abbrev Raw (X : Rack) := ∀ n b, Matrix (X n b) (X n b) (Polynomial ℂ)

variable {p : Plan}

/-- Like `Pairing.Usable`, but without inverse. -/
def Affordable (w : Waist p) (X : Rack) (a : Raw X) : Prop :=
  ∃ d : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    p.Bounded (fun n b => p.t n b * w.S n * d n b) ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (a n b)

namespace Affordable

variable {w : Waist p} {X : Rack}

theorem free {a : Raw X} (h : ∀ n b, MatrixHeight.MeanPolyBound (p.μ n) 0 0 (a n b)) :
    Affordable w X a :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun n => .of_forall (h n)⟩

theorem one : Affordable w X (fun _ _ => 1) := free fun _ _ => .one

theorem mul {a a' : Raw X} (h : Affordable w X a) (h' : Affordable w X a') :
    Affordable w X (fun n b => a n b * a' n b) := by
  obtain ⟨d,c,hd,hc,he⟩ := h
  obtain ⟨d',c',hd',hc',he'⟩ := h'
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using hd.add hd',
    hc.add hc', ?_⟩
  filter_upwards [he, he'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb' using hb.mul hb'

theorem prod {J : Type*} {a : J → Raw X} (l : List J) (h : ∀ j ∈ l, Affordable w X (a j)) :
    Affordable w X (fun n b => (l.map fun j => a j n b).prod) := by
  induction l with
  | nil => exact one
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem x hj))

end Affordable

section
open MatrixHeight

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {μ : Places.Law}

theorem paid_single (i : α) (j : β) :
    MeanPolyBound μ 0 0 (single i j 1) := by
  have e : single i j (1 : Polynomial ℂ) =
      submatrix 1 (fun a => (a, j)) (fun b => (i, b)) := by
    ext a b : 2
    simp [single, Matrix.one_apply, @eq_comm _ i]
  rw [e]
  exact MeanPolyBound.one.submatrix (Prod.mk_left_injective _) (Prod.mk_right_injective _)

theorem paid_lower {d c} {A : Matrix α α (Polynomial ℂ)}
    (h : MeanPolyBound μ d c A) :
    MeanPolyBound μ d (1+c) (lower A) := by
  rw [lower_single]
  simpa using (MeanPolyBound.one.mono (Nat.zero_le _) le_rfl).add
    ((paid_single (1 : Fin 2) (0 : Fin 2)).kronecker h)

theorem paid_quarterTurn : MeanPolyBound μ 0 1 (quarterTurn α (Polynomial ℂ)) := by
  have e : !![(0 : Polynomial ℂ), -1; 1, 0] =
      single 1 0 1 - single 0 1 1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [single]
  rw [quarterTurn_kronecker, e]
  have h := (paid_single (μ := μ) (1 : Fin 2) (0 : Fin 2)).sub (paid_single 0 1)
  simpa using h.kronecker (MeanPolyBound.one (κ := α))

end

abbrev doubles (X : Rack) : Rack := Rack.prod (fun _ => Presentation.Reg.mkOf fun _ => Fin 2) X

variable {w : Waist p} {X Y : Rack}

theorem usable_quarterUnit :
    Pairing.Usable w (doubles X) (fun n b => quarterTurnUnit (X n b) (Polynomial ℂ)) :=
  ⟨fun _ _ => 0, fun _ _ => 1, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun _ => .of_forall fun _ => ⟨paid_quarterTurn, paid_quarterTurn.neg⟩⟩

namespace Affordable

theorem usable_lowerUnit {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => lowerUnit (a n b)) :=
  let ⟨d,_,hd,hc,he⟩ := h
  ⟨d, _, hd, (Plan.Cheap.const 1).add hc,
    he.mono fun _ hn => hn.mono fun _ hb => ⟨paid_lower hb, paid_lower hb.neg⟩⟩

theorem usable_shearStep {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => shearStep (a n b)) :=
  h.usable_lowerUnit.mul usable_quarterUnit

theorem usable_blockDilation {a : Raw (X.prod Y)} (h : Affordable w (X.prod Y) a) :
    Pairing.Usable w ((doubles X).prod Y) (fun n b => blockDilation (a n b)) := by
  have s := h.usable_shearStep
  exact ((s.mul s).mul s).reindex (Y := (doubles X).prod Y)
    (fun _ _ => (Equiv.prodAssoc _ _ _).symm)

end Affordable

/-! ## Conjugated execution -/

variable {N J : Type*}

/-- Intertwining along a walk. -/
theorem walk_prod {s t : J → N} {l : List J} {x y} (h : IsDirectedWalk s t l x y)
    {M} [Monoid M] (p : N → M) {a b : J → M}
    (he : ∀ j ∈ l, b j * p (s j) = p (t j) * a j) :
    (l.map b).prod * p x = p y * (l.map a).prod := by
  induction l generalizing y with
  | nil => rw [IsDirectedWalk.iff_nil.mp h]; simp
  | cons j l ih =>
    obtain ⟨rfl,g⟩ := IsDirectedWalk.iff_cons.mp h
    simp only [List.map_cons, List.prod_cons, _root_.mul_assoc]
    rw [ih g (fun _ hj => he _ (List.mem_cons_of_mem _ hj)), ← _root_.mul_assoc,
      he _ List.mem_cons_self, _root_.mul_assoc]

variable {m n : Type*}

/-- Covariance of an edge from a site with twist t to another with twist u. -/
def Covariant (σ : Places.Arch) (u t : Equiv.Perm n)
    (A B : Matrix (m × n) (m × n) (Polynomial ℂ)) : Prop :=
  reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t)
    (A.map (Polynomial.map σ.toAlgHom.toRingHom)) = B

variable [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

variable {σ : Places.Arch}

theorem Covariant.eval {u t : Equiv.Perm n}
    {A B : Matrix (m × n) (m × n) (Polynomial ℂ)} (h : Covariant σ u t A B) (z : ℂ) :
    B.map (Polynomial.eval z) * (1 ⊗ₖ t.pmat ℂ) =
      (1 ⊗ₖ u.pmat ℂ) * MatrixHeight.run σ z A := by
  have e : B.map (Polynomial.eval z) =
      reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t) (MatrixHeight.run σ z A) := by
    rw [← h]
    ext i j
    exact (eval₂_eq_eval_map σ.toAlgHom.toRingHom).symm
  rw [e, Equiv.reindex_pmat, ← Equiv.pmat_refl,
    ← Equiv.pmat_prodCongr, ← Equiv.pmat_prodCongr,
    Matrix.mul_assoc, Equiv.pmat_symm_mul, Matrix.mul_one]

theorem Covariant.perm (u e : Equiv.Perm n) (h : Commute u e) :
    let A : Matrix (m × n) (m × n) (Polynomial ℂ) := 1 ⊗ₖ e.pmat _
    Covariant σ u u A A := by
  dsimp only [Covariant]
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr,
    show Polynomial.map σ.toAlgHom.toRingHom =
      Polynomial.mapRingHom σ.toAlgHom.toRingHom by rfl,
    Equiv.pmat_map, Equiv.reindex_pmat]
  have c : Commute (Equiv.prodCongr (.refl m) u) (Equiv.prodCongr (.refl m) e) :=
    Equiv.ext fun x => Prod.ext rfl (DFunLike.congr_fun h x.2)
  rw [← Equiv.pmat_mul_perm, c.eq, Equiv.pmat_mul_perm, Matrix.mul_assoc,
    Equiv.pmat_mul_symm, Matrix.mul_one]

theorem run_blockDilation {s t : J → N} {l : List J} {o} (h : IsDirectedWalk s t l o o)
    (tw : N → Equiv.Perm n) (a b : J → Matrix (m × n) (m × n) (Polynomial ℂ))
    (he : ∀ j ∈ l, Covariant σ (tw (t j)) (tw (s j)) (a j) (b j)) (z : ℂ) :
    MatrixHeight.run σ z (blockDilation (l.map a).prod).val =
      (1 ⊗ₖ (tw o)⁻¹.pmat ℂ) *
       (blockDilation (l.map fun j => (b j).map (Polynomial.eval z)).prod).val *
       (1 ⊗ₖ (tw o).pmat ℂ) := by
  have eq : (l.map a).prod.map (eval₂RingHom σ.toAlgHom.toRingHom z) =
      (l.map fun j => MatrixHeight.run σ z (a j)).prod := by
    have e := map_list_prod (eval₂RingHom σ.toAlgHom.toRingHom z).mapMatrix (l.map a)
    rw [List.map_map] at e
    exact e
  have inv : (tw o)⁻¹.pmat ℂ * (tw o).pmat ℂ = 1 := Equiv.pmat_symm_mul _
  rw [MatrixHeight.run, blockDilation_map, eq, Matrix.mul_assoc,
    blockDilation_intertwine (B := (l.map fun j => MatrixHeight.run σ z (a j)).prod),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, inv, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]
  exact walk_prod h (fun x => 1 ⊗ₖ (tw x).pmat ℂ)
    (fun j hj => (he j hj).eval z)

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
end
end

end

section

/-!
# Construction of an itinerary

Choose waypoints continuously in the initial vertex, compatibly with Galois
action. Join them by travel steps and insert rank-one operations that realize
the desired permutation.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Filter Topology

variable {P : Pole} {ι : Type} {d : ℕ}

@[expose] public section

abbrev Tip (P : Pole) := Dot P × ℂ

def Vertex.tip (X : Vertex P ι) (k : Coord ι) : Tip P :=
  (X.site k, X.slope k)

theorem Vertex.cont_tip (k : Coord ι) :
    Continuous (fun X : Vertex P ι => X.tip k) :=
  ((continuous_apply k).comp continuous_fst).prodMk
    ((continuous_apply k).comp continuous_snd)

/-- A Galois-compatible rule for selecting a tip. -/
structure Atom (P : Pole) (ι : Type) where
  showTip : Vertex P ι → Tip P
  cont : Continuous showTip
  gal {σ X Y} (h : Vertex.Rel σ X Y) (hi : σ Complex.I = Complex.I) :
    Dot.Rel σ (showTip X).1 (showTip Y).1 ∧ σ (showTip X).2 = (showTip Y).2
  bound : ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r →
    μ.h (showTip X).1.z ≤ r ∧ μ.h (showTip X).2 ≤ r

noncomputable def Atom.slot (k : Coord ι) : Atom P ι where
  showTip X := X.tip k
  cont := Vertex.cont_tip k
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

noncomputable def Atom.wound (k : Coord ι) (g : Loop P) : Atom P ι where
  showTip X := ((X.site k).twist g, X.slope k)
  cont := ((Dot.continuous_twist _).comp (Vertex.cont_tip k).fst).prodMk
    (Vertex.cont_tip k).snd
  gal h _ := ⟨h.1 k, h.2 k⟩
  bound := Eventually.of_forall fun _ _ _ h => h k

/-- Waypoint: one rule for each target. -/
abbrev Port (P : Pole) (ι : Type) := ι → Atom P ι

namespace Port

noncomputable def read (m : Port P ι) : Coord ι → Atom P ι
  | (j,false) => .slot (j,false)
  | (j,true) => m j

noncomputable def post (m : Port P ι) (X : Vertex P ι) : Vertex P ι :=
  (fun k => ((m.read k).showTip X).1, fun k => ((m.read k).showTip X).2)

theorem tip_post (m : Port P ι) (X) (k) :
    (m.post X).tip k = (m.read k).showTip X := rfl

theorem cont (m : Port P ι) : Continuous m.post :=
  (continuous_pi fun k => (m.read k).cont.fst).prodMk
    (continuous_pi fun k => (m.read k).cont.snd)

theorem rel (m : Port P ι) {σ X Y} (h : Vertex.Rel σ X Y)
    (hi : σ Complex.I = Complex.I) :
    Vertex.Rel σ (m.post X) (m.post Y) :=
  ⟨fun k => ((m.read k).gal h hi).1, fun k => ((m.read k).gal h hi).2⟩

theorem height [Finite ι] (m : Port P ι) :
    ∀ᶠ r in atTop, ∀ μ X, Vertex.HasHeight X μ r → (m.post X).HasHeight μ r := by
  filter_upwards [eventually_all.mpr (fun k => (m.read k).bound)]
    with r hr μ X hx k using hr k μ X hx

noncomputable def origin : Port P ι := fun j => .slot (j,true)

theorem post_origin (X : Vertex P ι) : origin.post X = X := by
  apply Prod.ext <;> funext ⟨j,b⟩ <;> cases b <;> rfl

noncomputable def fold (g : ι → Loop P) : Port P ι :=
  fun j => .wound (j,false) (g j)⁻¹

theorem folds (g : ι → Loop P) (X) :
    ((fold g).post X).site.Folds g := fun _ => rfl

theorem folds_eval (g : ι → Loop P) {X s} (h : ((fold g).post X).Sees s) :
    (((fold g).post X).eval s).Folds g :=
  fun j => Dot.go_twist _ (h.atDot (j,false))

end Port

/-! ## Valid legs -/

/-- Shortness conditions. -/
structure Stitch (h : ℝ) (t u : Tip P) : Prop where
  src : Meromorphic.Core P.line h t.1.z
  dst : Meromorphic.Core P.line h u.1.z
  slope : ‖t.2‖ ≤ Real.exp h
  slope' : ‖u.2‖ ≤ Real.exp h
  gap : dist u.1.z t.1.z ≤ Real.exp (-1000*h)
  sees : t.1.Sees u.1.z
  go : t.1.go u.1.z = u.1

def Short (t u : Tip P) : Prop :=
  ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ a in 𝓝 (t,u), Stitch h a.1 a.2

/-- Validity of a travel at X. -/
structure Travel (X : Vertex P ι) (m n : Port P ι) (j : ι) : Prop where
  same k : k ≠ (j,true) → m.read k = n.read k
  short : Short ((m.post X).tip (j,true)) ((n.post X).tip (j,true))

theorem Travel.replace {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y) :
    Replace j (m.post Y).site (n.post Y).site := by
  intro k hk
  change ((m.read k).showTip Y).1 = ((n.read k).showTip Y).1
  rw [T.same k hk]

theorem Travel.replace_eval {X : Vertex P ι} {m n j} (T : Travel X m n j) (Y s) :
    Replace j ((m.post Y).eval s) ((n.post Y).eval s) := by
  intro k hk
  exact congrArg (fun w : Atom P ι =>
    (w.showTip Y).1.go ((w.showTip Y).1.z + s * (w.showTip Y).2)) (T.same k hk)

def Leg.Valid [Fintype ι] [DecidableEq ι] (X : Vertex P ι) : Leg (Port P ι) d ι → Prop
  | travel m n j => Travel X m n j
  | pull m _ v => ∃ g, m = Port.fold g ∧ v = bettiTensor ℤ d g
  | reflect _ => True

end

/-! ## Rich supply of tips -/

namespace Itinerary

/-- Constants usable in atom rules. -/
def flat : Subfield ℂ where
  carrier := {z | (∀ σ : Gal(ℂ/ℚ), σ Complex.I = Complex.I → σ z = z) ∧
    ∃ r : ℝ, ∀ μ : Places.Law, μ.h z ≤ r}
  zero_mem' := ⟨by simp, 0, by simp⟩
  one_mem' := ⟨by simp, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_add,hx σ h,hy σ h],
      Real.log 2 + (a+b), fun μ =>
        (μ.h_add _ _).trans (by gcongr; exacts [ha μ, hb μ])⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha⟩ ⟨hy,b,hb⟩
    exact ⟨fun σ h => by rw [map_mul,hx σ h,hy σ h],
      a+b, fun μ => (μ.h_mul _ _).trans (add_le_add (ha μ) (hb μ))⟩
  neg_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_neg,hx σ h],a,by simpa⟩
  inv_mem' := by
    rintro x ⟨hx,a,ha⟩
    exact ⟨fun σ h => by rw [map_inv₀,hx σ h],a,by simpa⟩

theorem dense_flat : Dense (flat : Set ℂ) := by
  have hi : Complex.I ∈ flat := by
    refine ⟨fun _ => id, 0, fun μ => ?_⟩
    have e := μ.h_pow Complex.I 2
    rw [Complex.I_sq, μ.h_neg, μ.h_one] at e
    push_cast at e
    linarith
  have hr (x : ℝ) : (x : ℂ) ∈ flat.topologicalClosure :=
    Rat.denseRange_cast.induction_on x
      (flat.isClosed_topologicalClosure.preimage Complex.continuous_ofReal)
      (fun _ => by simp)
  intro z
  change z ∈ flat.topologicalClosure
  rw [← Complex.re_add_im z]
  exact add_mem (hr _) (mul_mem (hr _) (subset_closure hi))

theorem rich (X : Vertex P ι) : DenseRange (fun a : Atom P ι => a.showTip X) := by
  refine ((dense_flat.preimage Dot.lh.isOpenMap) |>.prod dense_flat).mono ?_
  rintro ⟨x,y⟩ ⟨⟨gx,a,ha⟩,⟨gy,b,hb⟩⟩
  refine ⟨⟨fun _ => (x,y), continuous_const,
    fun _ h => ⟨gx _ h,gy _ h⟩, ?_⟩,rfl⟩
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b]
    with _ u v μ _ _ using ⟨(ha μ).trans u,(hb μ).trans v⟩

theorem short_self (t : Tip P) : Short t t := by
  obtain ⟨s,ch,hs,sub⟩ := exists_compact_subset (Curves.isOpen_U _) (mem_base t.1)
  obtain ⟨h, ⟨hh,hc⟩,hn⟩ :=
    (((eventually_ge_atTop (1:ℝ)).and (EllipticReturn.into_core ch sub)).and
      (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop ‖t.2‖))).exists
  have cz : Continuous (fun a : Tip P => a.1.z) := Dot.continuous_z.comp continuous_fst
  have ht : ∀ᶠ a in 𝓝 t, Meromorphic.Core P.line h a.1.z ∧ ‖a.2‖ ≤ Real.exp h :=
    (cz.continuousAt.eventually (mem_of_superset (mem_interior_iff_mem_nhds.mp hs) hc)).and
      (continuous_snd.norm.continuousAt.eventually (ge_mem_nhds hn))
  obtain ⟨U,hU,htU,hi⟩ := Dot.lh.isLocallyInjective t.1
  have cg := (continuous_fst.fst.prodMk (cz.comp continuous_snd)).continuousAt (x := (t,t))
  refine ⟨h,hh,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually ht, continuous_snd.continuousAt.eventually ht,
    ((cz.comp continuous_snd).dist (cz.comp continuous_fst)).continuousAt.eventually
      (ge_mem_nhds (show dist t.1.z t.1.z < Real.exp (-1000*h) by simp [Real.exp_pos])),
    cg.eventually (Dot.sees_open.eventually_mem t.1.sees_self),
    ((Dot.continuousAt_go t.1.sees_self).comp_of_eq cg rfl).eventually (hU.eventually_mem (by simpa)),
    continuous_snd.fst.continuousAt.eventually (hU.eventually_mem htU)] with a x y z w u v
  exact ⟨x.1,y.1,x.2,y.2,z,w,hi u v (Dot.z_go w)⟩

theorem locally_short (t : Tip P) :
    ∀ᶠ a in 𝓝 (t,t), Short a.1 a.2 :=
  let ⟨h,hh,hg⟩ := short_self t
  hg.eventually_nhds.mono fun _ k => ⟨h,hh,k⟩

theorem dense_induction {A T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : A → T} (hf : DenseRange f)
    (r : A → A → Prop) (tr : ∀ a b c, r a b → r b c → r a c)
    (near : ∀ x, ∃ s ∈ 𝓝 x, ∀ a b, f a ∈ s → f b ∈ s → r a b)
    (a b : A) : r a b := by
  let Q (x y : T) :=
    ∃ s ∈ 𝓝 x, ∃ t ∈ 𝓝 y, ∀ i j, f i ∈ s → f j ∈ t → r i j
  suffices Q (f a) (f b) from
    let ⟨_,h,_,k,u⟩ := this
    u _ _ (mem_of_mem_nhds h) (mem_of_mem_nhds k)
  apply PreconnectedSpace.induction₂' Q
  · intro x
    obtain ⟨s,hx,w⟩ := near x
    exact (eventually_eventually_nhds.mpr hx).mono fun y hy =>
      ⟨⟨s,hx,s,hy,w⟩,⟨s,hy,s,hx,w⟩⟩
  · constructor
    rintro x y z ⟨s,hx,t,hy,g⟩ ⟨t',hy',u,hz,h⟩
    obtain ⟨_,⟨ht,ht'⟩,k,rfl⟩ :=
      mem_closure_iff_nhds.mp (hf y) _ (inter_mem hy hy')
    exact ⟨s,hx,u,hz, fun i j hi hj => tr i k j (g _ _ hi ht) (h _ _ ht' hj)⟩

/-! ## Weaving -/

open Matrix
variable [Fintype ι] [DecidableEq ι] {X : Vertex P ι}

def Join (d : ℕ) (X : Vertex P ι) (m n : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :=
  ∃ l : List (Leg (Port P ι) d ι), OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l m n ∧
    (∀ j ∈ l, j.Valid X) ∧
    ∀ a L, (l.map (Leg.ideal a L)).prod = pinch a L M

theorem Join.refl (m) : Join d X m m 0 :=
  ⟨[], .nil, by simp, by simp [pinch_zero]⟩

theorem Join.add {m n o A B} (h : Join d X m n A) (g : Join d X n o B) :
    Join d X m o (A+B) := by
  obtain ⟨l,hl,vl,il⟩ := h
  obtain ⟨r,hr,vr,ir⟩ := g
  exact ⟨r ++ l, hr.append hl, fun j hj =>
    (List.mem_append.mp hj).elim (vr j) (vl j), fun a L => by
      rw [add_comm,List.map_append,List.prod_append,ir,il,pinch_add]⟩

theorem Join.trans {m n o} (h : Join d X m n 0) (g : Join d X n o 0) :
    Join d X m o 0 := by simpa using h.add g

open Function

theorem update_join (m : Port P ι) (j : ι) (a b) :
    Join d X (update m j a) (update m j b) 0 := by
  refine dense_induction (rich X)
    (fun a b => Join d X (update m j a) (update m j b) 0)
    (fun _ _ _ => Join.trans) (fun x => ?_) a b
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp (locally_short x)
  refine ⟨s ∩ t, inter_mem hs ht, fun u v hu hv =>
    ⟨[.travel (update m j u) (update m j v) j], OAI.Combinatorics.IsDirectedWalk.single,
      ?_, by simp [Leg.ideal,pinch_zero]⟩⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨?_,?_⟩
  · rintro ⟨k, _|_⟩ hk
    · rfl
    · have hne : k ≠ j := fun eq => hk (by rw [eq])
      simp [Port.read,hne]
  · simpa only [Port.tip_post, Port.read, update_self, Set.mem_ofPred_eq] using
      h (a := (u.showTip X,v.showTip X)) ⟨hu.1,hv.2⟩

theorem zero_join (m n : Port P ι) : Join d X m n 0 := by
  suffices ∀ (s : Finset ι) n, (∀ k ∉ s, m k = n k) → Join d X m n 0 from
    this .univ n (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n h
    rw [show n = m from (funext fun k => h k (by simp)).symm]
    exact .refl m
  | @insert j s _ ih =>
    intro n h
    apply (ih (update n j (m j)) ?_).trans
    · simpa using update_join (X := X) (d := d) n j (m j) (n j)
    · intro k hk
      by_cases e : k = j
      · subst k; simp
      simpa [e] using h k (by simp [e,hk])

theorem matrix_join (m : Port P ι) (M : Matrix (Ix d ι) (Ix d ι) ℤ) :
    Join d X m m M := by
  let b := posMany ι ℤ d
  let u (w i) := b.repr (M i) w
  have e : ∑ w, vecMulVec (u w) (b w) = M := by
    ext i j
    simpa [Matrix.sum_apply, vecMulVec, u] using congrFun (b.sum_repr (M i)) j
  rw [← e]
  apply Finset.sum_induction _ (Join d X m m) (fun _ _ => Join.add) (.refl m)
  intro w _
  unfold b
  rw [posMany_eq ι P]
  generalize (fun i => FundamentalGroup.fromPath
    (P.basis.wordPath P.one P.one (w i).val)) = g
  have h : Join d X (Port.fold g) (Port.fold g)
      (vecMulVec (u w) (bettiTensor ℤ d g)) := by
    refine ⟨[.pull (Port.fold g) (u w) (bettiTensor ℤ d g)], OAI.Combinatorics.IsDirectedWalk.single, ?_, ?_⟩
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨g,rfl,rfl⟩
    · simp [Leg.ideal,cable]
  simpa using ((zero_join m _).add h).add (zero_join _ m)

end Itinerary

variable [Fintype ι] [DecidableEq ι]

public structure Pattern (X : Vertex P ι) (l : List (Leg (Port P ι) d ι)) : Prop where
  walkValid : OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l Port.origin Port.origin
  valid : ∀ j ∈ l, j.Valid X
  ideal a L : (l.map (Leg.ideal a L)).prod = feedback a L (Ix d ι)

/-- The planned itinerary. -/
public theorem weave (d : ℕ) (X : Vertex P ι) : ∃ l, Pattern (d := d) X l := by
  obtain ⟨l,h,v,i⟩ := Itinerary.matrix_join (d := d) (X := X) Port.origin 1
  refine ⟨.reflect Port.origin :: l, OAI.Combinatorics.IsDirectedWalk.cons h, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | g
    · trivial
    · exact v j g
  · intro a L
    rw [List.map_cons,List.prod_cons,i,pinch_one]
    rfl

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
end

end

section

/-!
# Waypoints and step matrices

Interpret a finite itinerary in the iterated limit and construct a polynomial matrix
for each step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Calibration Filter Topology Speed
open scoped Kronecker

section
variable {I J T : Type*} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
  {l : Filter I} {u : Ultrafilter J} {x : T} {f : I → J → T}
  [Nonempty T]

theorem curry_limits (hx : Tendsto (Function.uncurry f) (l.curry u) (𝓝 x)) :
    Tendsto (fun i => limUnder u (f i)) l (𝓝 x) ∧
    ∀ᶠ i in l, Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
  have aux (s : Set T) (c : IsCompact s) (h : s ∈ 𝓝 x) :
      ∀ᶠ i in l, limUnder u (f i) ∈ s ∧ Tendsto (f i) u (𝓝 (limUnder u (f i))) := by
    filter_upwards [mem_curry_iff.mp (hx h)] with i hi
    obtain ⟨y,hy,t⟩ := isCompact_iff_ultrafilter_le_nhds'.mp c (u.map (f i)) hi
    change Tendsto (f i) u (𝓝 y) at t
    rw [t.limUnder_eq]
    exact ⟨hy,t⟩
  constructor
  · apply (compact_basis_nhds x).tendsto_right_iff.mpr
    exact fun s hs => (aux s hs.2 hs.1).mono fun _ k => k.1
  · obtain ⟨s,c,h⟩ := exists_compact_mem_nhds x
    exact (aux s c h).mono fun _ k => k.2

end

variable {p : Plan}

/-- Settings for one program. -/
structure Job (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) where
  X : Vertex P ι
  w : Waist p
  B : ℕ → ℕ
  band : BandFits p B
  tw : Twists f d ι B
  Y : ℕ → Vertex P ι
  Z : f.I → p.P → ℕ → Vertex P ι
  seed : Propagates f d B X tw Y Z
  η : ℝ
  pos : 0 < η
  R : ℝ

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One inspection. -/
structure View (f : SelectedScales p) (P : Pole) (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    extends Job f P ι d where
  s : p.P
  θ : f.I → Pairing.Phases

abbrev levels (f : SelectedScales p) : Filter (f.I × ℕ) := Filter.curry f.V cloud

namespace View

variable (v : View f P ι d)

noncomputable abbrev on (i b) := v.Z i v.s b
noncomputable abbrev sgm (i b) := f.σ i v.s b

noncomputable def center (i : f.I) : Vertex P ι := limUnder cloud (v.on i)

theorem tendsto_on : Tendsto (fun a => v.on a.1 a.2) (levels f) (𝓝 v.X) :=
  v.seed.tendsto v.s

theorem limits :
    Tendsto v.center f.V (𝓝 v.X) ∧
    ∀ᶠ i in f.V, Tendsto (v.on i) cloud (𝓝 (v.center i)) := by
  have : LocallyCompactSpace (Dot P) := Arcs.Scene.lc_of_local Dot.lh
  exact curry_limits v.tendsto_on

noncomputable abbrev z (i : f.I) (b) := Phase.z (v.w.S (f.n i)) (v.θ i b)
noncomputable abbrev zf (i : f.I) := Phase.z (v.w.S (f.n i)) (v.θ i).tip

theorem tendsto_z : Tendsto (fun a => v.z a.1 a.2) (levels f) (𝓝 0) :=
  tendsto_phase (f.tendsto.comp (tendsto_fst.mono_left curry_le_prod)) v.w _

theorem tendsto_zf : Tendsto v.zf f.V (𝓝 0) :=
  tendsto_phase f.tendsto v.w _

theorem tendsto_z_inner (i) : Tendsto (v.z i) cloud (𝓝 (v.zf i)) :=
  (Phase.continuous_z _).continuousAt.tendsto.comp (v.θ i).tendsto_tip

theorem tendsto_post (m : Port P ι) :
    Tendsto (fun a => m.post (v.on a.1 a.2)) (levels f) (𝓝 (m.post v.X)) :=
  (m.cont.tendsto _).comp v.tendsto_on

theorem sees (m : Port P ι) :
    ∀ᶠ a in levels f, (m.post (v.on a.1 a.2)).Sees (v.z a.1 a.2) :=
  ((v.tendsto_post m).prodMk_nhds v.tendsto_z).eventually
    (m.post v.X).sees_zero.nhds

theorem sees_center (m : Port P ι) :
    ∀ᶠ i in f.V, (m.post (v.center i)).Sees (v.zf i) :=
  (((m.cont.tendsto _).comp v.limits.1).prodMk_nhds v.tendsto_zf).eventually
    (m.post v.X).sees_zero.nhds

noncomputable def node (m : Port P ι) : Node f P ι where
  ref := (m.post v.X).site
  site i := (m.post (v.center i)).eval (v.zf i)
  actual i b := (m.post (v.on i b)).eval (v.z i b)
  tendsto := Vertex.tendsto_eval ((m.cont.tendsto _).comp v.limits.1) v.tendsto_zf
  inner := by
    filter_upwards [v.sees_center m, v.limits.2] with i hi ti
    exact (hi.cont.tendsto.comp (((m.cont.tendsto _).comp ti).prodMk_nhds (v.tendsto_z_inner i)) :)

theorem root : (v.node Port.origin).ref = v.X.site := by
  simp [node, Port.post_origin]

theorem fast (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in f.V,
      dist ((v.node Port.origin).site i).z (v.X.eval (v.zf i)).z ≤
        Real.exp (-c * p.K (f.n i)) := by
  simp only [node, Port.post_origin]
  filter_upwards [
    (v.limits.1.prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    ((tendsto_const_nhds (x := v.X)).prodMk_nhds v.tendsto_zf).eventually v.X.sees_zero.nhds,
    v.tendsto_zf.norm.eventually (ge_mem_nhds (by simp : ‖(0:ℂ)‖ < 1)),
    v.limits.2, v.seed.fast v.s (c+1) (by positivity)]
    with i hx hy hs t e
  have g : dist (v.center i).state v.X.state ≤ Real.exp (-(c+1) * p.K (f.n i)) :=
    le_of_tendsto (((Vertex.continuous_state.tendsto _).comp t).dist tendsto_const_nhds) e
  apply (Vertex.Sees.dist_eval hx hy hs).trans
  rw [show -c * p.K (f.n i) = p.K (f.n i) + -(c+1) * p.K (f.n i) by ring, Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (p.K (f.n i)), p.one_lt_K (f.n i)])
    g dist_nonneg (Real.exp_pos _).le

theorem allowed {e : Leg (Port P ι) d ι} (h : e.Valid v.X) :
    e.Allowed v.node := by
  cases e with
  | travel m n j =>
    exact Eventually.of_forall fun i => Travel.replace_eval h _ _
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    filter_upwards [v.sees_center (Port.fold g)] with i hi
    unfold Green
    change _ *ᵥ (Int.castRingHom _ ∘ _) = _
    rw [map_bettiTensor]
    exact (Port.folds_eval g hi).cmp_unit d
  | reflect => trivial

end View

/-! ## Gate covariance -/

noncomputable def markedTip (d a : ℕ) (L : Type) (j : ι)
    (X : Vertex P ι) : Meromorphic.Vertex (cover P d a) (RegisterPair a L (Ix d ι)) :=
  ⟨mark d a L j (X.site (j,true)), X.slope (j,true)⟩

noncomputable def Leg.gate (Y : Vertex P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D M : ℕ) :
    Leg (Port P ι) d ι → Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι))
      (Polynomial ℂ)
  | travel m n j => Meromorphic.trip (markedTip d a L j (m.post Y))
      (markedTip d a L j (n.post Y)) D M
  | pull _ u v => 1 ⊗ₖ (cable a L u v).pmat _
  | reflect _ => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat _

section
variable (a : ℕ) (L : Type) {σ : Places.Arch} {X Y Z : Vertex P ι}

omit [Fintype ι] in
theorem Replace.resets_eq {j : ι} {s s' : Holonomy.Site P ι} (h : Replace j s s') :
    resets j s = resets j s' := by
  funext k
  by_cases e : k = (j,true)
  · subst k; simp [resets]
  · simpa [resets,e] using h k e

variable [HasMarkedCover]

theorem tip_mirror (d : ℕ) (j : ι) (r : Vertex.Rel σ Y Z) :
    Meromorphic.Vertex.Mirror σ
      (galPair d a L σ (resets j Y.site) (resets j Z.site))
      (galPair d a L σ Y.site Z.site)
      (markedTip d a L j Y) (markedTip d a L j Z) :=
  ⟨r.1 _, r.2 _, fun _ _ hx => (sound_marker P d a).gal L j r.1 hx⟩

theorem Leg.Valid.covariant [Curves.ProGalois]
    (kit : Meromorphic.HeightEstimates.{0}) [Fintype L] [DecidableEq L]
    (D M : ℕ) (r : Vertex.Rel σ Y Z) (hi : σ Complex.I = Complex.I)
    {e : Leg (Port P ι) d ι} (h : e.Valid X) :
    Covariant σ
      (galPair d a L σ (e.dst.post Y).site (e.dst.post Z).site)
      (galPair d a L σ (e.src.post Y).site (e.src.post Z).site)
      (e.gate Y a L D M)
      (e.gate Z a L D M) := by
  cases e with
  | travel m n j =>
    apply kit.mirror (cover_deg_pos ..)
      (tip_mirror a L d j (m.rel r hi))
    rw [(Travel.replace h Y).resets_eq, (Travel.replace h Z).resets_eq]
    exact tip_mirror a L d j (n.rel r hi)
  | pull m u col =>
    obtain ⟨g,rfl,rfl⟩ := h
    exact Covariant.perm _ _ (cable_galPair d a L
      ((Port.fold g).rel r hi).1 (Port.folds g Y) (Port.folds g Z) u)
  | reflect m =>
    exact Covariant.perm _ _ ((mirror_innerPerm a L (Ix d ι) _).symm)

end

/-! ## The program -/

namespace Job
variable (j : Job f P ι d)

def D (n : ℕ) := (exists_modes p n j.pos).choose

theorem modes (n : ℕ) : Modes p n j.η (j.D n) :=
  (exists_modes p n j.pos).choose_spec

def precision := max j.R 1

theorem precise : 0 < j.precision := zero_lt_one.trans_le (le_max_right ..)

theorem degree_pos (n : ℕ) : 0 < 4 * j.precision / j.w.S n :=
  div_pos (mul_pos (by norm_num) j.precise) (j.w.S_pos n)

def M (n b : ℕ) : ℕ :=
  (exists_count p n (j.degree_pos n)).choose b

theorem degree_lim (n : ℕ) :
    Tendsto (fun b => p.t n b * (j.M n b : ℝ)) cloud
      (𝓝 (4 * j.precision / j.w.S n)) :=
  (exists_count p n (j.degree_pos n)).choose_spec

abbrev rack := wireRack d ι j.B j.D

noncomputable def op (e : Leg (Port P ι) d ι) : Raw j.rack := fun n b =>
  e.gate (j.Y n) (j.B n) (Calibration.Site b) (j.D n b) (j.M n b)

noncomputable def program (l : List (Leg (Port P ι) d ι)) :
    Pairing.Program (doubleRack d ι j.B j.D) :=
  fun n b => OAI.Analysis.BlockShear.blockDilation (l.map (fun e => j.op e n b)).prod

end Job

namespace View
variable (v : View f P ι d)

noncomputable def shadow (i : f.I) (e : Leg (Port P ι) d ι) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (e.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b) (v.D (f.n i) b)
    (v.M (f.n i) b)).map (Polynomial.eval (v.z i b))

noncomputable def whole (i : f.I) (l : List (Leg (Port P ι) d ι)) :
    wireMats d ι v.B v.D (f.n i) := fun b =>
  (l.map (fun e => v.shadow i e b)).prod

theorem run [Curves.ProGalois] [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0})
    {l : List (Leg (Port P ι) d ι)} (h : Pattern v.X l) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      MatrixHeight.run (v.sgm i b) (v.z i b) (v.program l (f.n i) b).val =
        (1 ⊗ₖ (twistPair v.tw i v.s b)⁻¹.pmat ℂ) *
          (OAI.Analysis.BlockShear.blockDilation (v.whole i l b)).val *
          (1 ⊗ₖ (twistPair v.tw i v.s b).pmat ℂ) := by
  filter_upwards [v.seed.matched v.s] with i hi
  filter_upwards [hi] with b hb
  let t (m : Port P ι) := galPair d (v.B (f.n i)) (Calibration.Site b) (v.sgm i b)
    (m.post (v.Y (f.n i))).site (m.post (v.on i b)).site
  have e : t Port.origin = twistPair v.tw i v.s b := by
    unfold t
    rw [Port.post_origin, Port.post_origin, galPair, galPerm, hb.2.2]
  rw [← e]
  exact run_blockDilation h.walkValid t (fun j => v.op j (f.n i) b)
    (fun j => j.gate (v.on i b) (v.B (f.n i)) (Calibration.Site b)
      (v.D (f.n i) b) (v.M (f.n i) b))
    (fun j hj => (h.valid j hj).covariant _ _ kit _ _ hb.2.1 hb.1) (v.z i b)

end View
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
end
end

end

/-!
# Cost of a path approximation

The bounds on the mode counts absorb the squares of the heights and the logarithm
of the splitting bound for the cover.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Calibration Filter Topology Speed
open scoped Kronecker

variable {p : Plan}

/-- Charging for height. -/
theorem cheap_height_sq (w : Waist p) {r : ℕ → ℕ → ℝ}
    (h : p.Bounded (fun n b => p.t n b * w.S n * r n b)) :
    p.Cheap (fun n b => r n b * p.h n ^ 2) := by
  obtain ⟨a,ha,h⟩ := h.witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  have hs := w.S_pos n
  have hh := p.h_pos n
  calc
    _ = (p.t n b * w.S n * r n b) * (p.h n ^ 2 / w.S n) := by field_simp
    _ ≤ a * (p.h n ^ 2 / w.S n) := by gcongr
    _ = a * p.h n ^ 3 / (w.S n * p.h n) := by field_simp
    _ ≤ _ := by
      have : 0 < a := zero_lt_one.trans_le ha
      gcongr
      · exact p.K_pos n
      · exact (w.K_lt n).le

theorem log_budget (p : Plan) (c : ℝ) :
    ∀ᶠ n in p.U, c * Real.log (p.K n) ≤ p.h n := by
  have t : Tendsto (fun n => Real.log (p.K n) / p.h n) p.U (𝓝 0) :=
    (isLittleO_log_rpow_atTop p.a_pos).tendsto_div_nhds_zero.comp p.K_grows
  have s := t.const_mul c
  rw [mul_zero] at s
  filter_upwards [s.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact (div_le_one (p.h_pos n)).mp (by rwa [mul_div_assoc])

theorem BandFits.log {B} (h : BandFits p B) (d : ℕ) :
    ∀ᶠ n in p.U, ∀ g : ℕ, g ≤ (2 ^ B n) ^ d → Real.log g ≤ p.h n := by
  obtain ⟨c,h⟩ := h
  filter_upwards [h, log_budget p (d * (c * Real.log 2))] with n hn tn
  intro g hg
  rcases g.eq_zero_or_pos with e | e
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact (p.h_pos n).le
  apply (Real.log_le_log (by exact_mod_cast e)
    (show (g : ℝ) ≤ (2 ^ B n) ^ d by exact_mod_cast hg)).trans
  rw [Real.log_pow, Real.log_pow]
  apply le_trans _ tn
  rw [mul_assoc (d:ℝ), mul_right_comm c]
  gcongr

namespace Job

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (j : Job f P ι d)

theorem countD :
    p.Bounded (fun n b => p.t n b * j.w.S n * (j.D n b : ℝ)) := by
  refine ⟨j.η + 1, ?_⟩
  filter_upwards [(H_ratio_grows p).eventually (eventually_ge_atTop 1)] with n hn
  filter_upwards [(j.modes n).eventually (ge_mem_nhds (lt_add_one j.η))] with b hb
  rw [mul_right_comm]
  apply le_trans _ hb
  have := p.t_pos n b
  gcongr
  exact (j.w.S_lt n).le.trans ((one_le_div (p.K_pos n)).mp hn)

theorem countM :
    p.Bounded (fun n b => p.t n b * j.w.S n * j.M n b) := by
  refine ⟨4 * j.precision + 1, .of_forall fun n => ?_⟩
  have t := (j.degree_lim n).mul_const (j.w.S n)
  rw [div_mul_cancel₀ _ (j.w.S_pos n).ne'] at t
  filter_upwards [t.eventually (ge_mem_nhds (lt_add_one _))] with b hb
  rwa [mul_right_comm]

def cost (c c' : ℝ) (n b : ℕ) :=
  (c' + c * ((j.D n b : ℝ) + j.M n b)) * p.h n ^ 2

theorem cheap_cost {c : ℝ} (hc : 0 ≤ c) (c' : ℕ → ℝ) :
    p.Cheap (fun n b => j.cost c (c' n) n b) := by
  simp only [cost, add_mul, mul_assoc c]
  refine (Plan.Cheap.constCloud _).add (Plan.Cheap.const_mul ?_ hc)
  exact (cheap_height_sq j.w j.countD).add (cheap_height_sq j.w j.countM)

theorem height (m : Port P ι) :
    ∀ᶠ n in p.U, (m.post (j.Y n)).HasHeight (p.μ n) (p.h n) := by
  filter_upwards [j.seed.height, p.h_grows.eventually m.height] with _ h g using g _ _ h

theorem afford_travel [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0}) (m o : Port P ι) (i : ι) :
    Affordable j.w j.rack (j.op (.travel m o i)) := by
  obtain ⟨c,hc,h⟩ := kit.height P.line
  choose c' hc' pay using fun n => h _ (cover_deg_pos P d (j.B n))
  refine ⟨j.M, _, j.countM, j.cheap_cost (zero_le_one.trans hc) c', ?_⟩
  filter_upwards [j.height m,j.height o,j.band.log (Nat.card (W d)^2),
    p.h_grows.eventually (eventually_ge_atTop 3)] with n hm ho G H
  obtain ⟨g,hg,g_le⟩ := (sound_marker P d (j.B n)).budget
  refine Eventually.of_forall fun b => ?_
  refine (pay n g hg _ _ _
    (markedTip d (j.B n) (Calibration.Site b) i (m.post (j.Y n)))
    (markedTip d (j.B n) (Calibration.Site b) i (o.post (j.Y n)))
    (hm _).1 (hm _).2 (ho _).1 (ho _).2 _ _).mono le_rfl ?_
  have : 0 < c := zero_lt_one.trans_le hc
  have := hc' n
  exact mul_le_mul_of_nonneg_left (by nlinarith only [H, G g g_le]) (by positivity)

open MatrixHeight

theorem free_perm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : Places.Law) (e : Equiv.Perm β) :
    MeanPolyBound μ 0 0 ((1 : Matrix α α (Polynomial ℂ)) ⊗ₖ e.pmat _) := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr]
  exact MeanPolyBound.permMatrix _

variable [HasMarkedCover]

theorem afford (kit : Meromorphic.HeightEstimates.{0}) (e : Leg (Port P ι) d ι) :
    Affordable j.w j.rack (j.op e) := by
  cases e with
  | travel => exact j.afford_travel kit ..
  | pull => exact .free (fun _ _ => free_perm _ _)
  | reflect => exact .free (fun _ _ => free_perm _ _)

theorem usable (kit : Meromorphic.HeightEstimates.{0}) (l) :
    Pairing.Usable j.w (doubleRack d ι j.B j.D) (j.program l) :=
  Affordable.usable_blockDilation (Affordable.prod l fun e _ => j.afford kit e)

end Job
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
