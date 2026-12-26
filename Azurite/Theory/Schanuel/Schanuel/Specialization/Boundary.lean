/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Specialization/Boundary.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Specialization.Measurements
public import Azurite.Theory.Schanuel.Schanuel.DiskDiagram.Maps
import Azurite.Theory.Schanuel.Schanuel.Growth.ProductMaps
public import Azurite.Theory.Schanuel.Schanuel.Specialization.Stability
import Azurite.Theory.Schanuel.Schanuel.Specialization.Interpolation
import Azurite.Theory.Schanuel.Schanuel.Growth.DiscOperations
public import Azurite.Theory.Schanuel.Schanuel.Specialization.ShrinkingDisc
import Azurite.Theory.Schanuel.Schanuel.Specialization.Gluing
public import Azurite.Theory.Schanuel.Schanuel.Specialization.GaloisAction

set_option linter.all false -- as in the upstream build

section

/-!
# Integral maps and arithmetic transport

An integral matrix induces a map of labels in the reverse direction. If the matrix respects
transport, the map commutes with relabeling on a set in the ultrafilter. This gives image and
preimage formulas for the measured profiles in reference coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Filter Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev dualMap (M : Matrix J I ℤ) (k) : s.wire J k →+ s.wire I k :=
  ComplexDigits.iAct _ Mᵀ

abbrev send (M : Matrix J I ℤ) (i) : (s.wire J).lab i → (s.wire I).lab i :=
  s.dualMap M (s.f.n i)

def Compatible (A : s.Transport I) (B : s.Transport J) (M : Matrix J I ℤ) : Prop :=
  ∀ v, ∀ᶠ i in s.f.V, (B v i).val * M.map Int.cast = M.map Int.cast * (A v i).val

variable (v : p.P)

lemma route_iso (A : s.Transport I) : (s.batch v).QuasiAdditiveEquiv (s.route v A) :=
  .addEquiv (fun i => returning _ (A v i))

omit [DecidableEq I] [DecidableEq J] in
lemma quasi (M : Matrix J I ℤ) : (s.batch v).QuasiAdditive (s.send M) :=
  .of_additive (fun _ => map_add (s.dualMap M _))

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}

lemma square (hc : s.Compatible A B M) :
    (s.batch v).Near (fun i x => s.route v A i (s.send M i x))
      (fun i x => s.send M i (s.route v B i x)) :=
  .of_eventually ((hc v).mono fun _ hi x => returning_iAct _ hi x)

variable {X : Profile s.f.V I} {Y : Profile s.f.V J}

lemma band_display (A : s.Transport I) (hX : X.Tame s.K s.S N) :
    (s.display v A X).Band 0 1 :=
  ((s.m v).band hX).relabel (s.route_iso v A)

lemma arrow (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Arrow s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.Map (s.send M) (s.display v B Y) (s.display v A X) := by
  refine (LimitState.map_from_relabel (s.route_iso v B)).mpr ?_
  exact ((LimitState.map_relabel (s.route_iso v A) _).comp
    ((s.m v).arrow (M := fun _ => M) hX hY h)).of_near (s.square v hc)

lemma push (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Surj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.back (s.send M) 0 (s.display v A X) = s.display v B Y :=
  (LimitState.back_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 0 _).trans <| congrArg _ ((s.m v).back (M := fun _ => M) hX hY h)

lemma pull (hc : s.Compatible A B M)
    (hX : X.Tame s.K s.S N) (hY : Y.Tame s.K s.S N)
    (h : X.Inj s.K s.S Y (M.map (constGerm s.f.V))) :
    LimitState.forward (s.send M) 1 (s.display v B Y) = s.display v A X :=
  (LimitState.forward_relabel_square (s.quasi v M) (s.route_iso v B) (s.route_iso v A)
    (s.square v hc) 1 _).trans <| congrArg _ ((s.m v).forward (M := fun _ => M) hX hY h)

variable {P : Type} {slot : P → p.P} (g : PP s.venue P slot)
    {x : P → Profile s.f.V I} {y : P → Profile s.f.V J}

def Eligible (A : s.Transport I) (x : P → Profile s.f.V I) : Prop :=
  g.Related (s.wire I) (fun z => s.display (slot z) A (x z))

lemma eligible_push (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Surj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (ha : s.Eligible g A x) : s.Eligible g B y :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.push (slot z) hc (hx z) (hy z) (h z))) <|
    g.back ha (s.wire J) (s.dualMap M) 0

lemma eligible_pull (hc : s.Compatible A B M)
    (hx : ∀ z, (x z).Tame s.K s.S N) (hy : ∀ z, (y z).Tame s.K s.S N)
    (h : ∀ z, (x z).Inj s.K s.S (y z) (M.map (constGerm s.f.V)))
    (hb : s.Eligible g B y) : s.Eligible g A x :=
  Eq.mp (congrArg (g.Related _) (funext fun z => s.pull (slot z) hc (hx z) (hy z) (h z))) <|
    g.forward hb (s.wire I) (s.dualMap M) 1

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
end
end

end

section

/-!
# Transport of relations along framed arcs

The boundary relation `Early` is preserved by strict images and preimages. The center relation
`Late` is preserved by strict images. For a transverse arc, disc interpolation passes from
`Early` to `Late` at the center.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Filter Topology

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev path (x : s.Tests) (i : s.f.I) : ℂ :=
  Phase.z (s.S.height i) (x.2 i)

lemma punct (x : s.Tests) : Punct s.S (s.path x) where
  tends := PathTransport.tendsto_phase s.f.tendsto _ _
  radius := .of_forall fun _ => Phase.le_norm_z (s.w.S_pos _).le _

lemma low (x : s.Tests) : s.S.Low (seqGerm s.f.V (s.path x)) := by
  refine (s.S.low_seqGerm _).mpr ⟨4 / 5, by norm_num, .of_forall fun i => ?_⟩
  rw [show -(4 / 5) * s.S.height i = -(4 * s.S.height i / 5) by ring]
  exact Phase.norm_z_le (s.w.S_pos _).le _

def Early (A : s.Transport I) (G : Frame I ℂ) (a : Arc I) : Prop :=
  s.Eligible s.pp.boundary A (fun x => alongArc s.f.V G a (s.path x))

def Late (A : s.Transport I) (G F : Frame I ℂ) : Prop :=
  s.Eligible s.pp.center.toPP A (fun _ => still s.f.V G F)

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}
variable {G : Frame I ℂ} {H : Frame J ℂ}
variable {a : Arc I} {b : Arc J}

lemma early_push (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Early A G a) : s.Early B H b :=
  s.eligible_push s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => surj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) ha

lemma early_pull (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Inj b (M.map Int.cast))
    (hb : s.Early B H b) : s.Early A G a :=
  s.eligible_pull s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => inj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) hb

lemma late_push {a : Frame I ℂ} {b : Frame J ℂ}
    (hc : s.Compatible A B M)
    (ra : SetUp N G a) (rb : SetUp N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Late A G a) : s.Late B H b :=
  s.eligible_push s.pp.center.toPP hc
    (fun _ => ra.tame) (fun _ => rb.tame)
    (fun _ => surj_still ra.weighs rb.weighs hd hs) ha

lemma stable (v : p.P) {x y : Profile s.f.V I} (h : Stable s.K s.S N x y) :
    s.display v A x = s.display v A y := by
  unfold display
  apply congrArg
  exact le_antisymm ((s.m v).le h.tame h.tame' h.arrow)
    ((s.m v).le h.tame' h.tame h.arrow')

lemma specialize_arc (ra : Ready N G a) (ht : a.Transverse)
    (ha : s.Early A G a) : s.Late A G (a.atPt 0) := by
  let r (i) : ℂ := outer (s.S.height i)
  have hr : Tendsto r s.f.V (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using!
      (PathTransport.tendsto_outer.comp s.S.grows).ofReal
  let slideDisc (z : DiscPoints s.f.I) := alongArc s.f.V G a (fun i => r i * z i)
  have he : slideDisc 0 = still s.f.V G (a.atPt 0) := by
    simp [slideDisc, alongArc_const]
  unfold Late Eligible
  rw [← he]
  refine specialize_discs ⟨_, p.k_grows.comp s.f.tendsto⟩ s.pp (s.wire I)
    (fun v z => s.display v A (slideDisc z)) ?_ ?_ ha
  · intro v
    exact ((s.m v).disc
      (lit_alongArc s.K.dial ra.weighs ht ra.boundG ra.boundF hr)).relabel (s.route_iso v A)
  · intro v z hz
    rw [he]
    refine s.stable v (ra.still (s.m v).midscale (tends_zoom hr z) ?_)
    refine (s.K.tiny_seqGerm _).mpr fun c _ => ?_
    filter_upwards [hz c, (Metric.tendsto_nhds.mp hr) 1 one_pos] with i hi hri
    rw [dist_zero_right] at hri
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hri.le).trans hi

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
end
end

end

section

/-!
# Direct sums of measured arcs

The sum of the composites of block projections with their inclusions is the identity. Applying
the gluing lemma to the induced maps on labels transfers the boundary relation from the
individual arcs to their direct sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Slices Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private lemma resolve (k : ℕ) (t : s.wire (I × D) k) :
    ∑ d : D, s.dualMap (project I d) k (s.dualMap (Slices.inject I d) k t) = t := by
  let f : Matrix (I × D) (I × D) ℤ →+ s.wire _ k := {
    toFun := fun M => s.dualMap M k t
    map_zero' := ComplexDigits.iAct_zero ..
    map_add' := fun _ _ => ComplexDigits.iAct_add .. }
  calc
    _ = f (∑ d : D, Slices.inject I d * project I d) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact ((congrArg (fun M => ComplexDigits.iAct _ M t) (transpose_mul ..)).trans
        (ComplexDigits.iAct_mul ..)).symm
    _ = t := by
      rw [Slices.total]
      exact (congrArg (fun M => ComplexDigits.iAct _ M t) transpose_one).trans (ComplexDigits.iAct_one ..)

abbrev stack (A : D → s.Transport I) : s.Transport (I × D) :=
  fun v i => glBlockDiagonal (fun d => A d v i)

lemma early_stack {G : D → Frame I ℂ} {a : D → Arc I}
    {H : Frame (I × D) ℂ} {b : Arc (I × D)} {A : D → s.Transport I}
    (r : Ready N H b)
    (hg : Pieces H G)
    (ha : ∀ z, Pieces (b.atPt z) (fun d => (a d).atPt z))
    (he : ∀ d, s.Early (A d) (G d) (a d)) :
    s.Early (s.stack A) H b := by
  have rt (x) := r.tame (K := s.K) (S := s.S) (s.punct x).tends
  have rg (d x) := (r.slice hg ha d).tame (K := s.K) (S := s.S) (s.punct x).tends
  refine reassemble s.pp.boundary _ _ 0 ?_
    (fun _ => s.wire I) _ he
    (fun d => s.dualMap (Slices.inject I d)) ?_
    (fun d => s.dualMap (project I d)) ?_ s.resolve
  · exact fun x => (s.band_display _ _ (rt x)).lower
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_inject (fun j => A j v i) d)
      (rg d x) (rt x) (inject_alongArc hg ha _ d)
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_project (fun j => A j v i) d)
      (rt x) (rg d x) (project_alongArc hg ha _ d)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
end
end

end

/-!
# Specialization of the moment diagram

Choose permutations of the initial labels that stabilize along the inner ultrafilter. The
sampled vertices then satisfy the boundary condition. Holding the dormant frame fixed,
transfer the relation through the path diagram to the moment frame. A single field
automorphism for each sample and index determines the required transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Places MomentPacking PolyAction ArithmeticPlane Kummer Flags PathTransport Variation Filter

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}

abbrev plan (P : ApproxData J y z U) (d : ℕ) : Plan where
  U := U
  k := P.k
  k_large := P.k_large
  k_grows := P.k_grows
  η := P.η
  margin := P.margin
  μ := P.μ
  P := Mon J d
  packet n v := P.packet n (samplePoints J d v)
  mass n v := P.mass n (samplePoints J d v)

namespace PathDiagram

variable [StateSpace.Facts] {d m : ℕ} {δ : ℝ} (e : PathDiagram y z d m)

section generic

variable {p : Plan} (s : MeasurementSystem p e.N δ)
variable (A : s.Transport (Big e.n (Option ι) m))
variable (B : s.Transport (Mon (Option ι) d))

/-- Bring in the seed; then freeze the dormant flag. -/
private lemma begin_solo (hs : s.Prime) (j : e.g.D)
    (hd : Seed s.f e.n s.b (e.target j) (s.twist A)) :
    s.Early A ((e.solo j).atPt 0) (e.solo j) := by
  have he := hs (e.target j) _ e.deg_le A hd
  unfold MeasurementSystem.Early MeasurementSystem.Eligible
  refine (congrArg (s.pp.boundary.Related _) (funext fun x => ?_)).mp he
  exact s.stable x.1 <| (e.ready j).freeze (e.solo_weighs j) (s.m x.1).midscale
    (s.punct x).tends (s.low x)

/-- Move through the diagram, using intertwining squares. -/
private lemma through (hs : s.Prime)
    (hd : ∀ j, Seed s.f e.n s.b (e.target j) (s.twist A))
    (hl : ∀ v, ∀ᶠ i in s.f.V, e.g.Links (A v i) (B v i).val) :
    s.Late B e.g.G₃ e.g.F₃ := by
  let T₀ := s.stack (D := e.g.D) (fun _ => A)
  obtain ⟨T₁, T₂, hX, hY, hZ⟩ :
      ∃ T₁ T₂, s.Compatible T₀ T₁ e.g.X ∧
        s.Compatible T₂ T₁ e.g.Y ∧ s.Compatible T₂ B e.g.Z := by
    unfold Flags.Diagram.Links at hl
    choose T₁ h using (fun v => (hl v).choice)
    choose T₂ h using (fun v => (h v).choice)
    exact ⟨T₁, T₂,
      fun v => (h v).mono fun _ hi => hi.1,
      fun v => (h v).mono fun _ hi => hi.2.1,
      fun v => (h v).mono fun _ hi => hi.2.2⟩
  have h₀ : s.Early T₀ e.g.G₀ e.g.F₀ :=
    s.early_stack e.r₀ e.pieces₀ e.pieces fun j => e.begin_solo s A hs j (hd j)
  have h₁ := s.early_push hX e.r₀ e.r₁ e.gen.centralX e.gen.activeX h₀
  have h₂ := s.early_pull hY e.r₂ e.r₁ e.gen.centralY e.gen.activeY h₁
  have h₂' := s.specialize_arc e.r₂ e.gen.trans₂ h₂
  exact s.late_push hZ e.r₂.toSetUp e.r₃ e.gen.centralZ e.gen.activeZ h₂'

end generic

variable (P : ApproxData J y z U) (s : MeasurementSystem (plan P d) e.N δ)

abbrev seedTransport (σ : Mon J d → s.f.I → Arch) :
    s.Transport (Big e.n (Option ι) m) :=
  fun v i => e.route P (s.f.n i) (σ v i)

abbrev momentTransport (σ : Mon J d → s.f.I → Arch) :
    s.Transport (Mon (Option ι) d) :=
  fun v i => MomentPacking.momentTransport d (χ (σ v i)) ((χ (σ v i)) ^ (m+1)) (P.b (s.f.n i) (σ v i))

private def stamp (i : s.f.I) (σ : Arch) :=
  ComplexDigits.pDual (s.b (s.f.n i)) (e.route P (s.f.n i) σ)

omit [StateSpace.Facts] in
private lemma settle {X : Type} [Finite X] (a : ℕ → X) :
    ∃ k, ∀ᶠ b in cloud, a b = a k := by
  obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ b in cloud, ∃ x, a b = x from .of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨k, hk⟩ := hx.exists
  exact ⟨k, hx.mono fun _ h => h.trans hk.symm⟩

private lemma seeded (σ : Mon J d → s.f.I → Arch)
    (h : ∀ v i, ∀ᶠ b in cloud, e.stamp P s i (s.f.σ i v b) = e.stamp P s i (σ v i))
    (j : e.g.D) :
    Seed s.f e.n s.b (e.target j) (s.twist (e.seedTransport P s σ)) := by
  refine ⟨fun n => e.trial P j n 1,
    fun i v b => e.trial P j (s.f.n i) (s.f.σ i v b), ?_⟩
  constructor
  · exact e.trial_height P j _ (plan P d).a_pos
  · intro v
    refine tendsto_def.mpr fun w hw => ?_
    change ∀ᶠ i in s.f.V, ∀ᶠ b in cloud, e.trial P j (s.f.n i) (s.f.σ i v b) ∈ w
    exact (s.f.eventually (e.trial_eventually P j hw)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v c _
    exact (s.f.eventually (e.trial_close P j c)).mono fun i hi =>
      .of_forall fun b => hi _ _ (s.f.mem i v b)
  · intro v
    exact (s.f.eventually (e.trial_rel P j)).mono fun i hi =>
      (h v i).mono fun b hb => ⟨P.fixes (s.f.mem i v b), hi _ _ (s.f.mem i v b), hb⟩

lemma execute [Curves.ProGalois] (hs : s.Prime) :
    ∃ σ : Mon J d → s.f.I → Arch,
      (∀ v i, σ v i ∈ P.packet (s.f.n i) (samplePoints J d v)) ∧
      s.Late (e.momentTransport P s σ) e.g.G₃ e.g.F₃ := by
  choose k hk using (fun v i => settle (fun b => e.stamp P s i (s.f.σ i v b)))
  let σ v i := s.f.σ i v (k v i)
  have h v i : σ v i ∈ P.packet (s.f.n i) (samplePoints J d v) := s.f.mem _ _ _
  refine ⟨σ, h, e.through s (e.seedTransport P s σ) _ hs (e.seeded P s σ hk) ?_⟩
  exact fun v => (s.f.eventually (e.links P)).mono fun i hi => hi _ _ (h v i)

end PathDiagram

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
