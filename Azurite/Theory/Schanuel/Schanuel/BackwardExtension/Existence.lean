/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/BackwardExtension/Existence.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Tail
public import Azurite.Theory.Schanuel.Schanuel.CAT.Rays
public import Azurite.Theory.Schanuel.Schanuel.Growth.ChangeOfLabels
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.TailBounds
public import Azurite.Theory.Schanuel.Schanuel.Growth.Recurrence
public import Azurite.Theory.Schanuel.Schanuel.Growth.NormalRegister
public import Azurite.Theory.Schanuel.Schanuel.Register.ProductLaws
public import Azurite.Theory.Schanuel.Schanuel.Register.GradeLaws
public import Azurite.Theory.Schanuel.Schanuel.Return.Projection
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiagonalClosure
public import Azurite.Theory.Schanuel.Schanuel.Signs.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.StepGrading
public import Azurite.Theory.Schanuel.Schanuel.Growth.NormalPairs
public import Azurite.Theory.Schanuel.Schanuel.Return.Bounds
public import Azurite.Theory.Schanuel.Schanuel.BackwardExtension.Sequence
public import Azurite.Theory.Schanuel.Schanuel.EllipticTest.Uniformity
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Quadrilateral
public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc
public import Azurite.Theory.Schanuel.Schanuel.Signs.Diamond
public import Azurite.Theory.Schanuel.OAI.Analysis.DirectedMetric
public import Azurite.Theory.Schanuel.Schanuel.Return.Cost
public import Azurite.Theory.Schanuel.Schanuel.Signs.Vertical

set_option linter.all false -- as in the upstream build

section

/-!
# Completeness of normal states

Symmetrize the directed cost on normal states to obtain a metric. For a free ultrafilter
this space is complete.
-/

@[expose] public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Filter Topology

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/-- States normal relative to `r`. The symmetrized defect gives the metric on this space. -/
@[ext]
structure NormalState (r : LimitState B X) where
  node : LimitState B X
  here : LimitState.Here r node

namespace NormalState

variable {r : LimitState B X}

lemma band (x : NormalState r) : x.node.Band 0 1 := x.here.band
lemma normal (x : NormalState r) : LimitState.Normal r x.node := x.here.normal

instance : SemilatticeInf (NormalState r) where
  le x y := x.node ≤ y.node
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h g := NormalState.ext (le_antisymm h g)
  inf x y := ⟨x.node ⊓ y.node,x.band.inf y.band,x.normal.inf y.normal⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

lemma le_iff {x y : NormalState r} : x ≤ y ↔ x.node ≤ y.node := Iff.rfl

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

def cost (x y : NormalState r) := (x.node.D y.node).toReal

@[simp] lemma cost_real (x y : NormalState r) : ofR (cost x y) = x.node.D y.node :=
  (x.normal.symm.trans y.normal).locality.D_real

lemma cost_nonneg (x y : NormalState r) : 0 ≤ cost x y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_zero,cost_real]
  exact LimitState.D_nonneg ..

lemma cost_zero {x y : NormalState r} : cost x y = 0 ↔ x ≤ y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_zero,cost_real,le_iff,LimitState.le_def]

lemma cost_triangle (x y z : NormalState r) : cost x z ≤ cost x y + cost y z := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_add,cost_real,cost_real,cost_real]
  exact LimitState.D_triangle ..

instance : MetricSpace (NormalState r) where
  dist x y := cost x y + cost y x
  dist_self x := by rw [cost_zero.mpr le_rfl,add_zero]
  dist_comm _ _ := add_comm ..
  dist_triangle x y z := by linarith [cost_triangle x y z,cost_triangle z y x]
  eq_of_dist_eq_zero {x y} h := by
    change cost x y + cost y x = 0 at h
    rw [add_eq_zero_iff_of_nonneg (cost_nonneg x y) (cost_nonneg y x),
      cost_zero,cost_zero] at h
    exact le_antisymm h.1 h.2

lemma dist_eq (x y : NormalState r) : dist x y = cost x y + cost y x := rfl

lemma cost_le_dist (x y : NormalState r) : cost x y ≤ dist x y :=
  le_add_of_nonneg_right (cost_nonneg y x)

lemma D_le_iff (x y : NormalState r) (ε : ℝ) : x.node.D y.node ≤ ofR ε ↔ cost x y ≤ ε := by
  rw [← cost_real,(algebraMap_strictMono (RealGerm B.U)).le_iff_le]

lemma tendsto {p : ℕ → NormalState r} {x : NormalState r} :
    Tendsto p atTop (𝓝 x) ↔
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (p n).node.D x.node ≤ ofR ε ∧ x.node.D (p n).node ≤ ofR ε := by
  simp only [D_le_iff,Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_,fun h ε hε => ?_⟩
  · filter_upwards [h ε hε] with n hn
    exact ⟨(cost_le_dist ..).trans hn.le,
      ((cost_le_dist ..).trans_eq (dist_comm ..)).trans hn.le⟩
  · filter_upwards [h (ε/3) (by positivity)] with n hn
    rw [dist_eq]
    linarith [hn.1,hn.2]

instance [CAT.UL.Free B.U] : CompleteSpace (NormalState r) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro p hp
  obtain ⟨x,hx,h⟩ := LimitState.complete_here (fun n => (p n).node) (fun n => (p n).here)
    (fun ε hε => by
      obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hp ε hε
      exact ⟨N, fun m hm n hn => (D_le_iff ..).mpr ((cost_le_dist ..).trans
        (h _ hm _ hn).le)⟩)
  exact ⟨⟨x,hx⟩,tendsto.mpr h⟩

def orderedDistance (r : LimitState B X) : OrderedDistance (NormalState r) where
  D := cost
  nonneg := cost_nonneg
  zero_iff := cost_zero
  chain h g := by
    rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_add,cost_real,cost_real,cost_real]
    rw [le_iff] at h g
    rw [LimitState.D_of_le (h.trans g),LimitState.D_of_le g,LimitState.D_of_le h,sub_add_sub_cancel]
  triangle := cost_triangle
  symm := dist_eq

@[simp] lemma orderedDistance_D_real (x y : NormalState r) : ofR ((orderedDistance r).D x y) = x.node.D y.node :=
  cost_real x y

end NormalState
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-!
# Restriction to high bits

Split the width into a low and a high part. If the low part vanishes, restriction
preserves the directed distance and reflects normality on the initial interval.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Growth.LimitState

variable {ι α : Type}

structure BitSplit (M : DigitScale ι) where
  L : ι → ℕ
  le_N : L ≤ M.N
  short : M.eval (fun i => (L i : ℝ)) ≤ 3

namespace BitSplit

variable {M : DigitScale ι} (C : BitSplit M)

def high := C.L + M.N

def low := M.N - C.L

lemma width_eq : M.width = C.low + C.high := by
  rw [low,high,← add_assoc]
  ext i; simp only [Pi.sub_apply,Pi.add_apply,DigitScale.width,Nat.sub_add_cancel (C.le_N i)]

lemma high_le : C.high ≤ M.width := by rw [C.width_eq]; exact le_add_self

lemma N_le : M.N ≤ C.high := le_add_self

lemma L_le : C.L ≤ C.high := le_self_add

lemma low_le : C.low ≤ M.width := by rw [C.width_eq]; exact le_self_add

lemma finite (α : Type) [Finite α] :
    ∃ c : ℝ, M.mass (fun i => ComplexDigits (C.L i) α) ≤ algebraMap ℝ _ c := by
  rw [bus_mass]
  refine ⟨Nat.card α * (2 * Real.log 2) * 3,?_⟩
  rw [map_mul _ _ 3,map_ofNat _ 3]
  apply mul_le_mul_of_nonneg_left C.short
  simpa only [map_zero] using (algebraMap_strictMono (RealGerm M.U)).monotone
    (show 0 ≤ Nat.card α * (2 * Real.log 2) by positivity)

variable [StateSpace.Facts] [Finite α]

/-- Interval above marker whose low grade is still cold. -/
structure Cold (j : FullRegister M α) : Prop where
  band : j.Band 0 1
  marker_le : FullRegister.marker M α ≤ j
  lowBits_eq : lowBits C.low j = anchor _ _ 0

lemma Cold.gain {j : FullRegister M α} (h : C.Cold j) :
    (highBits C.high j).length - (highBits C.high (anchor _ _ 0 : FullRegister M α)).length =
      j.length - (anchor _ _ 0 : FullRegister M α).length := by
  rw [length_sub_highBits_iff C.width_eq h.band.lower,h.lowBits_eq,lowBits_anchor C.low_le]

variable [DigitScale.Facts]

lemma marker_high :
    highBits C.high (FullRegister.marker M α) = step _ _ _ C.L := by
  rw [FullRegister.marker, highBits_step C.high_le]
  congr 1
  ext i; simp only [high, Pi.sub_apply, Pi.add_apply,DigitScale.width]
  have : C.L i ≤ M.N i := C.le_N i
  omega

lemma split_marker_high :
    relabel (bitsChart α (show C.high = C.L + M.N from rfl))
      (highBits C.high (FullRegister.marker M α)) =
      pack (anchor _ _ 0) (anchor _ _ 1) := by
  rw [marker_high]
  exact step_split ..

lemma high_marker_normal :
    Normal (anchor _ _ 1) (highBits C.high (FullRegister.marker M α)) := by
  rw [marker_high]
  have e : C.high = C.L + M.N := rfl
  obtain ⟨_,hc⟩ := C.finite α
  apply normal_reflect
    (normal_of_mass (lowBits C.L _) (lowBits C.L _) hc) _ _
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
  · apply Eq.ge
    rw [Signs.low_high_iff e (band_step ..).upper,
      highBits_above e (band_step ..) le_rfl, highBits_anchor C.N_le]
  · rw [LimitState.le_def.mp (band_step ..).upper]
    exact D_nonneg ..

lemma Cold.here {j : FullRegister M α} (h : C.Cold j) :
    Here (FullRegister.marker M α) j := by
  refine ⟨h.band, ?_⟩
  have m := (FullRegister.band_marker M α).lower
  exact normal_reflect
    ((C.high_marker_normal).symm.middle (highBits_mono C.high_le h.marker_le)
      (h.band.highBits C.high_le).upper)
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨m,h.marker_le⟩ ⟨h.band.lower,le_rfl⟩).ge
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨h.band.lower,le_rfl⟩ ⟨m,h.marker_le⟩).ge
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)

end BitSplit

open Signs

lemma starts_resolved [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι} [Finite α]
    {x : FullRegister M α} (hx : x.Band 0 1) (h : FullRegister.marker M α ≤ x) :
    Resolved (FullRegister.marker M α) x := by
  refine ⟨0, ?_⟩
  have e : M.width = M.N+M.N := rfl
  have w : M.width = cut M 0 + M.N := by
    ext; simp only [cut,DigitScale.width,Pi.add_apply,zero_mul,Nat.ceil_zero,add_zero,
      min_eq_right (Nat.le_add_right _ _)]
  exact (low_high_iff w h).mpr ((highBits_above e (FullRegister.band_marker ..) le_rfl).trans
    (highBits_above e hx h).symm)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
end

end

section

/-!
# Comparing return projections

On pairs of normal states, the return defines a nonexpansive projection. Restriction to
the high bits compares this projection with the projection on the restricted states.
-/

@[expose] public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Return Register Growth.LimitState

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} {s : RotationTree ι GaussianGL → Prop} {n : ι → ℕ}

section packet
variable {B : ScaledFamily ι} {a : Register B n α}

def packet (u : NormalState a × NormalState a) := pair u.1.node u.2.node

lemma packet_here (u : NormalState a × NormalState a) : Here (pair a a) (packet u) :=
  u.1.here.pair u.2.here

lemma packet_pairDefect (u v : NormalState a × NormalState a) :
    algebraMap ℝ _ ((NormalState.orderedDistance a).pairDefect u v) = D (packet u) (packet v) := by
  rw [packet,packet,OrderedDistance.pairDefect,map_add,NormalState.orderedDistance_D_real,NormalState.orderedDistance_D_real,D_pair]

lemma packet_le {u v : NormalState a × NormalState a} : packet u ≤ packet v ↔ u ≤ v := pair_le_pair

lemma packet_inj : Function.Injective (packet (a := a)) := fun _ _ eq =>
  le_antisymm (packet_le.mp eq.le) (packet_le.mp eq.ge)

end packet

/-- A projection base which splits over two copies of the normal state space. -/
structure ProjectionBase (s : RotationTree ι GaussianGL → Prop) (a : Register M.toScaledFamily n α) where
  base : Register M.toScaledFamily n (α⊕α)
  seat : Seat s base
  split : ∃ x y : Register M.toScaledFamily n α, pair x y = base
  normal : Normal base (pair a a)
  charged : Charged s

namespace ProjectionBase

def hot (hs : Charged s) :
    ProjectionBase s (anchor M.toScaledFamily _ 1 : Register _ n α) where
  base := anchor _ _ 1
  seat := seat_hot _
  split := ⟨_,_,pair_anchor _⟩
  normal := by rw [pair_anchor]
  charged := hs

variable {a : Register M.toScaledFamily n α} (b : ProjectionBase s a)

lemma here (u : NormalState a × NormalState a) : Here b.base (packet u) :=
  ⟨(packet_here u).band,b.normal.trans (packet_here u).normal⟩

def fitted (u : NormalState a × NormalState a) :=
  fit s b.base u.1.node u.2.node

variable [Return.Facts]

lemma pair_fitted (u : NormalState a × NormalState a) :
    pair (b.fitted u).1 (b.fitted u).2 = press s b.base (packet u) :=
  (projectionLaws M).pair_fit b.charged b.seat b.split (b.here u)

lemma fitted_here (u : NormalState a × NormalState a) :
    Here a (b.fitted u).1 ∧ Here a (b.fitted u).2 := by
  rw [← here_pair,pair_fitted]
  have h := (projectionLaws M).here_press b.seat (b.here u)
  exact ⟨h.band,b.normal.symm.trans h.normal⟩

def projectPair (u : NormalState a × NormalState a) : NormalState a × NormalState a :=
  (⟨_,(b.fitted_here u).1⟩,⟨_,(b.fitted_here u).2⟩)

lemma packet_projectPair (u : NormalState a × NormalState a) :
    packet (b.projectPair u) = press s b.base (packet u) :=
  b.pair_fitted u

def projection : PairProjection (NormalState.orderedDistance a) where
  run := b.projectPair
  idem u := by
    apply packet_inj
    rw [packet_projectPair,packet_projectPair]
    exact press_idem M b.seat (b.here u)
  nonexp u v := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le, packet_pairDefect, packet_pairDefect,
      packet_projectPair, packet_projectPair]
    exact (projectionLaws M).D_press b.seat (b.here u) (b.here v)

lemma packet_run (u : NormalState a × NormalState a) :
    packet (b.projection.run u) = press s b.base (packet u) :=
  b.pair_fitted u

lemma fixed_iff {u : NormalState a × NormalState a} :
    b.projection.run u = u ↔ MetricFixed s (packet u) := by
  rw [← packet_inj.eq_iff,packet_run]
  exact press_eq_iff M b.seat (b.here u)

end ProjectionBase

abbrev HighState (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :=
  NormalState (anchor M.toScaledFamily _ 1 : Register _ n α)

abbrev MarkerState (M : DigitScale ι) (α : Type) [Finite α] :=
  NormalState (FullRegister.marker M α)

namespace BitSplit

variable (C : BitSplit M) [DigitScale.Facts]

def κ (x : MarkerState M α) : HighState M C.high α :=
  ⟨highBits C.high x.node, x.band.highBits C.high_le,
    C.high_marker_normal.trans (x.normal.highBits C.high_le)⟩

lemma packet_κ (u : MarkerState M α × MarkerState M α) :
    packet (Prod.map C.κ C.κ u) = highBits C.high (packet u) :=
  (highBits_pair C.high_le ..).symm

lemma D_κ (x y : MarkerState M α) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) ≤ (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact D_highBits C.high_le ..

variable {C}

def Cold.top {j : FullRegister M α} (h : C.Cold j) : MarkerState M α := ⟨j,h.here C⟩

lemma Cold.exact_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) = (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact (intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩

lemma Cold.inf_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    C.κ (x ⊓ y) = C.κ x ⊓ C.κ y :=
  NormalState.ext ((intervalContraction_highBits C.high_le).inf (h.gain C)
    ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩)

variable (C)

lemma compare_κ [Return.Facts] (b : ProjectionBase s (FullRegister.marker M α)) (u : MarkerState M α × MarkerState M α) :
    Prod.map C.κ C.κ (b.projection.run u) ≤
      (ProjectionBase.hot b.charged).projection.run (Prod.map C.κ C.κ u) := by
  rw [← packet_le,packet_κ,ProjectionBase.packet_run,ProjectionBase.packet_run,packet_κ]
  refine (projectionLaws M).highBits_press C.high_le b.seat (seat_hot _) ?_ (b.here u)
  refine Normal.trans ?_ (b.normal.symm.highBits C.high_le)
  change Normal (anchor _ _ 1) _
  rw [highBits_pair C.high_le, ← pair_anchor]
  exact C.high_marker_normal.pair C.high_marker_normal

end BitSplit

open Filter Topology

lemma NormalState.sqLim {B : ScaledFamily ι} {a : Register B n α} {u : ℕ → NormalState a} {v}
    (h : Tendsto u atTop (𝓝 v)) :
    SqLim (fun i => (u i).node) v.node :=
  .of_D (fun _ => NormalState.band _) v.band (NormalState.tendsto.mp h)

/-! ## Projection at the initial pair -/

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

def bitSplit : BitSplit M where
  L := L
  short := h.short
  le_N := h.le_N

def eligible : RotationTree ι GaussianGL → Prop :=
  Eligible M h.bitSplit.high (pair a b)

include h

lemma geA : FullRegister.marker M Unit ≤ a := h.meet ▸ inf_le_right
lemma geB : FullRegister.marker M Unit ≤ b := h.meet ▸ inf_le_left

lemma fits' : EllipticReturn.Fits M.U h.eligible := h.fits

lemma fast : MetricFixed h.eligible (pair a b) := fast_seed M h.bitSplit.high _

lemma fast_high :
    MetricFixed h.eligible (pair (highBits h.bitSplit.high a) (highBits h.bitSplit.high b)) :=
  highBits_pair h.bitSplit.high_le a b ▸ fast_seed_high M h.bitSplit.high (pair a b)

lemma charged : Charged h.eligible :=
  charged_eligible h.bitSplit.high_le (imaginaryInvariant_maxwell h.maxwellA) (imaginaryInvariant_maxwell h.maxwellB)

lemma modest : Modest M h.eligible := modest_eligible M h.bitSplit.high _

variable [DigitScale.Facts]

lemma cold : h.bitSplit.Cold (b ⊔ a) :=
  ⟨h.tightB.band.sup h.tightA.band,h.geB.trans le_sup_left,h.low⟩

lemma custA : RegisterBounds a where
  tight := h.tightA
  maxwell := h.maxwellA
  liftable := h.liftableA
  here := ⟨h.tightA.band,(h.cold.here h.bitSplit).normal.middle h.geA le_sup_right⟩

lemma custB : RegisterBounds b where
  tight := h.tightB
  maxwell := h.maxwellB
  liftable := h.liftableB
  here := ⟨h.tightB.band,(h.cold.here h.bitSplit).normal.middle h.geB le_sup_left⟩

def projectionBase : ProjectionBase h.eligible (FullRegister.marker M Unit) where
  base := pair a b
  seat := ⟨(h.custA.here.pair h.custB.here).band,h.fast⟩
  split := ⟨_,_,rfl⟩
  normal := (h.custA.here.pair h.custB.here).normal.symm
  charged := h.charged

variable [Return.Facts] [Return.BoundsStable]

def comparison : ProjectionComparison h.projectionBase.projection
    (ProjectionBase.hot (M := M) (n := h.bitSplit.high) (α := Unit) h.charged).projection where
  κ := h.bitSplit.κ
  nonexp := h.bitSplit.D_κ
  compare := h.bitSplit.compare_κ h.projectionBase
  top := h.cold.top
  exact_below := h.cold.exact_κ
  inf_below := h.cold.inf_κ
  keep x := RegisterBounds x.node
  keep_inf hx hy := hx.inf hy
  stop {q m} hq hm := by
    obtain ⟨t,hq,keep,maps,closed⟩ := regBounds_stop h.charged h.modest h.fast h.custA h.custB hq hm
    refine ⟨NormalState.node ⁻¹' t,hq, fun _ hx => keep _ hx,?_,fun _ hx => maps _ hx⟩
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx hy
    exact closed _ _ hx y.here (NormalState.sqLim hy)

end Seed
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
end

end

/-!
# Existence of a descending sequence

The diamond identity relates positive and conjugate steps. Backward extension and
vertical propagation give a sequence preserving activity and resolution at every step.
-/

public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

/-! ## Backward extension on the high bits

Joint projection and elliptic calibration define fixed edges. Equality of the directed
distances is needed only on these edges. -/

namespace BackwardExtension

open Growth.LimitState Register Return Filter Topology

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}

lemma AdmissiblePair.ellipticTest {x y : Register M.toScaledFamily n α} (h : AdmissiblePair s x y) :
    EllipticTest s x y :=
  .of_fast h.fast h.left.finance h.right.finance

lemma balance (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    Balance M s := by
  intro n α _ x y h
  exact h.ellipticTest.norm hc hl hf h.left.here h.right.here

lemma AdmissibleState.tendsto {x : ℕ → HighState M n α} {y}
    (hx : ∀ i, AdmissibleState (x i).node) (h : Tendsto x atTop (𝓝 y)) :
    AdmissibleState y.node :=
  ⟨y.here, finance_of_sqLim (.const _) (NormalState.sqLim h) (fun i => (hx i).finance)⟩

section
variable [Return.Facts]

lemma admissiblePair_run (hc : Charged s) {x y : HighState M n α} (hx : AdmissibleState x.node) (hy : AdmissibleState y.node) :
    let z := (ProjectionBase.hot hc).projection.run (x, y)
    AdmissiblePair s z.1.node z.2.node := by
  intro z
  have hs : AdmissibleState (pair z.1.node z.2.node) := by
    change AdmissibleState (packet z)
    rw [show z = _ from rfl, ProjectionBase.packet_run]
    exact ⟨(projectionLaws M).here_press (seat_hot _) (hx.pair hy).here,
      finance_hot_press M (hx.pair hy).here (hx.pair hy).finance⟩
  obtain ⟨h₁, h₂⟩ := admissibleState_pair.mp hs
  exact ⟨h₁, h₂, (ProjectionBase.hot hc).fixed_iff.mp ((ProjectionBase.hot hc).projection.idem _)⟩

@[expose] def fixedEdges (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    FixedEdges (ProjectionBase.hot (M := M) (n := n) (α := α) hc).projection where
  edge x := AdmissiblePair s x.1.node x.2.node
  fixed hx := (ProjectionBase.hot hc).fixed_iff.mpr hx.fast
  edge_inf hx hy := hx.inf hy
  edge_above {x y} hx le hy :=
    ⟨hx.left.above le.1 y.1.band.upper, hx.right.above le.2 y.2.band.upper,
      (ProjectionBase.hot hc).fixed_iff.mp hy⟩
  balance hx hy := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
      NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
    exact Balance.match_D (balance hc hl hf) hx hy
  cal := {x | AdmissibleState x.1.node ∧ AdmissibleState x.2.node ∧ EllipticTest s x.1.node x.2.node}
  closed := by
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx h
    rw [nhds_prod_eq] at h
    exact ⟨AdmissibleState.tendsto (fun i => (hx i).1) h.fst, AdmissibleState.tendsto (fun i => (hx i).2.1) h.snd,
      EllipticTest.lim (fun i => (hx i).2.2) (NormalState.sqLim h.fst) (NormalState.sqLim h.snd)⟩
  calibrated h := ⟨h.left, h.right, h.ellipticTest⟩
  inj {x y} hx hy eq := NormalState.ext <| (hx.2.2.inj hy.2.2 hc hl hf
    x.1.here x.2.here y.1.here y.2.here).mpr (congrArg NormalState.node eq)
  swing {x y} hx hy :=
    let p := admissiblePair_run hc hx.1 hy.left
    let q := admissiblePair_run hc hx.2.1 hy.right
    let z := hx.2.2.ladder hy.ellipticTest hc x.1.here x.2.here y.1.here y.2.here
    ⟨p, q, ⟨p.left, q.left, z.1⟩, p.right, q.right, z.2⟩

end

variable [DigitScale.Facts]

lemma BitSplit.admissibleState_marker (C : BitSplit M) :
    AdmissibleState (highBits C.high (FullRegister.marker M α)) := by
  refine ⟨⟨(FullRegister.band_marker M α).highBits C.high_le, C.high_marker_normal⟩, ?_⟩
  have e := qIso_bitsChart M α (show C.high = C.L+M.N from rfl)
  rw [← finance_relabel_iff e, C.split_marker_high, relabel_anchor e,
    ← pack_anchor, finance_pack_iff]
  exact ⟨finance_of_mass (C.finite α) _ _, .refl _⟩

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

/-- The full edge relation. -/
structure FixedPair (x y : FullRegister M Unit) : Prop where
  left : RegisterBounds x
  right : RegisterBounds y
  cold : x ≤ b ⊔ a
  cold' : y ≤ b ⊔ a
  fast : MetricFixed h.eligible (pair x y)
  high : AdmissiblePair h.eligible (highBits h.bitSplit.high x) (highBits h.bitSplit.high y)

lemma fixedPair : h.FixedPair a b where
  left := h.custA
  right := h.custB
  cold := le_sup_right
  cold' := le_sup_left
  fast := h.fast
  high :=
    ⟨h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geA)
        (h.custA.band.highBits h.bitSplit.high_le).upper,
      h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geB)
        (h.custB.band.highBits h.bitSplit.high_le).upper,
      h.fast_high⟩

variable (hl : Lit M) [Return.Facts] [BoundsStable]

lemma fixedPair_iff (x y : MarkerState M Unit) :
    h.FixedPair x.node y.node ↔
      h.comparison.AdmissibleEdge (fixedEdges h.charged hl h.fits') (x, y) :=
  let e := h.projectionBase.fixed_iff (u := (x, y))
  ⟨fun l => ⟨⟨l.cold, l.cold'⟩, l.left, l.right, e.mpr l.fast, l.high⟩,
    fun l => ⟨l.first, l.second, l.le.1, l.le.2, e.mp l.fixed, l.high⟩⟩

variable {h}
include hl

lemma FixedPair.next {x y} (l : h.FixedPair x y) :
    ∃ z ≤ x, h.FixedPair z (x ⊓ y) := by
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨z, zx, l'⟩ := ProjectionComparison.meet ((h.fixedPair_iff hl ⟨_, l.left.here⟩ ⟨_, l.right.here⟩).mp l)
  exact ⟨z.node, zx, (h.fixedPair_iff ..).mpr l'⟩

end Seed
end BackwardExtension

/-! ## Signs and ascent -/

namespace BackwardExtension

open Growth.LimitState Register FullRegister Return Signs

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι}

structure StepBounds (x : FullRegister M Unit) : Prop where
  tight : Tight x
  maxwell : Maxwell M x

/-- Positive step, measured against the seed step μ → b. -/
structure PositiveStep (b x y : FullRegister M Unit) : Prop where
  lower : StepBounds x
  upper : StepBounds y
  le : x ≤ y
  pos : Pos x y
  cost : y.length - x.length = 1
  resolved : Resolved x y
  active_eq {z : MovingFlags.UltraGerm M.U ℂ} : M.K.log.Sub z →
    active x y z = active (marker M Unit) b z

@[expose] def ConjugateStep (b x y : FullRegister M Unit) : Prop := PositiveStep b (conj x) (conj y)

variable {b x y x' y' : FullRegister M Unit}

lemma stepBounds [Microstates.Ready] (h : RegisterBounds x) : StepBounds x := ⟨h.tight, h.maxwell⟩

lemma ConjugateStep.le (h : ConjugateStep b x y) : x ≤ y :=
  conj_le_conj.mp (PositiveStep.le h)

lemma PositiveStep.across (h : PositiveStep b x y) : ConjugateStep b (conj x) (conj y) := by
  rwa [ConjugateStep, conj_conj, conj_conj]

variable [DigitScale.Facts]

lemma StepBounds.inf (hx : StepBounds x) (hy : StepBounds y) : StepBounds (x ⊓ y) :=
  ⟨hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell⟩

lemma StepBounds.from_conj (h : StepBounds (conj x)) : StepBounds x := by
  rw [← conj_conj x]
  exact ⟨h.tight.conj, h.maxwell.conj⟩

lemma PositiveStep.swap {t : FullRegister M Unit} (hx : PositiveStep b x t) (hy : ConjugateStep b y t) :
    x ⊔ y = t ∧ PositiveStep b (x ⊓ y) y := by
  have ly := hy.le
  unfold ConjugateStep at hy
  have ry := hy.lower.from_conj
  obtain ⟨eq, res⟩ := corner hx.lower.tight ry.tight hx.upper.tight
    hx.lower.maxwell ry.maxwell hx.upper.maxwell hx.le ly hx.pos
    (by simpa only [conj_conj] using hy.pos.conj)
    hx.resolved (by simpa only [conj_conj] using hy.resolved.conj)
    (by
      refine ⟨1, ?_⟩
      rw [map_one, ← D_conj, D_of_le hy.le, hy.cost])
  exact ⟨eq, {
    lower := hx.lower.inf ry
    upper := ry
    le := inf_le_right
    pos := hx.pos.swap hx.lower.tight.band hx.upper.tight.band ry.tight.band ry.maxwell ly
    cost := by
      have val := valuation x y
      rw [eq] at val
      linarith [hx.cost]
    resolved := res.sub le_rfl inf_le_right ly
    active_eq hz := by
      rw [active_swap hx.lower.tight.band ry.tight.band hx.lower.maxwell ry.maxwell hz, eq]
      exact hx.active_eq hz
  }⟩

lemma diamond (b : FullRegister M Unit) : Diamond (PositiveStep b) (ConjugateStep b) where
  pos h := h.le
  neg h := h.le
  cross hx hy := by
    obtain ⟨eq, u⟩ := hx.swap hy
    refine ⟨eq, u, ?_⟩
    rw [ConjugateStep, inf_comm, conj_inf]
    exact (PositiveStep.swap hy hx.across).2

open Relation

lemma resolved_path (p : ReflTransGen (PositiveStep b) x y) : Resolved x y := by
  induction p with
  | refl => exact .refl _
  | tail p h ih => exact ih.trans h.resolved ((diamond b).close.pos p) h.le

omit [DigitScale.Facts] in
lemma conjugate_path (p : ReflTransGen (PositiveStep b) x y) :
    ReflTransGen (ConjugateStep b) (conj x) (conj y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.across

lemma rectangle (p : ReflTransGen (PositiveStep b) x y) (real : conj y = y) :
    x ⊔ conj x = y ∧ Resolved (x ⊓ conj x) y := by
  have q := conjugate_path p
  have r := (resolved_path p).conj
  rw [real] at q r
  obtain ⟨eq, s, _⟩ := (diamond b).close.cross p q
  exact ⟨eq, (resolved_path s).trans r inf_le_right ((diamond b).close.neg q)⟩

variable [Microstates.Ready]

/-- Restrict both endpoints of a step to states satisfying the register bounds. -/
structure BoundedStep (R : FullRegister M Unit → FullRegister M Unit → Prop) (x y : FullRegister M Unit) : Prop where
  lower : RegisterBounds x
  upper : RegisterBounds y
  step : R x y

lemma boundedStep_diamond [BoundsStable] (b : FullRegister M Unit) :
    Diamond (BoundedStep (PositiveStep b)) (BoundedStep (ConjugateStep b)) where
  pos h := h.step.le
  neg h := h.step.le
  cross hx hy :=
    let ⟨e, u, v⟩ := (diamond b).cross hx.step hy.step
    let c := hx.lower.inf hy.lower
    ⟨e, ⟨c, hy.lower, u⟩, c, hx.lower, v⟩

namespace Seed

variable {L : ι → ℕ} {a : FullRegister M Unit} (h : Seed L a b)

include h

omit [DigitScale.Facts] in
lemma base_meet : a ⊓ b = marker M Unit := (inf_comm ..).trans h.meet

lemma start [BoundsStable] :
    BoundedStep (PositiveStep b) (a ⊓ b) b ∧ BoundedStep (ConjugateStep b) (a ⊓ b) a := by
  rw [h.base_meet]
  have c : RegisterBounds (marker M Unit) := h.base_meet ▸ h.custA.inf h.custB
  have r : PositiveStep b (marker M Unit) b :=
    ⟨stepBounds c, stepBounds h.custB, h.geB, h.pos, by rw [h.cost, add_sub_cancel_left],
      starts_resolved h.custB.band h.geB, fun _ => rfl⟩
  have s := r.across
  rw [conj_marker, h.flip] at s
  exact ⟨⟨c, h.custB, r⟩, c, h.custA, s⟩

lemma horizontal (hx : RegisterBounds x) (hy : RegisterBounds y) (l : x ≤ y) (g : y ≤ b ⊔ a) :
    Edge h.bitSplit.high x y where
  lower := hx.tight
  upper := hy.tight
  base := hx.maxwell
  peak := hy.maxwell
  le := l
  keeps := (intervalContraction_highBits h.bitSplit.high_le).length_sub (h.cold.gain h.bitSplit)
    ⟨hy.band.lower, g⟩ ⟨hx.band.lower, l.trans g⟩

variable [∀ i, (M.arena i).Buffered] [Return.Facts] (hl : Lit M)
include hl

lemma positiveStep_of_fixedPair (l : h.FixedPair x y) (u : h.FixedPair x' y') (le : x ≤ x')
    (v : PositiveStep b y y') : PositiveStep b x x' := by
  have bal : Balance M h.eligible := balance h.charged hl h.fits'
  have g : Square h.eligible h.bitSplit.high x x' y y' :=
    ⟨h.horizontal l.left u.left le u.cold, h.horizontal l.right u.right v.le u.cold',
      l.fast, u.fast, l.high⟩
  exact {
    lower := stepBounds l.left
    upper := stepBounds u.left
    le := le
    cost := by
      rw [← g.first.keeps, bal.length u.high, bal.length l.high, g.second.keeps]
      exact v.cost
    resolved := (bal.resolved h.bitSplit.N_le h.bitSplit.high_le l.high u.high le v.le).mpr v.resolved
    pos := g.pos h.modest h.bitSplit.high_le h.charged hl h.fits' v.pos
    active_eq hz := (g.active_eq h.modest h.bitSplit.high_le bal hz).trans (v.active_eq hz)
  }

lemma nonempty_descendingSequence [BoundsStable] : Nonempty (DescendingSequence b) := by
  obtain ⟨p, zero, g⟩ := (boundedStep_diamond b).weave h.FixedPair (fun l => l.next hl)
    (fun l u le v => ⟨l.left, u.left, h.positiveStep_of_fixedPair hl l u le v.step⟩)
    h.fixedPair h.start.2 h.start.1
  rw [h.base_meet] at zero
  have path (j) : ReflTransGen (PositiveStep b) (p j) (p 0) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact ih.head (g j).step
  have rect (j) := rectangle (path j) (by rw [zero, conj_marker])
  exact ⟨{
    p := p
    zero := zero
    anti := antitone_nat_of_succ_le fun j => (g j).step.le
    tight j := (g j).upper.tight
    maxwell j := (g j).upper.maxwell
    liftable j := (g j).upper.liftable
    pos j := (g j).step.pos
    cost j := (g j).step.cost
    normal j := by rw [zero]; exact (g j).upper.here.normal
    transverse j := (rect j).1
    resolved j := (rect j).2
    active_eq j := (g j).step.active_eq
  }⟩

end Seed
end BackwardExtension

theorem BackwardExtension.SequenceExistence.of_estimates [DigitScale.Facts] [Return.Facts] [Return.BoundsStable] :
    BackwardExtension.SequenceExistence where
  exists_sequence := by
    intro _ _ ι M _ hl L a b h
    exact h.nonempty_descendingSequence hl

end OAI.NumberTheory.Transcendence.Schanuel
