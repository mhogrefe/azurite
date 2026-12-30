/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Leakage/DiskCharts.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Leakage.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Radial
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Azurite.Theory.Schanuel.Curves.Punctured
public import Azurite.Theory.Schanuel.Shared.TaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Azurite.Theory.Schanuel.Curves.Cover.Defs
public import Azurite.Theory.Schanuel.MumfordTate.L.MatSeries

set_option linter.all false -- as in the upstream build

section

/-!
# Geometry of lifted disks

Robust finite menus of disks, and choice of the two circle radii.
Auxiliary to the assembly proof of `DiskCalibration`.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

lemma gap (hH : 4 ≤ H) (r s : ℝ) (h : r + H ≤ s) :
    16 * exp r ≤ exp s := by
  have h16 : 16 ≤ exp H := calc
    _ = (2:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) MumfordTate.L.Paid.two_le_exp _
    _ ≤ _ := by rw [← Real.exp_natCast_mul]; simpa using hH
  calc
    _ ≤ exp H * exp r := by gcongr
    _ ≤ _ := by rw [mul_comm, ← Real.exp_add]; exact Real.exp_le_exp.mpr h

def radius (H : ℝ) := exp (-2 * H) / 2

def RadiusOK (H b : ℝ) : Prop := radius H / 2 ≤ b ∧ b ≤ radius H

lemma radius_pos (H : ℝ) : 0 < radius H := half_pos (Real.exp_pos _)

lemma RadiusOK.pos {b : ℝ} (h : RadiusOK H b) : 0 < b :=
  (half_pos (radius_pos H)).trans_le h.1

lemma RadiusOK.upper {b : ℝ} (h : RadiusOK H b) : b ≤ exp (-2 * H) :=
  h.2.trans (half_le_self (Real.exp_pos _).le)

lemma radius_lower (hH : 4 ≤ H) :
    8 * exp (-3 * H) ≤ radius H := by
  unfold radius
  linarith [gap hH (-3*H) (-2*H) (by linarith)]

lemma RadiusOK.lower {b : ℝ} (h : RadiusOK H b) (hH : 4 ≤ H) : exp (-3 * H) ≤ b := by
  linarith [radius_lower hH, Real.exp_pos (-3*H), h.1]

def queried (H : ℝ) (P R : ℂ) : Set ℂ :=
  { z | dist z R ≤ exp (-2 * H) ∧ exp (-3 * H) ≤ dist z P }

lemma compact_queried (H : ℝ) (P R : ℂ) : IsCompact (queried H P R) :=
  (isCompact_closedBall R (exp (-2 * H))).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))

variable {P R : ℂ}

lemma circle (hH : 4 ≤ H) (P : ℂ) {r : ℂ} (hr : dist r R ≤ exp (-6 * H)) :
    ∃ b : ℝ, RadiusOK H b ∧ ∀ z : ℂ, dist z r = b → z ∈ queried H P R := by
  have low := radius_lower hH
  have pos := radius_pos H
  have aux (z : ℂ) (hz : dist z r ≤ radius H) : dist z R ≤ exp (-2 * H) := by
    unfold radius at hz
    linarith [gap hH (-6*H) (-2*H) (by linarith), Real.exp_pos (-6*H), dist_triangle z r R]
  by_cases h : dist r P ≤ radius H * 3 / 4
  · refine ⟨radius H, ⟨half_le_self pos.le, le_rfl⟩, fun z hz => ⟨aux z hz.le, ?_⟩⟩
    linarith [dist_triangle_right z r P]
  · have h2 := half_le_self pos.le
    refine ⟨radius H/2, ⟨le_rfl, h2⟩, fun z hz => ⟨aux z (hz.trans_le h2), ?_⟩⟩
    linarith [dist_triangle_left r P z]

lemma loose (hH : 4 ≤ H) {z : ℂ} (h : dist z P ≤ exp (-6 * H)) :
    z ∈ ball P (exp (-H)) :=
  h.trans_lt (Real.exp_lt_exp.mpr (by linarith))

lemma near_core (hH : 4 ≤ H) {z : ℂ} (core : Core L H P) (h : dist z P ≤ exp (-6 * H)) :
    Core L (H+1) z :=
  core.near (by linarith) (h.trans (Real.exp_le_exp.mpr (by linarith)))

lemma compact_core {s : Set ℂ} (hs : IsCompact s) (h : s ⊆ Meromorphic.Base L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ z ∈ s, Core L J z := by
  have ev : ∀ᶠ J in atTop, ∀ x ∈ Meromorphic.poles L, ∀ z ∈ s, exp (-J) ≤ dist z x := by
    rw [Finset.eventually_all]
    intro x hx
    have hx' : x ∉ s := fun hxs => h hxs hx
    obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx'
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hd)] with J hJ
    exact fun z hz => le_of_not_gt fun hlt => hb (hlt.trans hJ) hz
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨J, ⟨h0, h1⟩, he⟩ := (((eventually_ge_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C))).and ev).exists
  exact ⟨J, h0, fun z hz => ⟨(hC z hz).trans h1, fun x hx => he x hx z hz⟩⟩

section

variable {Z : Type} {p p' r r' : Point A Z}

/-- Actual endpoints are obtained by flat motion in the tiny ball. -/
structure NearbyMarkings (H : ℝ) (P : ℂ) (p p' : Point A Z) : Prop where
  near : dist p.z P ≤ exp (-6 * H)
  near' : dist p'.z P ≤ exp (-6 * H)
  move : p.move p'.z = p'

lemma NearbyMarkings.via (h : NearbyMarkings H P p p') (hH : 4 ≤ H) (core : Core L H P) {z z' : ℂ}
    (hz : z ∈ ball P (exp (-H))) (hz' : z' ∈ ball P (exp (-H))) :
    (p.move z).move z' = p'.move z' :=
  calc
    _ = p.move z' :=
      p.move_move (convex_ball ..) core.ball (loose hH h.near) hz hz'
    _ = (p.move p'.z).move z' :=
      (p.move_move (convex_ball ..) core.ball (loose hH h.near) (loose hH h.near') hz').symm
    _ = _ := by rw [h.move]

variable {u u' : ℂ → ℂ} {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    {l : ℂ → Point A Z}

lemma refollow (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    (hp : NearbyMarkings H P p p') (hr : NearbyMarkings H R r r')
    (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    (hu' : AnalyticOnNhd ℂ u' (closedBall 0 1))
    (hc : ∀ t ∈ closedBall (0:ℂ) 1, Core L J (u t))
    (hd : ∀ t ∈ closedBall (0:ℂ) 1, u' t ∈ ball (u t) (exp (-J)))
    (h0 : u 0 ∈ ball R (exp (-H))) (h0' : u' 0 ∈ ball R (exp (-H)))
    (hb : ∀ t ∈ good, u t ∈ ball P (exp (-H)))
    (hb' : ∀ t ∈ good, u' t ∈ ball P (exp (-H)))
    (f : Following p r u good perm l) :
    Following p' r' u' good perm (fun t => (l t).move (u' t)) where
  coord t ht := (l t).move_z ((hc t ht).ball (hd t ht))
  flat t ht := by
    have hx : u t ∈ ball (u t) (exp (-J)) := mem_ball_self (Real.exp_pos _)
    have hl : (l t).z ∈ ball (u t) (exp (-J)) := by rwa [f.coord t ht]
    filter_upwards [f.flat t ht,
      (hu t ht).continuousAt.eventually (isOpen_ball.mem_nhds hx),
      (hu' t ht).continuousAt.eventually (isOpen_ball.mem_nhds (hd t ht))] with t' ht' h h'
    rw [ht', (l t).move_move (convex_ball ..) (hc t ht).ball hl h h',
      (l t).move_move (convex_ball ..) (hc t ht).ball hl (hd t ht) h']
  start := by rw [f.start, hr.via hH coreR h0 h0']
  exit t ht := by
    rw [f.exit t ht, Point.shift_move, hp.via hH core (hb t ht) (hb' t ht)]

end

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

/-- Actual voyage, at one cloud index. -/
structure Leg (i : ι) (H K : ℝ) (p r : Point A (V i)) (z : ℂ) (m : Mask V)
    (u : ℂ → ℂ) (l : ℂ → Point A (V i)) : Prop
    extends Following p r u m.good (fun t => m.perm t i) l where
  center : u 0 = z
  analytic : AnalyticOnNhd ℂ u (closedBall 0 1)
  core : ∀ t ∈ closedBall (0:ℂ) 1, Core L K (u t)
  away : ∀ t ∈ closedBall (0:ℂ) 1, exp (-6 * H) ≤ dist (u t) p.z
  close : ∀ t ∈ m.good, dist (u t) p.z ≤ exp (-3 * H) / 4

lemma robust (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {z : ℂ} (hz : z ∈ queried H P R) {p r : EndpointFamily A V}
    {m : Mask V} {u : ℂ → ℂ} (v : MarkedDisk H P p r z m u) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' z' (K : ℝ),
      NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' →
      z' ∈ queried H P R → z' ∈ ball z δ → J ≤ K →
      ∃ u' l', Leg i H K p' r' z' m u' l' := by
  obtain ⟨J, hJ, hc⟩ := compact_core
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn v.analytic.continuousOn)
    v.base.image_subset
  refine ⟨min (exp (-6 * H)) (exp (-(J+1))), lt_min (Real.exp_pos _) (Real.exp_pos _),
    J+1, ?_⟩
  filter_upwards [v.lifted] with i ⟨l, hl⟩ p' r' z' K hp hr hz' hd hK
  let u' (t : ℂ) := u t + (z' - z)
  have ha : AnalyticOnNhd ℂ u' (closedBall 0 1) := v.analytic.add analyticOnNhd_const
  have h0 : u' 0 = z' := by simp [u', v.start]
  rw [mem_ball, lt_min_iff] at hd
  have d (t) : dist (u' t) (u t) = dist z' z := by simp [u', dist_eq_norm]
  have close (t : Circle) (ht : t ∈ m.good) : dist (u' t) P ≤ 2 * exp (-4 * H) := by
    have h1 : exp (-6 * H) ≤ exp (-4 * H) := Real.exp_le_exp.mpr (by linarith)
    linarith only [dist_triangle (u' t) (u t) P, v.close t ht, d t, hd.1, h1]
  refine ⟨u', fun t => (l t).move (u' t),
    ⟨?_, h0, ha, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · apply refollow hH core coreR hp hr v.analytic ha
      (fun t ht => hc _ (mem_image_of_mem _ ht)) _ _ _ _ _ hl
    · exact fun t ht => mem_ball.2 ((d t).trans_lt
        (hd.2.trans (Real.exp_lt_exp.mpr (by linarith))))
    · exact v.start ▸ hz.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · exact h0 ▸ hz'.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · exact fun t ht => (v.close t ht).trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · exact fun t ht => mem_ball.2 <|
        by linarith only [close t ht, gap hH (-4*H) (-H) (by linarith), Real.exp_pos (-4*H)]
  · exact ((hc _ (mem_image_of_mem _ ht)).near hJ ((d t).trans_le hd.2.le)).mono hK
  · linarith only [v.away t ht, gap hH (-6*H) (-5*H) (by linarith), Real.exp_pos (-6*H), hd.1, d t,
      hp.near', dist_triangle (u t) (u' t) P, dist_comm (u' t) (u t), dist_triangle (u' t) p'.z P]
  · linarith only [close t ht, gap hH (-6*H) (-3*H) (by linarith),
      gap hH (-4*H) (-3*H) (by linarith), Real.exp_pos (-3*H),
      dist_triangle_right (u' t) p'.z P, hp.near']

def ready (i : ι) (H K : ℝ) (p r : Point A (V i)) (b : ℝ) (menu : Finset (Mask V)) : Prop :=
  RadiusOK H b ∧ ∀ z : ℂ, dist z r.z = b → ∃ m ∈ menu, ∃ u l, Leg i H K p r z m u l

lemma side (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {test : Mask V → Prop} {p r : EndpointFamily A V}
    (go : ∀ z : ℂ, dist z R ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
      ∃ m u, test m ∧ MarkedDisk H P p r z m u) :
    ∃ menu : Finset (Mask V), (∀ m ∈ menu, test m) ∧
      ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' (K : ℝ),
        NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' → J ≤ K →
        ∃ b, ready i H K p' r' b menu := by
  classical
  choose m u v using fun z : queried H P R => go z z.property.1 z.property.2
  choose δ hd J hj using fun z => robust hH core coreR z.property (v z).2
  obtain ⟨t, ht⟩ := (compact_queried H P R).elim_finite_subcover
    (fun z : queried H P R => ball (z:ℂ) (δ z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, mem_ball_self (hd ⟨z,hz⟩)⟩)
  obtain ⟨M, hM⟩ := (t.image J).exists_le
  refine ⟨t.image m, ?_, M, ?_⟩
  · intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    exact (v z).1
  · filter_upwards [t.eventually_all.mpr (fun z _ => hj z)] with i hi
    intro p' r' K hp hr hk
    obtain ⟨b, hb, hq⟩ := circle hH P hr.near'
    refine ⟨b, hb, fun z' hz' => ?_⟩
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (ht (hq z' hz'))
    exact ⟨m z, Finset.mem_image_of_mem _ hz,
      hi z hz p' r' z' K hp hr (hq _ hz') h ((hM _ (Finset.mem_image_of_mem _ hz)).trans hk)⟩

section
variable {Z : Type} {p p' r r' : Point A Z}

lemma range_move (p : Point A Z) (x : ℂ) : range (p.move x).mark = range p.mark :=
  (A.monodromy (direct p.base (toU _ x))).symm.surjective.range_comp p.mark

lemma NearbyMarkings.range_eq (h : NearbyMarkings H P p p') : range p'.mark = range p.mark := by
  rw [← h.move, range_move]

lemma band_le [DecidableEq Z]
    (hp : range p'.mark = range p.mark) (hr : range r'.mark = range r.mark) :
    Meromorphic.Band p' r' ≤ Meromorphic.Band p r := by
  apply Submodule.span_mono
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨x', hx⟩ := hp.subset (mem_range_self x)
  obtain ⟨y', hy⟩ := hr.subset (mem_range_self y)
  exact ⟨x', y', by rw [hx, hy]⟩

lemma range_following {u : ℂ → ℂ} {l : ℂ → Point A Z}
    {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    (h : Following p r u good perm l)
    {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) : range (l t).mark = range r.mark := by
  trans range (l 0).mark
  · refine (convex_closedBall ..).isPreconnected.induction₂
      (fun x y => range (l x).mark = range (l y).mark)
      ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht (by simp)
    intro x hx
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [h.flat x hx] with y hy
    rw [hy, range_move]
  · rw [h.start, range_move]
end

/-- Fixed-index geometric data, minus the return disks. -/
structure Setup {Z : Type} [DecidableEq Z] (H K : ℝ)
    (p q : Point A Z) (band : Band Z) (a b : ℝ) : Prop where
  height : 4 ≤ H
  xCore : Core L (H+1) p.z
  yCore : Core L (H+1) q.z
  one : 1 ∈ band
  xBand : Meromorphic.Band p p ≤ band
  yBand : Meromorphic.Band p q ≤ band
  aOK : RadiusOK H a
  bOK : RadiusOK H b

/-- Compactness and robustness give a robust finite menu,
and hence a *fixed* depth bound `K` for Cauchy arguments. -/
lemma geometry {Q : ℂ} {p q : EndpointFamily A V} {test : Bool → Mask V → Prop}
    (ports : Ports H P Q p q test) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      ∃ K : ℝ, ∀ (p' q' : EndpointFamily A V) (band : ∀ i, Band (V i)),
        Drift H P p p' → Drift H Q q q' → BandOK p q band →
        ∀ᶠ i in w.U, ∃ a b, Setup H K (p' i) (q' i) (band i) a b ∧
          ready i H K (p' i) (p' i) a (menu false) ∧
          ready i H K (p' i) (q' i) b (menu true) := by
  obtain ⟨mx, okx, Jx, ex⟩ := side ports.height ports.coreX ports.coreX ports.fromX
  obtain ⟨my, oky, Jy, ey⟩ := side ports.height ports.coreX ports.coreY ports.fromY
  let K := max (H+2) (max Jx Jy)
  refine ⟨fun b => if b then my else mx, ?_, K, ?_⟩
  · rintro (_|_)
    · exact okx
    · exact oky
  intro p' q' band dp dq hb
  filter_upwards [ports.nearX, ports.nearY, dp.1, dq.1, dp.2, dq.2, hb, ex, ey] with
    i nx ny nx' ny' sx sy hb ex ey
  have hp : NearbyMarkings H P (p i) (p' i) := ⟨nx,nx',sx⟩
  have hq : NearbyMarkings H Q (q i) (q' i) := ⟨ny,ny',sy⟩
  obtain ⟨a, ha⟩ := ex _ _ K hp hp (le_max_of_le_right (le_max_left ..))
  obtain ⟨b, h⟩ := ey _ _ K hp hq (le_max_of_le_right (le_max_right ..))
  refine ⟨a, b, ?_, ha, h⟩
  exact ⟨ports.height,
    near_core ports.height ports.coreX nx', near_core ports.height ports.coreY ny',
    hb.1, (band_le hp.range_eq hp.range_eq).trans hb.2.1,
    (band_le hp.range_eq hq.range_eq).trans hb.2.2, ha.1, h.1⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts
end
end

end

section

/-!
# Meromorphic estimates for disk calibration

Build a damped meromorphic section and the two chart functions
(`Chart.psi`, `Chart.g`, `Chart.F`); analytic and size estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

variable {Z : Type} [Fintype Z] [DecidableEq Z]

structure Chart (H K : ℝ) (p q : Point A Z) (band : Band Z)
    (a b B : ℝ) (D : ℕ) : Prop extends Setup H K p q band a b where
  laws : Meromorphic.TransportLaws A Z
  hB : 0 ≤ B
  bounds : Meromorphic.TransportBounds A (H+1) K B Z

namespace Chart

variable {K : ℝ} {p q : Point A Z} {band : Band Z} {a b B : ℝ} {D : ℕ}
    (c : Chart H K p q band a b B D)

-- Explicit dummy chart argument on basic definitions for shorter syntax.
def damp (_c : Chart H K p q band a b B D) : ℂ := (exp (-(B + 1300*H*D + 1)) : ℝ)

def reduce (_c : Chart H K p q band a b B D) : ℂ := (exp (-10*H*D) : ℝ)
def weight (t : ℂ) := c.damp * ((t - p.z)^(2*D))⁻¹

/-- Damped meromorphic section. Use when `w.z = t` away from the pole. -/
def psi (t : ℂ) (w : Point A Z) : ModeRow Z D :=
  c.weight t • Meromorphic.sheetTransport p q.z D w

def corr (t : ℂ) (j : Fin D) : ℂ := c.weight t * (t - q.z)^j.val

/-- Source: subtract model at p before dividing by the pole power. -/
def g (z : ℂ) : ModeRow Z D :=
  c.damp • strip (2*D)
    (fun t => Meromorphic.sheetTransport p q.z D (p.move (p.z + t)) -
      ribbon Z (fun j => (p.z + t - q.z)^j.val)) (z * a)

/-- Target: keep the undivided sheet transport for a clean jet. -/
def F (z : ℂ) : ModeRow Z D :=
  (c.damp * c.reduce) • Meromorphic.sheetTransport p q.z D (q.move (q.z + z*b))

/-- Row scaling recovering the target jet. -/
def diag (j : Fin D) : ℂ := (c.damp * c.reduce * (b:ℂ)^j.val)⁻¹

def cut (t : ℂ) := c.reduce * (t - p.z)^(2*D)

lemma norm_damp : ‖c.damp‖ = exp (-(B + 1300*H*D + 1)) := by
  rw [damp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_reduce : ‖c.reduce‖ = exp (-10*H*D) := by
  rw [reduce, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma half_bound {s : ℝ} (h : s ≤ -1) : exp s ≤ 1 / 2 := by
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) MumfordTate.L.Paid.two_le_exp

lemma pow_bound {t r : ℝ} (ht : 0 ≤ t) (h : t ≤ exp r) (n : ℕ) :
    t^n ≤ exp (n*r) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ ht h n

lemma inv_pow_bound {t r : ℝ} (h : exp r ≤ t) (n : ℕ) :
    (t^n)⁻¹ ≤ exp (-(n*r)) := by
  rw [Real.exp_neg, Real.exp_natCast_mul]
  exact inv_anti₀ (pow_pos (Real.exp_pos _) _) (pow_le_pow_left₀ (Real.exp_pos _).le h n)

variable {t : ℂ}
lemma dist_bound (hH : 4 ≤ H) {x y : ℂ} (hx : Core L (H+1) x) (hy : Core L (H+1) y)
    (ht : dist t x ≤ 1) : dist t y ≤ exp (3 * H) := by
  have h1 := gap hH (H+1) (3*H) (by linarith)
  have h2 : 1 ≤ exp (H+1) := Real.one_le_exp (by linarith)
  linarith only [dist_triangle t x y, dist_le_norm_add_norm x y, ht, hx.1, hy.1, h1, h2]

lemma norm_weight (away : exp (-6*H) ≤ dist t p.z) :
    ‖c.weight t‖ * max 1 (dist t p.z ^ (2*D)) ≤ exp (-(B + 1288*H*D + 1)) := by
  rw [weight, norm_mul, c.norm_damp, norm_inv, norm_pow, ← dist_eq_norm, mul_assoc]
  have h : (dist t p.z ^ (2*D))⁻¹ * max 1 (dist t p.z ^ (2*D)) ≤
      exp (-(((2*D : ℕ) : ℝ) * (-6*H))) := by
    rcases max_choice 1 (dist t p.z ^ (2*D)) with e|e
    · rw [e, mul_one]
      exact inv_pow_bound away _
    · rw [e, inv_mul_cancel₀ (pow_ne_zero _ ((Real.exp_pos _).trans_le away).ne')]
      exact Real.one_le_exp (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [c.height])))
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_of_eq
  push_cast
  congr 1
  ring

lemma norm_psi (away : exp (-6*H) ≤ dist t p.z)
    (w : Point A Z) (hw : w.z = t) (core : Core L K t) :
    ‖c.psi t w‖ ≤ 1 / 2 := by
  subst t
  rw [psi, norm_smul]
  have h := c.bounds.norm_sheetTransport p q.z D w c.xCore c.yCore.1 core
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (c.norm_weight away) (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply half_bound
  have hH : 1000*(H+1) ≤ 1288*H := by linarith [c.height]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D)]

lemma corr_small (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ exp (-D - 1 : ℝ) := by
  rw [corr, norm_mul, norm_pow, ← dist_eq_norm]
  have hw := (le_mul_of_one_le_right (norm_nonneg _) (le_max_left ..)).trans (c.norm_weight away)
  apply (mul_le_mul hw
    (pow_bound dist_nonneg (dist_bound c.height c.xCore c.yCore near) j.val)
    (pow_nonneg dist_nonneg _) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  have h1 := mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])
  have h2 := mul_le_mul_of_nonneg_right c.height (Nat.cast_nonneg (α := ℝ) D)
  linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) D, c.hB]

lemma corr_one (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) (j : Fin D) :
    ‖c.corr t j‖ ≤ 1 :=
  (c.corr_small away near j).trans (Real.exp_le_one_iff.mpr (by linarith))

lemma ribbon_half (away : exp (-6*H) ≤ dist t p.z) (near : dist t p.z ≤ 1) :
    ‖ribbon Z (c.corr t)‖ ≤ 1 / 2 := by
  apply (norm_ribbon (Real.exp_pos _).le (c.corr_small away near)).trans
  rw [Fintype.card_fin]
  have hD : Real.sqrt D ≤ exp D := by
    apply le_trans _ (Real.add_one_le_exp D)
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  apply (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact half_bound (by linarith)

lemma cut_one (near : dist t q.z ≤ 1) : ‖c.cut t‖ ≤ 1 := by
  rw [cut, norm_mul, norm_pow, ← dist_eq_norm, c.norm_reduce]
  apply (mul_le_mul_of_nonneg_left
    (pow_bound dist_nonneg (dist_bound c.height c.yCore c.xCore near) (2*D))
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  have hH : 0 ≤ H := by linarith [c.height]
  linarith only [mul_nonneg hH (Nat.cast_nonneg (α := ℝ) D)]

lemma norm_diag (j : Fin D) : ‖c.diag j‖ ≤ exp (B + 1313*H*D + 1) := by
  rw [diag, norm_inv, norm_mul, norm_mul, c.norm_reduce, c.norm_damp, norm_pow,
    Complex.norm_of_nonneg c.bOK.pos.le, ← Real.exp_add, mul_inv, ← Real.exp_neg]
  apply (mul_le_mul_of_nonneg_left (inv_pow_bound (c.bOK.lower c.height) j.val)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  have hj : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ H by linarith [c.height])]

variable {z : ℂ}

omit [Fintype Z] [DecidableEq Z] in
lemma nz (away : exp (-6*H) ≤ dist t p.z) : t - p.z ≠ 0 :=
  sub_ne_zero.mpr (dist_pos.mp ((Real.exp_pos _).trans_le away))

lemma psi_source (away : exp (-6*H) ≤ dist t p.z) (ht : t = p.z + z*a) :
    c.psi t (p.move t) = c.g z + ribbon Z (c.corr t) := by
  have h : z * (a:ℂ) = t - p.z := by rw [ht]; abel
  have hr : ribbon Z (c.corr t) =
      c.weight t • ribbon Z (fun j : Fin D => (t - q.z)^j.val) :=
    (smul_ribbon _ _).symm
  rw [hr, g, h, strip_ne (nz away), add_sub_cancel .., smul_smul, ← weight,
    smul_sub, sub_add_cancel, psi]

lemma cut_psi (away : exp (-6*H) ≤ dist t p.z) (ht : t = q.z + z*b) :
    c.F z = c.cut t • c.psi t (q.move t) := by
  have eq : c.cut t * c.weight t = c.damp * c.reduce := by
    rw [cut, weight, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ (nz away)),
      mul_one, mul_comm]
  rw [F, ← ht, psi, smul_smul, eq]

lemma psi_shift (w : Point A Z) (e : Equiv.Perm Z) :
    c.psi t (w.shift e) = e.pmat ℂ * c.psi t w := by
  rw [psi, c.laws.sheetTransport_shift, psi, Matrix.mul_smul]

lemma psi_band {w : Point A Z} (hw : Meromorphic.Band p w ≤ band) : InRow band (c.psi t w) :=
  InRow.smul (fun j => hw (c.laws.sheetTransport_band p q.z D w j)) _

include c in
lemma sheetTransport_chart (r : Point A Z) {s : ℝ} (hs : RadiusOK H s)
    (hr : Core L (H+1) r.z) :
    AnalyticOnNhd ℂ (fun t => Meromorphic.sheetTransport p q.z D (r.move (r.z+t))) (closedBall 0 s) := by
  intro t ht
  have ht' : r.z + t ∈ ball r.z (exp (-(H+1))) := by
    rw [mem_ball, add_comm r.z, dist_add_self_left]
    exact ((mem_closedBall_zero_iff.mp ht).trans hs.upper).trans_lt
      (Real.exp_lt_exp.mpr (by linarith [c.height]))
  have seg := ((convex_ball ..).segment_subset (mem_ball_self (Real.exp_pos _)) ht').trans hr.ball
  exact (c.laws.analytic_sheetTransport p q.z D r seg).comp (f := fun t => r.z + t)
    (analyticAt_const.add analyticAt_id)

lemma maps_scale {s : ℝ} (hs : 0 < s) :
    MapsTo (fun z : ℂ => z * s) (closedBall 0 1) (closedBall 0 s) :=
  fun _ hz => mem_closedBall_zero_iff.mpr
    (norm_rad (Complex.norm_of_nonneg hs.le).le (mem_closedBall_zero_iff.mp hz))

lemma analytic_F : AnalyticOnNhd ℂ c.F (closedBall 0 1) :=
  analyticOnNhd_const.smul ((c.sheetTransport_chart q c.bOK c.yCore).comp
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.bOK.pos))

lemma analytic_g : AnalyticOnNhd ℂ c.g (closedBall 0 1) := by
  unfold g
  refine analyticOnNhd_const.smul (AnalyticOnNhd.comp (g := strip _ _) ?_
    (analyticOnNhd_id.mul analyticOnNhd_const) (maps_scale c.aOK.pos))
  apply analytic_strip
  · refine (c.sheetTransport_chart p c.aOK c.xCore).sub (analyticOnNhd_l2.mpr ?_)
    intro i j t _
    exact ((((analyticAt_const.add analyticAt_id).sub analyticAt_const).pow j.1.val).mul
      analyticAt_const)
  · intro i j k hk
    simp only [Matrix.sub_apply, ribbon, of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    exact c.laws.principal p q.z D i j k hk

omit [DecidableEq Z] in
lemma isClosed_row (band : Band Z) (D : ℕ) :
    IsClosed {M : ModeRow Z D | InRow band M} := by
  let S : Submodule ℂ (ModeRow Z D) :=
    { carrier := {M | InRow band M}
      zero_mem' := fun _ => band.zero_mem
      add_mem' := fun h k j => band.add_mem (h j) (k j)
      smul_mem' := fun r _ h => InRow.smul h r }
  exact S.closed_of_finiteDimensional

lemma g_band (z : ℂ) : InRow band (c.g z) := by
  have aux (z : ℂ) (hz : z ≠ 0) : InRow band (c.g z) := by
    rw [g, strip_ne (mul_ne_zero hz (Complex.ofReal_ne_zero.mpr c.aOK.pos.ne'))]
    refine ((InRow.sub (fun j => ?_) (inRow_ribbon c.one _)).smul _).smul _
    exact c.xBand (band_le rfl (range_move p _) (c.laws.sheetTransport_band p q.z D _ j))
  rcases ne_or_eq z 0 with hz|rfl
  · exact aux z hz
  · have cont := (c.analytic_g 0 (by simp)).continuousAt
    exact (isClosed_row band D).mem_of_tendsto
      (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (eventually_mem_nhdsWithin.mono (fun z hz => aux z hz))

lemma diag_jet :
    Meromorphic.exactTransport p q D = (diagonal c.diag ⊗ₖ 1) * jet D c.F := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext i j
  have ha := analyticAt_l2.mp
    (c.sheetTransport_chart q c.bOK c.yCore 0 (mem_closedBall_self c.bOK.pos.le)) i.2 j
  rw [diagonal_mul, mul_one, jet_apply]
  simp only [F, Matrix.smul_apply, smul_eq_mul]
  rw [taylorSeries_const_mul, PowerSeries.coeff_C_mul,
    coeff_taylor_scale ha, c.laws.jet p q D i j, ← mul_assoc (c.damp * _), diag,
    inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero
    (norm_pos_iff.mp (c.norm_damp.symm ▸ Real.exp_pos _))
    (norm_pos_iff.mp (c.norm_reduce.symm ▸ Real.exp_pos _)))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr c.bOK.pos.ne'))

lemma analytic_psi {u : ℂ → ℂ} {l : ℂ → Point A Z}
    (hu : AnalyticAt ℂ u t) (hc : (l t).z = u t)
    (hl : ∀ᶠ s in 𝓝 t, l s = (l t).move (u s))
    (away : exp (-6*H) ≤ dist (u t) p.z) :
    AnalyticAt ℂ (fun s => c.psi (u s) (l s)) t := by
  have seg : segment ℝ (l t).z (u t) ⊆ Meromorphic.Base L := by
    rw [← hc, segment_same, singleton_subset_iff]
    exact (l t).base.property
  have sheetTransport := (c.laws.analytic_sheetTransport p q.z D (l t) seg).comp hu
  unfold psi weight
  refine AnalyticAt.smul (analyticAt_const.mul (((hu.sub analyticAt_const).pow (2*D)).inv
    (pow_ne_zero _ (nz away)))) (sheetTransport.congr ?_)
  filter_upwards [hl] with s hs
  rw [Function.comp_apply, hs]

end Chart

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts
end
end

end

/-!
# Meromorphic calibration: landing the return disks

Assembly of the analytic input to Leakage (`AnalyticData`) from
the geometric input (`Ports`). See `DiskCalibration`.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

lemma RadiusOK.le_one {a : ℝ} (h : RadiusOK H a) (hH : 4 ≤ H) : a ≤ 1 :=
  h.upper.trans (Real.exp_le_one_iff.mpr (by linarith))

lemma RadiusOK.dist {a : ℝ} (h : RadiusOK H a) (x : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    dist (x + z * a) x = a := by
  rw [add_comm x, dist_add_self_left, norm_mul, hz, Complex.norm_of_nonneg h.pos.le, one_mul]

lemma landing {a : ℝ} (h : RadiusOK H a) {t x : ℂ} (ht : dist t x ≤ exp (-3 * H) / 4) :
    ∃ z : ℂ, ‖z‖ ≤ exp (-H) ∧ t = x + z * a := by
  refine ⟨(t - x) / a, ?_, ?_⟩
  · rw [norm_div, ← dist_eq_norm, Complex.norm_of_nonneg h.pos.le, div_le_iff₀ h.pos]
    calc
      _ ≤ exp (-H) * (radius H / 2) := by
        rw [show -3 * H = -H + -2*H by ring, Real.exp_add] at ht
        unfold radius
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos _).le
  · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne')]
    abel

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

namespace Chart

variable {i : ι} {K : ℝ} {p q r : Point A (V i)} {band : Band (V i)}
    {a b B : ℝ} {D : ℕ} (c : Chart H K p q band a b B D)

section

variable {m : Mask V} {u : ℂ → ℂ} {l : ℂ → Point A (V i)} {s : ℂ}
    (leg : Leg i H K p r s m u l)
include leg

lemma disk_norm {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) :
    ‖c.psi (u t) (l t)‖ ≤ 1 / 2 :=
  c.norm_psi (leg.away t ht) _ (leg.coord t ht) (leg.core t ht)

lemma disk_calm : Calm (fun t => c.psi (u t) (l t)) where
  analytic t ht := c.analytic_psi (leg.analytic t ht) (leg.coord t ht) (leg.flat t ht)
    (leg.away t ht)
  norm_le _ ht := (c.disk_norm leg (mem_closedBall_zero_iff.mpr ht)).trans (by norm_num)

lemma disk_band (hr : Meromorphic.Band p r ≤ band) (t : Circle) :
    InRow band (c.psi (u t) (l t)) := by
  have ht : (t : ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  exact c.psi_band ((band_le rfl (range_following leg.toFollowing ht)).trans hr)

lemma disk_good (t : Circle) (ht : t ∈ m.good) :
    ∃ (z : ℂ) (d : Fin D → ℂ), ‖z‖ ≤ exp (-H) ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      c.psi (u t) (l t) = (m.perm t i).pmat ℂ * (c.g z + ribbon (V i) d) := by
  have away := leg.away t (by simp)
  have close := leg.close t ht
  have near : dist (u t) p.z ≤ 1 := by
    have : exp (-3 * H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [c.height])
    linarith only [close, this]
  obtain ⟨z, hz, eq⟩ := landing c.aOK close
  refine ⟨z, c.corr (u t), hz, c.corr_one away near, ?_⟩
  rw [leg.exit t ht, c.psi_shift, c.psi_source away eq]

end

lemma source {menu : Finset (Mask V)} (h : ready i H K p p a menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.g z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F false z m f := by
  have dist_eq := c.aOK.dist p.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have h0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := by simp
  have away := leg.away _ h0
  have near : dist (u 0) p.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.aOK.le_one c.height
  have eq : c.psi (u 0) (l 0) = c.g z + ribbon (V i) (c.corr (u 0)) := by
    rw [leg.start, c.psi_source away leg.center]
  constructor
  · rw [eq_sub_iff_add_eq.mpr eq.symm]
    exact (norm_sub_le ..).trans ((add_le_add
      (c.disk_norm leg h0) (c.ribbon_half away near)).trans (by norm_num))
  · exact ⟨m, hm, _, c.disk_calm leg,
      fun _ => ⟨_, c.corr_one away near, eq⟩, by simp, c.disk_band leg c.xBand, c.disk_good leg⟩

lemma target {menu : Finset (Mask V)} (h : ready i H K p q b menu) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.F z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ f, Return i band H c.g c.F true z m f := by
  have dist_eq := c.bOK.dist q.z hz
  obtain ⟨m, hm, u, l, leg⟩ := h.2 _ dist_eq
  have away := leg.away 0 (by simp)
  have near : dist (u 0) q.z ≤ 1 := by
    rw [leg.center, dist_eq]
    exact c.bOK.le_one c.height
  have eq : c.F z = c.cut (u 0) • c.psi (u 0) (l 0) := by
    rw [leg.start, c.cut_psi away leg.center]
  constructor
  · rw [eq, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c.cut_one near)).trans
      ((c.disk_calm leg).norm_le 0 (by simp))
  · exact ⟨m, hm, _, c.disk_calm leg, by simp, fun _ => ⟨_, c.cut_one near, eq⟩,
      c.disk_band leg c.yBand, c.disk_good leg⟩

lemma sheet {menu : Bool → Finset (Mask V)}
    (x : ready i H K p p a (menu false)) (y : ready i H K p q b (menu true))
    {η : ℝ} (cost : B + 1313*H*D + 1 ≤ 10000 * η / w.temp i) :
    Sheet V i D band η H menu (Meromorphic.exactTransport p q D) c.g c.F where
  source_calm := ⟨c.analytic_g, analytic_disk_bound c.analytic_g fun z h => (c.source x z h).1⟩
  target_calm := ⟨c.analytic_F, analytic_disk_bound c.analytic_F fun z h => (c.target y z h).1⟩
  band z _ := c.g_band z
  returns := by
    rintro (_|_) z hz
    · exact (c.source x z hz).2
    · exact (c.target y z hz).2
  target_jet := ⟨_, fun j => (c.norm_diag j).trans (Real.exp_le_exp.mpr cost), c.diag_jet⟩

end Chart

lemma cost (B : ℝ) {η : ℝ} {D : ι → ℕ}
    (hη : 0 < η) (hD : ∀ᶠ i in w.U, w.temp i * D i * H ≤ 4 * η) :
    ∀ᶠ i in w.U, B + 1313*H*D i + 1 ≤ 10000 * η / w.temp i := by
  have temp : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  have h := temp.const_mul (B+1)
  rw [mul_zero] at h
  filter_upwards [hD, h.eventually (ge_mem_nhds hη)] with i hi hi'
  rw [le_div_iff₀ (w.temp_pos i)]
  change (B+1) * w.temp i ≤ η at hi'
  linarith

lemma analyticData_of_eventually {η : ℝ} {D : ι → ℕ} {band : ∀ i, Band (V i)}
    {menu : Bool → Finset (Mask V)} {target : ∀ i, ModeMat (V i) (D i)}
    (h : ∀ᶠ i in w.U, ∃ g F, Sheet V i (D i) (band i) η H menu (target i) g F) :
    Nonempty (AnalyticData V D band η H menu target) := by
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp h
  choose! g F spec using h
  exact ⟨g, F, eventually_of_mem hs spec⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open DiskCharts

theorem DiskCalibration.of_estimates (sheetTransport : Meromorphic.TransportEstimates.{0}) : DiskCalibration where
  deck hA H _ _ _ _ _ ports := by
    obtain ⟨menu, ok, K, geom⟩ := geometry ports
    refine ⟨menu, ok, ?_⟩
    intro D band η p q hb hη hD dp dq
    have h := ports.height
    obtain ⟨B, hB, bounds⟩ := sheetTransport.bounds hA (H+1) K (by linarith)
    apply analyticData_of_eventually
    filter_upwards [geom p q band dp dq hb, cost B hη hD] with i hi limit
    obtain ⟨a, b, setup, x, y⟩ := hi
    have c : Chart _ K (p i) (q i) (band i) a b B (D i) :=
      ⟨setup, sheetTransport.laws hA, hB, bounds _⟩
    exact ⟨_, _, c.sheet x y limit⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
