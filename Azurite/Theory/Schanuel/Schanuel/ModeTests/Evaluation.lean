/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ModeTests/Evaluation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ModeTests.HeightBounds
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Cost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Lattice
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.RowAgreement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Fiber
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Term
public import Azurite.Theory.Schanuel.Schanuel.Winding.Basic
import Azurite.Theory.Schanuel.Schanuel.MatrixHeight.Coefficients
public import Azurite.Theory.Schanuel.Schanuel.Window.Tail
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.Expressions
import Azurite.Theory.Schanuel.Schanuel.Presentation.CellProduct
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.Traces

set_option linter.all false -- as in the upstream build

section

/-! # Arithmetic operations on traces (§K5)

This file enforces bounds on prescribed traces (`Funded`) and separately
tracks their semantics in a single cloud (`Decode`). The two predicates
will be coupled after packet selection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter

variable {X Y : ℕ → Frame ℕ}

abbrev Dim := ℕ → ℕ → ℝ

/-- A program varying with macro and cloud parameters only,
**not** the packet (or the chosen embeddings or archimedean prices). -/
abbrev Program (X : ℕ → Frame ℕ) := ∀ n b, Trace (X n b)

/-- Funded program with nominal dimension D. Its actual validity
dimension is a constant multiple of nominal. -/
def Funded (p : Plan) (D : Dim) {X : ℕ → Frame ℕ} (r : Program X) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (e c : Dim), 1 ≤ C ∧ p.Budget e ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (r n b).OK (p.μ n) N (C * D n b) (e n b) (c n b)

namespace Funded

variable {p : Plan} {D : Dim} {r : Program X} {s : Program Y}

lemma leaf (X : ℕ → Frame ℕ) (t : ∀ n b, RowTest (X n b))
    (hr : p.Budget (fun n b => (t n b).g.portLayout.rad))
    (hn : p.Bounded (fun n b => (t n b).g.portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (hs : ∀ n b, (t n b).g.portLayout.net.At 0 (t n b).score)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, HeightBound (p.μ n) (c n b) (t n b).g.mat)
    (hd : ∀ n b, ↑(Fintype.card (t n b).g.portLayout.port) ≤ D n b) :
    Funded p D (X := X) (fun n b => .leaf (t n b)) := by
  obtain ⟨M,hM⟩ := hn
  obtain ⟨N,hN⟩ := exists_nat_ge M
  refine ⟨1,N,_,_,le_rfl,hr,hc,?_⟩
  filter_upwards [h,hM] with n hn hM
  filter_upwards [hn,hM] with b hb hm
  rw [one_mul]
  exact Trace.ok_leaf
    (((t n b).valid_port (hs n b) hb).mono (hd ..) le_rfl le_rfl)
    (Nat.cast_le.mp (hm.trans hN))

lemma fiber {r : Program (fun n => (X n).sum (Y n))} (hr : Funded p D r) :
    Funded p D (X := Y) (fun n b => (r n b).fiber) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,hc,h.mono fun _ hn => hn.mono fun _ hb => hb.fiber⟩

lemma push (hr : Funded p D r) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Funded p D (X := Y) (fun n b => (r n b).push _ (hm n b)) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,(Plan.Cheap.const (1+3)).add hc,
    h.mono fun n hn => hn.mono fun b hb =>
      hb.push (hm n b) (hf n b).fixed ((hf n b).cash _)⟩

lemma sum (hr : Funded p D r) (hs : Funded p D s) :
    Funded p D (X := fun n => (X n).sum (Y n)) (fun n b => (r n b).sum (s n b)) := by
  obtain ⟨A,N,e,c,hA,he,hc,hr⟩ := hr
  obtain ⟨B,M,f,v,hB,hf,hv,hs⟩ := hs
  refine ⟨RowTest.overhead (max N M) * max A B,2*max N M,_,_,
    one_le_mul_of_one_le_of_one_le (one_le_two.trans (RowTest.overhead_two _))
      (le_max_of_le_left hA),
    (he.add hf).const_mul (by norm_num : (0:ℝ) ≤ 5),
    (Plan.Cheap.const 1).add ((hc.add hv).add (hc.add hv)),?_⟩
  filter_upwards [hr,hs] with n hr hs
  filter_upwards [hr,hs] with b hr hs

  have hD : 0 ≤ D n b := nonneg_of_mul_nonneg_right
    (zero_le_one.trans hr.valid.one) (zero_lt_one.trans_le hA)
  rw [mul_assoc]
  exact Trace.OK.sum
    (hr.mono (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_left ..) hD)
      (le_add_of_nonneg_right hs.valid.e0) (le_add_of_nonneg_right hs.valid.c0))
    (hs.mono (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hD)
      (le_add_of_nonneg_left hr.valid.e0) (le_add_of_nonneg_left hr.valid.c0))

end Funded

section Semantics

variable {W : Env ℕ} {d e : Bulk ℕ} {X Y : Frame ℕ}

def Decode (σ : ℕ → Places.Arch) (r : ∀ b, Trace (X b)) (x : Lat W d X) : Prop :=
  ∃ p : Rep W d X, p.lat = x ∧ ∀ b, p.pp b = (r b).eval (σ b)

namespace Decode

variable [Sound] {σ : ℕ → Places.Arch} {r : ∀ b, Trace (X b)} {s : ∀ b, Trace (Y b)}
  {x : Lat W d X} {y : Lat W d Y}

lemma vol (h : Decode σ r x) :
    ShiftedLattice.vol x = OAI.Analysis.trim W.U (fun b => ((r b).eval (σ b)).total (W.bell b) / d b) := by
  obtain ⟨p,rfl,hp⟩ := h
  simp only [Rep.vol_lat, Rep.vol, hp]

lemma rescale (h : Decode σ r x) (hf : W.Fits d e) :
    Decode σ r (x.rescale hf) := by
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨p.rescale hf, p.rescale_lat _, hp⟩

lemma push (h : Decode σ r x) (M : Mats Y X) (hm : ∀ b, Surj (M b))
    (hf : ∀ b, CanPush (M b)) :
    Decode σ (fun b => (r b).push _ (hm b)) (x.push Y M hm) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.push Y M hm, p.push_lat .., fun b => ?_⟩
  rw [Rep.push_pp, hp, Trace.eval_push _ _ (hf b).fixed]

lemma sum (h : Decode σ r x) (k : Decode σ s y) :
    Decode σ (fun b => (r b).sum (s b)) (x.sum y) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := k
  refine ⟨p.sum q, p.sum_lat _, fun b => ?_⟩
  rw [Rep.sum_pp, hp,hq, Trace.eval_sum]

end Decode

end Semantics

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

section

/-! # Readable waves and volume agreement (§K5)

Each cloud environment (for each packet and selected macro index)
gives its own Lat. Readability of a family of points means having a
single program which, across these different interpretation spaces,
describes the points. The decoded volumes must agree between packets
up to o(1), by row matching: a volume is a *difference* of row-test
measurements.

We distinguish nominal dimension D (the unit of validity budget)
and bulk dimension d (in Lat; the unit at which we compare volumes).
For this comparison, a pruning factor D/d up to 2 h³ is fine.

-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter

variable {p : Plan}

/-- Points in different clouds, with bulk and output register
at prescribed coordinates. -/
abbrev Wave (f : SelectedScales p) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ) :=
  ∀ i s, Lat (f.env i s) (d (f.n i)) (X (f.n i))

def Reads (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ)
    (x : Wave f d X) : Prop :=
  ∃ r : Program X, Funded p D r ∧
    ∀ᶠ i in f.V, ∀ s, Decode (f.σ i s) (r (f.n i)) (x i s)

structure Signal (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) : Prop where
  matched : Matched f
  fits : p.Fits D
  ratio : ∀ᶠ n in p.U, ∀ᶠ b in cloud, D n b ≤ 2 * p.h n ^ 3 * d n b

variable {f : SelectedScales p} {D : Dim} {d d' : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

private lemma row (hf : Signal f D d)
    (A : ℕ → ℕ → Type) [∀ n b, Fintype (A n b)]
    (R : ∀ n b, RowTest (A n b))
    {C : ℝ} (hC : 1 ≤ C) {e c : Dim} (he : p.Budget e) (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (R n b).Valid (p.μ n) (C * D n b) (e n b) (c n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((R (f.n i) b).eval (f.σ i s b)).total ((f.env i s).bell b) -
        ((R (f.n i) b).eval (f.σ i s' b)).total ((f.env i s').bell b)|
        ≤ ε * d (f.n i) b := by
  filter_upwards [
    hf.matched A R _ _ _ ((Plan.Fits.const C).mul hf.fits) he hc h,
    f.eventually hf.ratio, f.h_grows.eventually (eventually_ge_atTop (2*C/ε))]
    with i g r large s s'
  filter_upwards [g s s',r] with b gg rr
  refine gg.trans ((div_le_iff₀ (pow_pos (p.h_pos _) _)).mpr ?_)
  apply (mul_le_mul_of_nonneg_left rr (zero_le_one.trans hC)).trans
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp large)
    (mul_nonneg (pow_pos (p.h_pos (f.n i)) 3).le ((d (f.n i)).pos b).le)
  linarith only [l]

namespace Reads

variable {x x' : Wave f d X} {y : Wave f d Y}

lemma congr (hx : Reads f D d X x) (h : ∀ᶠ i in f.V, ∀ s, x i s = x' i s) :
    Reads f D d X x' := by
  obtain ⟨r,hr,m⟩ := hx
  refine ⟨r,hr,?_⟩
  filter_upwards [m,h] with i k eq s
  rw [←eq s]
  exact k s

variable [Sound]

lemma vol (hx : Reads f D d X x) (hf : Signal f D d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s',
      |(ShiftedLattice.vol (x i s) : RealGerm cloud) - ShiftedLattice.vol (x i s')| ≤ algebraMap ℝ _ ε := by
  obtain ⟨r,⟨_,_,_,_,hC,he,hc,h⟩,k⟩ := hx
  have a := row hf _ (fun n b => (r n b).rows) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.valid) (half_pos hε)
  have c := row hf _ (fun n b => (r n b).cond) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.cond) (half_pos hε)
  filter_upwards [k,a,c] with i m ai ci s s'
  rw [(m s).vol,(m s').vol, ←trim_sub, ←trim_abs, ←trim_const]
  refine trim_mono ?_
  filter_upwards [ai s s', ci s s'] with b pa pc
  rw [←sub_div, abs_div, abs_of_pos ((d _).pos _), div_le_iff₀ ((d _).pos _)]

  have hh {x y z w d : ℝ} (u : |x-z| ≤ ε/2*d) (v : |y-w| ≤ ε/2*d) :
      |(x-y)-(z-w)| ≤ ε*d := by
    rw [show (x-y)-(z-w) = (x-z)-(y-w) by ring]
    exact (abs_sub _ _).trans ((add_le_add u v).trans_eq (by ring))
  exact hh pa pc

lemma rescale (hx : Reads f D d X x)
    (hf : ∀ i s, (f.env i s).Fits (d (f.n i)) (d' (f.n i))) :
    Reads f D d' X (fun i s => (x i s).rescale (hf i s)) :=
  let ⟨r,hr,h⟩ := hx
  ⟨r,hr,h.mono fun _ k s => (k s).rescale _⟩

lemma push (hx : Reads f D d X x) (Y : ℕ → Frame ℕ)
    (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Reads f D d Y (fun i s => (x i s).push _ (M _) (hm _)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.push M hm hf, h.mono fun _ k s => (k s).push _ _ (hf _)⟩

lemma sum (hx : Reads f D d X x) (hy : Reads f D d Y y) :
    Reads f D d (fun n => (X n).sum (Y n)) (fun i s => (x i s).sum (y i s)) :=
  let ⟨_,hr,h⟩ := hx
  let ⟨_,hs,k⟩ := hy
  ⟨_, hr.sum hs, (h.and k).mono fun _ a s => (a.1 s).sum (a.2 s)⟩

lemma sup (hx : Reads f D d X x) (hy : Reads f D d X x') :
    Reads f D d X (fun i s => x i s ⊔ x' i s) :=
  (hx.sum hy).push X _ (fun _ _ => Surj.codiag 1) (fun _ _ => CanPush.codiag _)

end Reads

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

section

/-! # From volume to distance (§K5)

A *tuned* family of points is readable even with arbitrary shifts
(after a prescribed change of rows). Volumes agree to o(1) because
the row determinant correction is common. Thus calls between tuned
families agree to o(1) (a call is a volume difference). Finally in
fixed strips, tail-square differences compare by mean value, and
the distances also agree.

For distance comparison the change-of-rows needn't even preserve Cell.
Extreme condition numbers, for example coming from the output mode
weights, are not an issue.

-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter ShiftedLattice Topology

variable [Sound] {p : Plan}

/-- A prescribed row change. -/
structure DistanceTest (X : Rack) where
  mat (n : ℕ) : Mats (X n).toFrame (X n)
  surj (n b) : Surj (mat n b)

/-- Pushing the shifted lattices through the given dial yields a
readable wave. -/
def Tuned (f : SelectedScales p) (D : Dim) (X : Rack) (m : DistanceTest X) (x : On f X) : Prop :=
  ∀ t : ℝ, Reads f D (fun n => (X n).bulk) (fun n => X n)
    (fun i s => (shift (x i s).val t).push (X _) _ (m.surj _))

namespace Tuned

variable {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}

theorem congr (h : Tuned f D X m x) (e : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
    Tuned f D X m y :=
  fun t => (h t).congr (e.mono fun _ hi s => by rw [hi s])

theorem raised (h : Tuned f D X m x) (a : ℝ) :
    Tuned f D X m (fun i s => shift (x i s) a) :=
  fun t => (h (a+t)).congr (.of_forall fun i s => by rw [←shift_shift]; rfl)

theorem sup (h : Tuned f D X m x) (k : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊔ y i s) := by
  intro t
  apply ((h t).sup (k t)).congr
  refine .of_forall fun i s => eq_of_forall_ge_iff fun _ => ?_
  rw [sup_le_iff, Lat.push_le, Lat.push_le, Lat.push_le, ← Lat.sup_arrow, ← shift_sup]
  rfl

theorem volume (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (s s' : p.P) :
    Tendsto (fun i => vol (x i s) - vol (x i s')) f.V (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h 0).vol hf (half_pos hε)] with i hi
  specialize hi s s'
  rw [shift_zero, shift_zero, Lat.vol_gl, Lat.vol_gl] at hi

  rw [add_sub_add_right_eq_sub, ← Cell.liftH_vol, ← Cell.liftH_vol, liftH_ht,
    liftH_ht, ← map_sub] at hi
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [abs_le]
  have hh : StrictMono (algebraMap ℝ (RealGerm cloud)) := algebraMap_strictMono _
  refine ⟨hh.le_iff_le.mp ?_, hh.le_iff_le.mp (abs_le.mp hi).2⟩
  rw [map_neg]
  exact (abs_le.mp hi).1

theorem calls (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P) (t : ℝ) :
    Tendsto (fun i => call (x i s) (y i s) t - call (x i s') (y i s') t)
      f.V (𝓝 0) := by
  have q := ((k.sup (h.raised t)).volume hf s s').sub ((h.raised t).volume hf s s')
  rw [sub_self] at q
  exact q.congr fun i => sub_sub_sub_comm ..

theorem calls_at (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P)
    (t : f.I → ℝ) (M : ℝ) (ht : ∀ᶠ i in f.V, t i ∈ Set.Icc 0 M) :
    Tendsto (fun i => call (x i s) (y i s) (t i) - call (x i s') (y i s') (t i))
      f.V (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (f.V.map t) ht
  change Tendsto t f.V (𝓝 c) at hc
  apply (calls hf h k s s' c).congr_dist
  have r := (tendsto_iff_dist_tendsto_zero.mp hc).const_mul 2
  rw [mul_zero] at r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) r
  rw [dist_comm, two_mul]
  apply (dist_sub_sub_le ..).trans
  exact add_le_add
    (by simpa using (lipschitz_call (x i s) (y i s)).dist_le_mul (t i) c)
    (by simpa using (lipschitz_call (x i s') (y i s')).dist_le_mul (t i) c)

theorem tails (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hM : 0 < M) (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => tail (x i s) (y i s) 0 ^ 2 - tail (x i s') (y i s') 0 ^ 2)
      f.V (𝓝 0) := by
  let A i t := tail (x i s) (y i s) t ^ 2 - tail (x i s') (y i s') t ^ 2
  let B i t := call (x i s) (y i s) t - call (x i s') (y i s') t
  have der i t : HasDerivAt (A i) (-2 * B i t) t := by
    unfold B
    rw [mul_sub,neg_mul,neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  choose t ht he using fun i =>
    exists_hasDerivAt_eq_slope (A i) (fun t => -2 * B i t) hM
      (fun z _ => (der i z).continuousAt.continuousWithinAt)
      (fun z _ => der i z)

  have q : Tendsto (fun i => 2 * M * B i (t i)) f.V (𝓝 (2 * M * 0)) :=
    (calls_at hf h k s s' t M (.of_forall fun i => Set.Ioo_subset_Icc_self (ht i))).const_mul _
  rw [mul_zero] at q
  apply q.congr'
  filter_upwards [hs] with i hi
  have van (r) : tail (x i r) (y i r) M = 0 := by
    simpa only [tail_shift_left,zero_add] using tail_zero_of_le (hi r).2
  have ha : A i M = 0 := by simp [A,van]
  specialize he i
  rw [ha, sub_zero, eq_div_iff hM.ne'] at he
  change 2 * M * B i (t i) = A i 0
  linarith only [he]

theorem distance (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => dist (x i s) (y i s) - dist (x i s') (y i s'))
      f.V (𝓝 0) := by
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hh := hs.mono fun _ hi s => (hi s).mono (le_max_left M 1)

  have q := (tails hf h k hm hh s s').add
    (tails hf k h hm (hh.mono fun _ hi s => (hi s).symm) s s')
  rw [add_zero] at q
  have q' : Tendsto (fun i => dist (x i s) (y i s) ^ 2 - dist (x i s') (y i s') ^ 2)
      f.V (𝓝 0) :=
    q.congr fun i => by rw [dist_sq_tail, dist_sq_tail]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have lim := q'.abs.sqrt
  rw [abs_zero,Real.sqrt_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) lim
  have cut {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a-b‖ ≤ √|a^2-b^2| := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), sq]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith))
      (abs_nonneg _)
  exact cut dist_nonneg dist_nonneg

end Tuned

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

section

/-! # Conditioning readable waves by arithmetic pullbacks (§K5)

A pull can be financed if we have a constant-cost split: one paid push
and fiber suffice; the inverse is only used semantically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter ShiftedLattice

variable [Sound]

lemma Decode.fiber {W : Env ℕ} {d : Bulk ℕ} {X Y : Frame ℕ}
    {σ : ℕ → Places.Arch} {r : ∀ b, Trace ((X.sum Y) b)} {x : Lat W d (X.sum Y)}
    (h : Decode σ r x) :
    Decode σ (fun b => (r b).fiber) (x.pull Y _ (fun _ => Inj.inr ..)) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.fiber,p.fiber_lat,fun b => ?_⟩
  rw [Rep.fiber_pp,hp,Trace.eval_fiber]

private lemma pull_after_split {W : Env ℕ} {d : Bulk ℕ} {X Y Z : Frame ℕ}
    (y : Lat W d Y) (M : Mats Y X) (A : Mats (Z.sum X) Y)
    (hm : ∀ b, Inj (M b)) (ha : ∀ b, Surj (A b)) (hi : ∀ b, Inj (A b))
    (hp : ∀ b v, A b *ᵥ M b *ᵥ v = PP.pad _ v) :
    (y.push (Z.sum X) A ha).pull X _ (fun _ => Inj.inr ..) = y.pull X M hm := by
  choose N h using fun b => (ha b).right
  have k b : N b * A b = 1 := by
    refine ext_iff_mulVec.mpr fun v => hi b ?_
    rw [← mulVec_mulVec,mulVec_mulVec _ _ (N b),h,one_mulVec,one_mulVec]
  rw [Lat.push_eq_pull _ _ _ N ha (fun b => Inj.of_left (h b)) h k, Lat.pull_pull]
  apply Lat.pull_congr
  refine .of_forall fun b => ext_iff_mulVec.mpr fun v => hi b ?_
  rw [mulVec_mulVec,← Matrix.mul_assoc,h,Matrix.one_mul,
    fromRows_mulVec,one_mulVec,zero_mulVec,hp]
  rfl

namespace Reads

variable {p : Plan} {f : SelectedScales p} {D : Dim} {d : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

lemma fiber {x : Wave f d (fun n => (X n).sum (Y n))}
    (hx : Reads f D d _ x) :
    Reads f D d Y (fun i s => (x i s).pull _ _ (fun _ => Inj.inr ..)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.fiber,h.mono fun _ k s => (k s).fiber⟩

lemma pull {y : Wave f d Y} (hy : Reads f D d Y y)
    (X : ℕ → Frame ℕ) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Inj (M n b)) (hf : ∀ n b, CanPull (M n b)) :
    Reads f D d X (fun i s => (y i s).pull _ (M _) (hm _)) := by
  classical
  choose A hA using hf
  let Z n : Frame ℕ := { idx := fun b => (A n b).J }
  refine (hy.push (fun n => (Z n).sum (X n)) _ (fun n b => (A n b).surj) hA).fiber.congr ?_
  exact .of_forall fun i s => pull_after_split _ _ _ _ _
    (fun b => (A (f.n i) b).inj) (fun b => (A (f.n i) b).pad)

lemma inf {x y : Wave f d X} (hx : Reads f D d X x) (hy : Reads f D d X y) :
    Reads f D d X (fun i s => x i s ⊓ y i s) :=
  (hx.sum hy).pull X _ (fun _ _ => Inj.graph 1) (fun _ _ => CanPull.diag _)

end Reads

private lemma push_inf {W : Env ℕ} {d : Bulk ℕ} {X : Frame ℕ}
    (x y : Lat W d X) (M : Mats X X) (hm : ∀ b, Surj (M b)) :
    (x ⊓ y).push X M hm = x.push X M hm ⊓ y.push X M hm := by
  choose N h using fun b => (hm b).right
  have k b : N b * M b = 1 := mul_eq_one_comm.mp (h b)
  simp only [Lat.push_eq_pull _ _ _ N hm (fun b => Inj.of_left (h b)) h k, Lat.pull_inf]

lemma Tuned.inf {p : Plan} {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}
    (hx : Tuned f D X m x) (hy : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊓ y i s) := by
  intro t
  refine ((hx t).inf (hy t)).congr (.of_forall fun i s => ?_)
  rw [← push_inf, ← shift_inf]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

section

/-! # Bounds for a polynomial matrix (§K5)

On modes, use the nilpotent convolution (`Winding.wind`) of polynomial
coefficients. The dressed test uses the **unit radius** convolution
for arithmetic entries, with the true radius moved to input and output
weights. Column scores only; they can be read on mode index at site 0.
We finance the unimpaired unit-radius convolution via the polynomial
height, both archimedean operator and ultrametric entries, with no
degree penalty here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Winding

section Finite

variable {X : Type}

open scoped Matrix.Norms.L2Operator in
lemma cash_wind [Fintype X] [DecidableEq X]
    {g : Matrix X X (Polynomial ℂ)} {μ : Places.Law} {d : ℕ} {b : ℝ}
    (h : MatrixHeight.MeanPolyBound μ d b g) (n : ℕ) : HeightBound μ b (wind 1 n g) := by
  apply HeightBound.iff.mpr
  apply MatrixHeight.MeanMajorant.imp h
  intro v c k
  cases v with
  | fin w =>
    intro i j
    rw [wind_apply]
    split
    · simpa only [Complex.ofReal_one, one_pow, mul_one, map_apply] using
        (k.coeff (i.1.val - j.1.val) i.2 j.2)
    · simp [Real.exp_nonneg]
  | arch σ =>
    let G := g.map (Polynomial.map σ.toAlgHom.toRingHom)
    rw [MatrixHeight.LocalBound, show (wind 1 n g).map σ = wind 1 n G from by
      ext i j
      simp [wind_apply,G,apply_ite σ]]
    apply wind_norm_le _ _ _ (Real.exp_nonneg _)
    intro z
    rw [Complex.ofReal_one,one_mul]
    convert k.arch z (Circle.norm_coe _).le using 2
    ext i j
    simp [G,MatrixHeight.run,Polynomial.eval_map]

/-- Complex diagonal weight for mark k. -/
def mark (r : ℝ) (k : ℕ) : ℂ :=
  Real.exp (-(k * Real.log r))

lemma mark_ne_zero (r : ℝ) (k : ℕ) : mark r k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

lemma mark_eq {r : ℝ} (hr : 0 < r) (k : ℕ) : mark r k = (r:ℂ)⁻¹ ^ k := by
  simp [mark,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hr, inv_pow]

private lemma mark_cancel {r : ℝ} (hr : 0 < r) {i j : ℕ} (h : j ≤ i) :
    mark r i * (r:ℂ) ^ (i-j) = mark r j := by
  rw [mark_eq hr, mark_eq hr]
  conv_lhs =>
    lhs; rw [← Nat.add_sub_of_le h, pow_add, inv_pow (r:ℂ) (i-j)]
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')), mul_one]

variable [DecidableEq X]

def unroll (r : ℝ) (n : ℕ) (X : Type) [DecidableEq X] :
    Matrix (Fin n × X) (Fin n × X) ℂ :=
  diagonal fun i => mark r i.1

lemma surj_mark [Fintype X] (r : ℝ) (k : X → ℕ) :
    Surj (diagonal fun i => mark r (k i)) := by
  intro v
  refine ⟨fun i => (mark r (k i))⁻¹ * v i, ?_⟩
  ext i
  simp [mulVec,dotProduct,diagonal_apply,mark_ne_zero]

variable [Fintype X]

lemma surj_unroll (r : ℝ) (n : ℕ) : Surj (unroll r n X) := surj_mark _ _

lemma surj_wind (r : ℝ) (n : ℕ) (g : Pairing.PolyGate X) :
    Surj (wind r n g.val) :=
  fun x => ⟨wind r n g⁻¹.val *ᵥ x, by
    rw [mulVec_mulVec, ← wind_mul, Units.mul_inv, wind_one, one_mulVec]⟩

/-- Wire all input modes in parallel by adding mode index at site zero. -/
def array (n : ℕ) (L : Layout ℝ X) : Layout ℝ (Fin n × X) :=
  (Layout.atom 0 _).prod L

variable [Nonempty X]

lemma sites_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.sites ⊆ (Gen.pulse L).portLayout.sites := by
  intro y hy
  rw [PortLayout.mem_sites] at hy ⊢
  rcases hy with h|h
  · exact Or.inl h
  rcases Layout.supp_prod (.atom 0 (Fin n)) L h with h|h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr h

lemma rad_array (n : ℕ) [NeZero n] (L : Layout ℝ X) :
    (Gen.pulse (array n L)).portLayout.rad ≤ (Gen.pulse L).portLayout.rad :=
  (PortLayout.rad_le_iff ..).mpr fun _ h => PortLayout.le_rad _ (sites_array _ _ h)

variable (t s r : ℝ) (n : ℕ) [NeZero n] (L : Layout ℝ X) (g : Pairing.PolyGate X)

@[implicit_reducible]
def dress : RowTest (Fin n × X) where
  g :=
    { portLayout := (Gen.pulse (array n L)).portLayout
      mat := wind 1 n g.val
      surj := surj_wind _ _ _ }
  score i := s / t + -(i.1.val * Real.log r)

lemma dress_score :
    (dress t s r n L g).g.portLayout.net.At 0 (dress t s r n L g).score := by
  intro i j h
  simp only [dress]
  rw [h.1 rfl]

lemma cash_dress {μ : Places.Law} {d : ℕ} {c : ℝ} (h : MatrixHeight.MeanPolyBound μ d c g.val) :
    HeightBound μ c (dress t s r n L g).g.mat :=
  cash_wind h n

variable (σ : Places.Arch) (G : Pairing.PolyGate X)

lemma eval_dress_mat (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    ((dress t s r n L g).eval σ).mat =
      unroll r n X * (dilation t s _ * wind r n G.val) := by
  ext i j
  rw [RowTest.eval_mat]
  simp only [dress, Real.exp_add, Complex.ofReal_mul, unroll, diagonal_mul, dilation,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    wind_apply, hg, Complex.ofReal_one, one_pow, mul_one]
  split
  · rw [← mark, ← mark_cancel hr (by assumption)]
    ring
  · simp

lemma eval_dress (hr : 0 < r)
    (hg : ∀ i j k, (G.val i j).coeff k = σ ((g.val i j).coeff k)) :
    (Trace.leaf (dress t s r n L g)).eval σ =
      (Gen.pulse (array n L)).pp.push _ ((surj_unroll r n).mul
        ((Surj.dilation t s _).mul (surj_wind r n G))) := by
  rw [Trace.eval_leaf]
  simp only [Gen.pp, PP.push, Gen.push, Gen.rows, Gen.pulse, eval_dress_mat t s r n L g σ G hr hg]
  congr 2
  ext (_|i) j
  · contradiction
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  change Fin n × X at j
  simp [one_apply]
  let A := unroll r n X * (dilation t s (Fin n × X) * wind r n G.val)
  change A i j = ∑ a, A i a * if a = j then 1 else 0
  simp [mul_ite]

end Finite

section Families

open Calibration

abbrev rackArray (X : Reg ℕ) (n : ℕ → ℕ) [∀ b, NeZero (n b)] : Reg ℕ :=
  .mkOf fun b => Fin (n b) × X b

lemma Decode.dress [Sound] {W : Env ℕ} {d : Bulk ℕ} (X : Reg ℕ)
    (n : ℕ → ℕ) [∀ b, NeZero (n b)]
    (L : ∀ b, Layout ℝ (X b)) (g G : ∀ b, Pairing.PolyGate (X b)) (σ : ℕ → Places.Arch)
    (s r : ℝ) (hr : 0 < r)
    (hg : ∀ b i j k, ((G b).val i j).coeff k = σ b (((g b).val i j).coeff k))
    (p : Rep W d (rackArray X n))
    (hp : ∀ b, p.pp b = (Gen.pulse (array (n b) (L b))).pp) :
    Decode σ (fun b => .leaf (dress (W.t b) s r (n b) (L b) (g b)))
      ((ShiftedLattice.shift (p.lat.push (rackArray X n) _ (fun b => surj_wind r (n b) (G b))) s).push
        (rackArray X n) _ (fun b => surj_unroll r (n b))) := by
  simp only [Lat.shift_eq, Lat.push_push]
  rw [←Rep.push_lat]
  refine ⟨_,rfl, fun b => ?_⟩
  rw [Rep.push_pp, hp]
  exact (eval_dress (W.t b) s r (n b) (L b) (g b) (σ b) (G b) hr (hg b)).symm

abbrev modeRack (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => rackArray (X n) (width n)

open Filter

lemma Funded.dress (p : Plan) (X : Rack)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] (s : ℝ) (r : ℕ → ℝ)
    (L : ∀ n b, Layout ℝ (X n b)) (g : ∀ n b, Pairing.PolyGate (X n b))
    (hr : p.Budget (fun n b => (Gen.pulse (L n b)).portLayout.rad))
    (hn : p.Bounded (fun n b => (Gen.pulse (L n b)).portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, ∃ d, MatrixHeight.MeanPolyBound (p.μ n) d (c n b) (g n b).val) :
    Funded p (modeRack X width).dim (X := fun n => modeRack X width n)
      (fun n b => .leaf (dress (p.t n b) s (r n) (width n b) (L n b) (g n b))) := by
  refine Funded.leaf _ _ (hr.mono ?_) (hn.mono ?_) hc
    (fun n b => dress_score _ _ _ _ _ _) ?_ (fun _ _ => le_rfl)
  · exact .of_forall fun n => .of_forall fun b => rad_array ..
  · exact .of_forall fun n => .of_forall fun b =>
      Nat.cast_le.mpr (Finset.card_le_card (sites_array _ _))
  · exact h.mono fun _ hh => hh.mono fun _ ⟨_,he⟩ => cash_dress _ _ _ _ _ _ he

end Families

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

section

/-! # Evaluating a single coordinate (§K5)

After a tuned array goes through a slot, it remains tuned. Norms
on the slot scale can then be compared: we get an adequate signal
there, even for macroscopically growing slot counts.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice Matrix

section Slot

variable {P : ℕ} [NeZero P] (j : Fin P)
    (m : ℕ → ℕ) [∀ i, NeZero (m i)] (X : Frame ℕ)

private lemma adj {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {f : B → A} (hf : Function.Injective f) :
    CanPull (rd f)ᴴ := by
  convert CanPull.cols hf using 1
  ext i j
  rw [rd_adjoint_apply]
  simp [Matrix.one_apply,eq_comm]

lemma CanPull.blot (b : ℕ) : CanPull (Window.blot j m X b) := by
  rw [Window.blot,cut,←conjTranspose_one,←conjTranspose_kronecker,rd_tensor]
  exact adj ((seat_inj ..).prodMap Function.injective_id)

omit [NeZero P] in
lemma CanPush.read (b : ℕ) : CanPush (Window.read j m X b) := by
  rw [Window.read,see,rd_tensor]
  exact CanPush.rows ((slot_inj ..).prodMap Function.injective_id)

end Slot

def DistanceTest.unroll (X : Rack) (r : ℕ → ℝ)
    (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    DistanceTest (Modes X width) where
  mat n b := ModeTests.unroll (r n) (width n b) (X n b)
  surj _ _ := surj_unroll _ _

variable [Sound] {p : Plan} {f : SelectedScales p} {D : Dim}
    (X : Rack) (r : ℕ → ℝ)
    (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
    [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))

def DistanceTest.slot : DistanceTest (Modes X m) where
  mat n b := diagonal fun i => mark (r n) (port (j n) (m n b) i.1)
  surj _ _ := surj_mark _ _

lemma Reads.slot {d : ℕ → Bulk ℕ}
    {x : Wave f d (fun n => Modes X (full P m) n)}
    (hx : Reads f D d _ x) :
    Reads f D d (fun n => Modes X m n)
      (fun i s => latRun (m := m _) (X := X _) (j _) (x i s)) :=
  (hx.pull _ _ (fun n => blot_inj (j n) (m n) (X n)) (fun _ _ => CanPull.blot ..)).push
    _ _ (fun n => read_surj (j n) (m n) (X n)) (fun _ _ => CanPush.read ..)

lemma Tuned.slot {x : On f (Modes X (full P m))}
    (hx : Tuned f D _ (DistanceTest.unroll X r _) x)
    (y : On f (Modes X m))
    (Fits : ∀ i s, (f.env i s).Fits (Modes X (full P m) (f.n i)).bulk
      (Modes X m (f.n i)).bulk)
    (he : ∀ i s t,
      latRun (m := m _) (X := X _) (j (f.n i)) ((shift (x i s).val t).rescale (Fits i s)) =
        shift (y i s).val t) :
    Tuned f D _ (DistanceTest.slot X r P m j) y := by
  intro t
  refine (((hx t).rescale Fits).slot X P m j).congr (.of_forall fun i s => ?_)
  rw [← he, Lat.rescale_push]
  exact latRun_diagonal (s := fun _ a => mark (r (f.n i)) a.1) _ _
    (fun _ _ => mark_ne_zero _ _)

omit [Sound] in
lemma dim_modes (n b : ℕ) :
    (Modes X m).dim n b = m n b * X.dim n b := by
  rw [← rack_dim]
  exact Rack.dim_prod (fun k => rack (m k)) X n b

omit [Sound] in
lemma Signal.slot (hf : Matched f) (hx : p.Sized X)
    (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
    (hm : p.Fits (fun n b => m n b)) :
    Signal f (Modes X (full P m)).dim (fun n => (Modes X m n).bulk) where
  matched := hf
  fits := by
    apply (((Plan.Fits.constCloud (fun n => P n)).mul hm).mul hx.fits).congr
    refine .of_forall fun n => .of_forall fun b => ?_
    rw [dim_modes,full,Nat.cast_mul]
  ratio := by
    filter_upwards [hp] with n hn
    refine .of_forall fun b => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hn (Rack.dim_pos (Modes X m) n b).le)
    rw [dim_modes,dim_modes,full,Nat.cast_mul,mul_assoc]

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
end
end

end

/-! # Evaluating expressions in mode coordinates (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

variable [Sound] [HasCellAction] [HasInterchange]

private theorem repeatVac_play {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] {y : Cell W X}
    {L : ∀ b, Layout ℝ (X b)}
    (h : y.Play (fun b => .pulse (L b))) :
    (repeatVac d y).Play (fun b => .pulse (array (d b) (L b))) := by
  rw [repeatVac, Cell.pack_eq_tensor]
  refine Cell.Play.prod_pulse (L := fun _ => .atom 0 _) ?_ h
  simp only [← Gen.wire_pulse]
  exact Cell.play_cellO ..

theorem ModeExpr.tuned {p : Plan} {f : SelectedScales p} {w : Waist p} {X : Rack}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {d : ℕ → ℕ → ℕ} [∀ n b, NeZero (d n b)]
    {x : On f (Modes X d)}
    (hx : ModeExpr f w X r d x) :
    Tuned f (Modes X d).dim _ (DistanceTest.unroll X r d) x := by
  induction hx with
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k
  | shift _ _ h => exact h.raised _
  | congr _ e h => exact h.congr e
  | wire x L g hs hu h =>
    intro t
    obtain ⟨_,_,_,hc,hg⟩ := hu
    have ha := Funded.dress p X d t r L g hs.rad hs.count hc
      (hg.mono fun _ hn => hn.mono fun _ hb => ⟨_,hb.1⟩)
    refine ⟨_,ha,?_⟩
    filter_upwards [h] with i hi s
    obtain ⟨y,hy,hp⟩ := hi s
    rw [← hp.push, Lat.rescale_self, ← (repeatVac_play (d _) hy).lat]
    exact Decode.dress (X (f.n i)) (d _) (L _) (g _)
      (fun b => Pairing.PolyGate.conj (f.σ i s b) (g _ b)) _ t _ (hr _)
      (by intros; simp [Pairing.PolyGate.conj_val]) _ (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
