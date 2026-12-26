/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/Displacement.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.MeanAgreement
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Contraction
public import Azurite.Theory.Schanuel.Schanuel.VolumeComparison.Deviation
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.HeightBounds

set_option linter.all false -- as in the upstream build

section

/-!
# Mean deficit of a switch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

abbrev Costs (s : Season ι) (v : Profile) := ∀ i, Sample v (s.eps i) → ℝ

section mean
variable {μ : ι → Law} {b : ∀ i, JointMean (μ i) v (s.eps i)}
variable {u u' : Costs s v} {f f' : Batch s v → ℝ} {x y : ℝ}

/-- A limiting mean, via actual costs. Cf. Presentation.Batch.Mean (which uses
uniform finite averages rather than arithmetic means). -/
structure Returns (b : ∀ i, JointMean (μ i) v (s.eps i))
    (u : Costs s v) (f : Batch s v → ℝ) (x : ℝ) : Prop where
  point (a : Batch s v) : Tendsto (fun i => u i (a i)) s.U (𝓝 (f a))
  average : Tendsto (fun i => (b i).arch (u i)) s.U (𝓝 x)
  bounded : ∃ C, ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ C

namespace Returns

lemma const (b : ∀ i, JointMean (μ i) v (s.eps i)) (c : ℝ) :
    Returns b (fun _ _ => c) (fun _ => c) c :=
  ⟨fun _ => tendsto_const_nhds, by simp, |c|, .of_forall fun _ _ => le_rfl⟩

lemma add (h : Returns b u f x) (k : Returns b u' f' y) :
    Returns b (fun i a => u i a + u' i a) (fun a => f a + f' a) (x+y) := by
  refine ⟨fun a => (h.point a).add (k.point a),
    by simpa only [mean_add] using h.average.add k.average, ?_⟩
  obtain ⟨c,hc⟩ := h.bounded
  obtain ⟨d,hd⟩ := k.bounded
  exact ⟨c+d, (hc.and hd).mono (fun _ hh a => (abs_add_le ..).trans
    (add_le_add (hh.1 a) (hh.2 a)))⟩

lemma light (h : Returns b u f x) :
    ∀ᶠ i in (s.U : Filter ι), SampleLogBounded (u i) :=
  let ⟨_, hc⟩ := h.bounded
  hc.mono fun _ => SampleLogBounded.bdd _

private lemma uniform (b : ∀ i, JointMean (μ i) v (s.eps i))
    {p : ∀ i, Sample v (s.eps i) → Prop}
    (h : ∀ a : Batch s v, ∀ᶠ i in (s.U : Filter ι), p i (a i)) :
    ∀ᶠ i in (s.U : Filter ι), ∀ a, p i a := by
  have := fun i => (b i).nonempty
  filter_upwards [h (fun i => Classical.epsilon fun a => ¬ p i a)] with i hi a
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬ p i a) ⟨a,ha⟩ hi

lemma le (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a ≤ f' a) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, u i a ≤ u' i a + ε :=
    uniform b fun a => ((h.point a).eventually_lt ((k.point a).add_const ε)
      ((hf a).trans_lt (lt_add_of_pos_right _ he))).mono fun _ => le_of_lt
  have k' := k.add (const b ε)
  apply le_of_tendsto_of_tendsto h.average k'.average
  filter_upwards [hu, h.light, k'.light] with i hi hh hk
  exact (b i).mono hh hk hi

lemma eq (h : Returns b u f x) (k : Returns b u' f' y) (hf : ∀ a, f a = f' a) : x = y :=
  le_antisymm (h.le k (fun a => (hf a).le)) (k.le h (fun a => (hf a).ge))

lemma receipt (b : ∀ i, JointMean (μ i) v (s.eps i))
    (point : ∀ a : Batch s v, Tendsto (fun i => u i (a i)) s.U (𝓝 (f a)))
    (c : ℝ) (bound : ∀ a, |f a| ≤ c) :
    ∃ x, Returns b u f x := by
  let r := c+1
  have hu : ∀ᶠ i in (s.U : Filter ι), ∀ a, |u i a| ≤ r :=
    uniform b fun a => (point a).abs.eventually
      (ge_mem_nhds ((bound a).trans_lt (lt_add_one c)))
  let g i := (b i).arch (u i)
  have hg : ∀ᶠ i in (s.U : Filter ι), g i ∈ Set.Icc (-r) r := by
    filter_upwards [hu] with i hi
    have hl := SampleLogBounded.bdd r hi
    constructor
    · rw [← (b i).const (-r)]
      exact (b i).mono (SampleLogBounded.const _) hl (fun a => (abs_le.mp (hi a)).1)
    · rw [← (b i).const r]
      exact (b i).mono hl (SampleLogBounded.const _) (fun a => (abs_le.mp (hi a)).2)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -r) (b := r)).ultrafilter_le_nhds' (s.U.map g) hg
  exact ⟨x, point, hx, r, hu⟩

end Returns
end mean

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

/-- All the data to compare switches in one season. -/
structure Game (s : Season ι) (v : Profile) extends Twin v s where
  tight : v.Tight
  conic : PeriodRelations.Score.Conic v
  law : ι → Law
  bath : ∀ i, JointMean (law i) v (s.eps i)

namespace Game

variable (t : Game s v)

/-- Observable model deficit. -/
def deficit (p q : Figure s X) (r : ℝ) (a : Batch s v) : ℝ :=
  call (p.pt t.cold) (q.pt t.cold) r - call (p.pt (s.warm a)) (q.pt (s.warm a)) r

lemma deficit_nonneg (p q : Figure s X) (r : ℝ) (a : Batch s v) :
    0 ≤ t.deficit p q r a :=
  sub_nonneg.mpr (t.contract_call a p q r)

/-- Panel cost difference. -/
def scan (v : Profile) (p q : Figure s X) (b : Panel p q) (r : ℝ) : Costs s v :=
  fun i a => b.ice v r i - b.heat r i a

lemma earns (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    ∃ x, Returns t.bath (scan v p q b r) (t.deficit p q r) x :=
  Returns.receipt _ (fun a => (t.cold_calls p q b r).sub (t.warm_calls a p q b r))
    (call (p.pt t.cold) (q.pt t.cold) r) (fun a => by
      rw [abs_of_nonneg (t.deficit_nonneg ..)]
      exact sub_le_self _ (call_nonneg ..))

/-- The central quantity: mean deficit. -/
def loss (p q : Figure s X) (r : ℝ) : ℝ :=
  (t.earns p q (.box ..) r).choose

lemma returns (p q : Figure s X) (r : ℝ) :
    Returns t.bath (scan v p q (.box ..) r) (t.deficit p q r) (t.loss p q r) :=
  (t.earns ..).choose_spec

lemma panel (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Returns t.bath (scan v p q b r) (t.deficit p q r) (t.loss p q r) := by
  obtain ⟨x,h⟩ := t.earns p q b r
  rwa [← h.eq (t.returns p q r) (fun _ => rfl)]

lemma loss_nonneg (p q : Figure s X) (r : ℝ) : 0 ≤ t.loss p q r :=
  (Returns.const _ 0).le (t.returns p q r) (t.deficit_nonneg p q r)

/-- Zero mean deficit suffices for agreement. -/
lemma agreement {p q : Figure s X} {r : ℝ} (h : t.loss p q r = 0) :
    Tendsto (fun i => (t.bath i).arch fun u => min 1 |scan v p q (.box ..) r i u|)
      s.U (𝓝 0) := by
  have k := t.returns p q r
  rw [h] at k
  obtain ⟨x,u⟩ := Returns.receipt t.bath
    (f := fun a => min 1 |t.deficit p q r a|)
    (u := fun i u => min 1 |scan v p q (.box ..) r i u|)
    (fun a => (tendsto_const_nhds (x := (1:ℝ))).min (k.point a).abs) 1 (fun _ => by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left ..)
  have eq : x = 0 :=
    le_antisymm
      (u.le k (fun a => (min_le_right ..).trans_eq (abs_of_nonneg (t.deficit_nonneg ..))))
      ((Returns.const _ 0).le u (fun _ => le_min zero_le_one (abs_nonneg _)))
  exact eq ▸ u.average

lemma loss_reflect (p q : Figure s X) (r : ℝ) : t.loss p q r = t.loss q p (-r) := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [sub_eq_sub_iff_sub_eq_sub, call_reflect, call_reflect]
  have := t.basic_cold
  have := t.basic_warm a
  rw [vol_shift, vol_shift, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt, Basic.vol_pt]

lemma loss_prod_left (p : Figure s X) (q q' : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p.prod q') r = t.loss q q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_left, Basic.call_prod_left]

lemma loss_prod_right (p p' : Figure s X) (q : Figure s Y) (r : ℝ) :
    t.loss (p.prod q) (p'.prod q) r = t.loss p p' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_prod_right, Basic.call_prod_right]

lemma loss_relabel (p q : Figure s X) (e : ∀ i, X i ≃ Y i) (r : ℝ) :
    t.loss (p.relabel e) (q.relabel e) r = t.loss p q r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  have := t.basic_cold
  have := t.basic_warm a
  unfold deficit
  rw [Basic.call_relabel, Basic.call_relabel]

lemma loss_congr {p q p' q' : Figure s X}
    (hp : p.pt t.cold = p'.pt t.cold) (hq : q.pt t.cold = q'.pt t.cold) (r : ℝ) :
    t.loss p q r = t.loss p' q' r := by
  refine (t.returns ..).eq (t.returns ..) (fun a => ?_)
  unfold deficit
  rw [hp, hq, DistanceContracts.push_eq (t.contracts a) hp, DistanceContracts.push_eq (t.contracts a) hq]

lemma loss_bound (p q p' q' : Figure s X) (r : ℝ) :
    t.loss p q r ≤ t.loss p' q' r +
      2 * (dist (p.pt t.cold) (p'.pt t.cold) + dist (q.pt t.cold) (q'.pt t.cold)) := by
  refine (t.returns ..).le ((t.returns ..).add (Returns.const ..)) (fun a => ?_)
  have h (m : Model s) :
      |call (p.pt m) (q.pt m) r - call (p'.pt m) (q'.pt m) r| ≤
      dist (p.pt m) (p'.pt m) + dist (q.pt m) (q'.pt m) := by
    simpa only [Real.dist_eq, sub_self, abs_zero, add_zero] using
      dist_call_le (p.pt m) (q.pt m) (p'.pt m) (q'.pt m) r r
  unfold deficit
  linear_combination (abs_le.mp (h t.cold)).2 + (abs_le.mp (h (s.warm a))).1 +
    t.contracts a p p' + t.contracts a q q'

open scoped unitInterval in
/-- Deficits accumulate along a cold chord. -/
lemma loss_chain {p q k : Figure s X} {u : I}
    (hk : k.pt t.cold = CAT.chord (p.pt t.cold) (q.pt t.cold) u) (r : ℝ) :
    t.loss p k (u*r) + t.loss k q ((1-(u:ℝ))*r) ≤ t.loss p q r := by
  refine ((t.returns ..).add (t.returns ..)).le (t.returns ..) (fun a => ?_)
  have H := call_from_chord (q.pt t.cold) (p.pt t.cold) r (σ u)
  rw [CAT.chord_symm, unitInterval.coe_symm_eq] at H
  unfold deficit
  rw [hk, call_to_chord, H]
  have tri := call_triangle (p.pt (s.warm a)) (k.pt (s.warm a)) (q.pt (s.warm a))
    (u*r) ((1-(u:ℝ))*r)
  rw [← add_mul, add_sub_cancel, one_mul] at tri
  linear_combination tri

lemma loss_slide (hX : X.Warm) (c : ∀ i, Config (X i)) (x y z g r : ℝ) :
    t.loss (signed hX c (x+g) (y+g)) (signed hX c (x+g) (z+g)) r =
      t.loss (signed hX c x y) (signed hX c x z) r := by
  let p a := signed hX c x a
  let q a := signed hX c (x+g) (a+g)
  let k i := g * s.eps i
  have mk : s.Mild (fun i => |k i + 0| / s.eps i) := by
    refine (s.mild_const |g|).of_le (fun i => ?_)
    rw [add_zero, div_le_iff₀ (s.eps_pos i)]
    rw [show k i = g * s.eps i from rfl]
    rw [abs_mul, abs_of_pos (s.eps_pos i)]
  let b : Panel (q y) (q z) := Board.std _ _ _ mk
  have eq (a i) : (q a).tile i = ((p a).tile i).slide (k i) := by
    change Tile.signed (c i) _ _ = (Tile.signed (c i) _ _).slide _
    rw [Tile.slide_signed, show k i = g * s.eps i from rfl]
    rw [add_mul, add_mul, add_comm (x * _), add_comm (a * _)]
  apply tendsto_nhds_unique (t.panel _ _ b r).average
  refine (t.returns (p y) (p z) r).average.congr' ?_
  filter_upwards [(t.returns (p y) (p z) r).light] with i hi
  refine ((t.bath i).stationary (wall (k i)) hi).symm.trans ?_
  congr 1
  ext a
  symm
  change ((q y).tile i).ice ((q z).tile i) (k i + 0) r v (s.side i) -
    ((q y).tile i).heat ((q z).tile i) (k i + 0) r ⟨_, a.P, s.side i⟩ = _
  rw [eq, eq, Tile.ice_slide _ _ _ _ _ t.tight t.conic, Tile.heat_slide _ _ _ _ _ (t.bath i)]
  rfl

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
end
end

end

section

/-!
# Height bounds for balanced endpoints
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open ModeTests

/-! ## Stamp condition -/

section stamp

variable {X Y : Type}

/-- A single full labeling of ports. -/
def Labelled (p : Tile X) : Prop :=
  ∃ e : X ≃ p.gen.portLayout.port, p.gen.mat = probe e

namespace Labelled
variable {p : Tile X} {q : Tile Y}

lemma wire [Fintype X] [Nonempty X] (x : ℝ) : Labelled (Tile.wire X x) := by
  classical
  refine ⟨.refl _, ?_⟩
  ext i j
  simp [Tile.wire, Gen.wire_mat, probe_apply, Matrix.one_apply]

lemma rows (h : Labelled p) (e : Y ≃ X) : Labelled (p.rows e) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨e.trans l, ?_⟩
  ext i j
  change p.gen.mat (e i) j = _
  rw [hl]
  rfl

lemma prod (hp : Labelled p) (hq : Labelled q) : Labelled (p.prod q) := by
  classical
  obtain ⟨l,hl⟩ := hp
  obtain ⟨m,hm⟩ := hq
  refine ⟨l.prodCongr m, ?_⟩
  ext ⟨i,j⟩ ⟨r,s⟩
  change p.gen.mat i r * q.gen.mat j s = probe (l.prodCongr m) _ _
  rw [hl, hm]
  simp [probe_apply, ite_and]
  split_ifs <;> rfl

lemma fixed (h : Labelled p) (σ : Arch) (i j) : σ (p.gen.mat i j) = p.gen.mat i j := by
  classical
  obtain ⟨l,hl⟩ := h
  rw [hl, probe_apply]
  split <;> simp

private lemma heightBound_probe [Fintype X] [Fintype Y] (μ : Law)
    {f : X → Y} (hf : Function.Injective f) :
    HeightBound μ 0 (probe f) := by
  classical
  exact HeightBound.one.submatrix hf Function.injective_id

lemma heightBound [Fintype X] (h : Labelled p) (μ : Law) : HeightBound μ 0 p.gen.mat := by
  obtain ⟨l,hl⟩ := h
  rw [hl]
  exact heightBound_probe μ l.injective

end Labelled
end stamp

section

variable {X Y : ThermalReg s.thermalScale} [Sound]

/-- Both tiles labelled, sharing portLayout. -/
structure Stamped (p q : Figure s X) : Prop where
  same (i) : (p.tile i).gen.portLayout = (q.tile i).gen.portLayout
  lp (i) : Labelled (p.tile i)
  lq (i) : Labelled (q.tile i)

namespace Stamped

variable [Frames] {p p' : Figure s X}

lemma wire (hX : X.Warm) (x : ℝ) : Stamped (Figure.wire hX x) (Figure.wire hX x) :=
  ⟨fun _ => rfl, fun _ => Labelled.wire _, fun _ => Labelled.wire _⟩

lemma relabel_right (h : Stamped p p') (e : ∀ i, X i ≃ X i) :
    Stamped p (p'.relabel e) :=
  ⟨h.same, h.lp, fun i => (h.lq i).rows _⟩

lemma prod {q q' : Figure s Y} (h : Stamped p p') (k : Stamped q q') :
    Stamped (p.prod q) (p'.prod q') :=
  ⟨fun i => congrArg₂ PortLayout.prod (h.same i) (k.same i),
    fun i => (h.lp i).prod (k.lp i), fun i => (h.lq i).prod (k.lq i)⟩

end Stamped
end

/-! ## VolumeComparison applied to switch rows -/

section judge

variable {X : Type} {p q : Tile X} (b : Bin p.gen.portLayout q.gen.portLayout)

@[implicit_reducible] def test (t r : ℝ) : RowTest X :=
  ⟨b.gen p q, fun j => b.score p q r j / t⟩

lemma eval_test (hp : Labelled p) (hq : Labelled q) (t r : ℝ) (σ : Arch) :
    (test b t r).eval σ = b.thaw p q r t := by
  apply Gen.mk.injEq .. |>.mpr
  refine ⟨rfl, heq_of_eq ?_⟩
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, mul_comm]
  apply congrArg
  change σ (b.fill p.gen.mat q.gen.mat i j) = b.fill p.gen.mat q.gen.mat i j
  by_cases hj : j ∈ Set.range b.ports
  · obtain ⟨(j|j),rfl⟩ := hj
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL]
      exact hp.fixed ..
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR]
      exact hq.fixed ..
  rw [b.fill_void _ _ i hj, map_zero]

lemma score_test (t r : ℝ) : PeriodRelations.Score.IsScore b.dst.net (test b t r).score :=
  (PeriodRelations.Score.IsScore.atom b.y (fun a => (bif a then q.pay + -r else p.pay) / t)).pull
    b.tagAt.local_atom

variable [Fintype X]

lemma heightBound_test (hp : Labelled p) (hq : Labelled q) (μ : Law) (t r : ℝ) :
    HeightBound μ 1 (test b t r).g.mat := by
  have m := ((hp.heightBound μ).mul (Labelled.heightBound_probe _ b.injL)).add
    ((hq.heightBound μ).mul (Labelled.heightBound_probe _ b.injR))
  simp only [add_zero] at m
  exact m

lemma bound_test [VolumeComparison.DeviationBound] (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    [Nonempty X] (hp : Labelled p) (hq : Labelled q)
    (size : (Fintype.card b.dst.port : ℝ) = 2 * Fintype.card X)
    {t : ℝ} {μ : Law} (β : JointMean μ v t) (side : Side) (r : ℝ) {g : ℝ} (hg : 0 < g)
    (C : ℝ)
    (hcst : ∀ u : Sample v t,
      |b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩| ≤ C) :
    β.arch (fun u => b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩) ≤
      2000000 * (t + g + t^2 * Real.log (2 * Fintype.card X)/g + t + b.dst.rad) := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have he := VolumeComparison.DeviationBound.compare hv hc β side (test b t r)
    (d := Fintype.card b.dst.port) (by exact_mod_cast Fintype.card_pos)
    hg (score_test ..) (RowTest.hasRoom_port _) (heightBound_test b hp hq μ t r)
    (fun _ => RowTest.ofPort _) (n*C)
  let f (u : Sample v t) := b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩
  have hl : SampleLogBounded f := SampleLogBounded.bdd C hcst
  refine (β.mono hl hl.abs (fun _ => le_abs_self _)).trans ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mean_const_mul]
  refine le_trans ?_ (he.trans ?_)
  · apply le_of_eq; apply congrArg
    funext u
    have hs : (fun j => t * (test b t r).score j) = b.score p q r :=
      funext fun j => mul_div_cancel₀ _ β.tpos.ne'
    rw [eval_test b hp hq, hs, Gen.total, Gen.coldTotal, abs_sub_comm (_*_), ← mul_sub]
    change n * |f u| = min _ |n * f u|
    rw [abs_mul, abs_of_pos hn, min_eq_right (mul_le_mul_of_nonneg_left (hcst u) hn.le)]
  · rw [VolumeComparison.error, size, show (test b t r).g.portLayout = b.dst from rfl]
    unfold n
    exact le_of_eq (by ring)

end judge

private lemma compact_bin {l r : PortLayout} (h : l = r) :
    ∃ b : Bin l r, b.dst.rad ≤ l.rad ∧ Fintype.card b.dst.port = 2 * Fintype.card l.port := by
  subst r
  refine ⟨Bin.trim l 0, ?_, ?_⟩
  · simpa [l.rad_nonneg] using Bin.rad_trim l 0
  · change Fintype.card (l.port × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

variable {X : ThermalReg s.thermalScale} [Sound] {p q : Figure s X}

private lemma stamped_board (h : Stamped p q) :
    ∃ b : Board p.toSeries q.toSeries,
      ∀ i, (Fintype.card (b.bin i).dst.port : ℝ) = 2 * Fintype.card (X i) := by
  choose bin rad size using fun i => compact_bin (h.same i)
  refine ⟨⟨bin,p.rad.of_le fun i =>
    div_le_div_of_nonneg_right (rad i) (s.eps_pos i).le⟩, ?_⟩
  intro i
  obtain ⟨e,-⟩ := h.lp i
  rw [Fintype.card_congr e]
  exact_mod_cast size i

variable [VolumeComparison.DeviationBound] [Frames] [HasCellAction]

/-- Endpoint deficit at any strike bounded independently of strike,
on the scale of the square root of the register rate. -/
lemma Game.bridge (t : Game s v) (hX : X.Warm) (h : Stamped p q)
    (r : ℝ) {g : ℝ} (hg : 0 < g) :
    t.loss p q r ≤ 2000000 * (g + X.rate / g) := by
  obtain ⟨b,hb⟩ := stamped_board h
  have hrate : Tendsto (fun i => s.eps i ^ 2 * Real.log (2 * Fintype.card (X i)))
      s.U (𝓝 X.rate) := by
    have h' : Tendsto (fun i => s.eps i ^ 2 * Real.log (Fintype.card (X i)))
        s.U (𝓝 X.rate) := hX.hasRate
    have k := ((s.eps_zero.pow 2).mul_const (Real.log 2)).add h'
    rw [sq, zero_mul, zero_mul, zero_add] at k
    refine k.congr fun i => ?_
    rw [Real.log_mul (by norm_num) (by positivity), mul_add]
  have hrad : Tendsto (fun i => (b.bin i).dst.rad) s.U (𝓝 0) := by
    refine (b.rad.tendsto (fun i => div_nonneg (PortLayout.rad_nonneg _) (s.eps_pos i).le)).congr
      fun i => mul_div_cancel₀ _ (s.eps_pos i).ne'
  have he := ((((s.eps_zero.add_const g).add (hrate.div_const g)).add s.eps_zero).add
    hrad).const_mul 2000000
  rw [zero_add, add_zero, add_zero] at he
  have k := t.panel p q b r
  refine le_of_tendsto_of_tendsto k.average he ?_
  obtain ⟨C,hC⟩ := k.bounded
  filter_upwards [hC] with i hi
  exact bound_test (b.bin i) t.tight t.conic (h.lp i) (h.lq i) (hb i)
    (t.bath i) (s.side i) r hg C hi

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
end
end

end

/-!
# Repeated displacement with shear handoffs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open scoped unitInterval

/-! ## Extending aligned triples -/

def part (n : ℕ) : I := ⟨((n:ℝ)+1)⁻¹, inv_nonneg.mpr (by positivity),
  inv_le_one_of_one_le₀ (by simp)⟩

section
open CAT

variable {Z : Type*} [MetricSpace Z] [CAT.Space Z]

/-- A chain of equal straight steps can be prolonged backwards:
it suffices that the first two steps are straight together. -/
lemma link {p k d q : Z} (n : ℕ)
    (h : k = chord p d halfTime)
    (hd : d = chord k q (part n)) :
    k = chord p q (part (n+1)) := by
  -- both sides fixed points of the same strict contraction
  let w := chord p q (part (n+1))
  have hw : w = chord p (chord w q (part n)) halfTime := by
    have e := (chord_convexComb p q (part (n+1)) 1 (part n)).symm
    rw [chord_one] at e
    unfold w
    rw [e, chord_chord_tip]
    congr 1
    ext
    simp [Set.Icc.coe_convexComb, part]
    field_simp
    ring
  have he := dist_chord_tip p d (chord w q (part n)) halfTime
  rw [coe_halfTime, ← hw, ← h, hd] at he
  have he' := dist_chord_le k q w q (part n)
  rw [dist_self, mul_zero] at he'
  change k = w
  apply dist_le_zero.mp
  linarith only [he, he', mul_nonneg (part n).property.1 (dist_nonneg (x := k) (y := w))]

end

variable {X Y : ThermalReg s.thermalScale} [Sound] [Frames] [HasCellAction]

section

def Divides (m : Model s) (u : I) (p k q : Figure s X) : Prop :=
  k.pt m = CAT.chord (p.pt m) (q.pt m) u

namespace Divides
variable {m : Model s} {u : I} {p k q : Figure s X}

omit [Frames] [HasCellAction] in
lemma move (h : Divides m u p k q) (f : Figure s X → Figure s Y)
    (hf : ∀ x y, dist ((f x).pt m) ((f y).pt m) = dist (x.pt m) (y.pt m)) :
    Divides m u (f p) (f k) (f q) := by
  apply CAT.eq_chord
  · rw [hf, hf, h, CAT.dist_chord_left]
  · rw [hf, hf, h, CAT.dist_chord_right]

variable [Basic m]

lemma pad (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (p.prod z) (k.prod z) (q.prod z) :=
  h.move (·.prod z) (fun _ _ => Basic.dist_prod_right ..)

lemma prepend (h : Divides m u p k q) (z : Figure s Y) :
    Divides m u (z.prod p) (z.prod k) (z.prod q) :=
  h.move z.prod (fun _ _ => Basic.dist_prod_left ..)

lemma relabel (h : Divides m u p k q) (e : ∀ i, X i ≃ Y i) :
    Divides m u (p.relabel e) (k.relabel e) (q.relabel e) :=
  h.move (·.relabel e) (fun _ _ => Basic.dist_relabel ..)

end Divides
end

/-! ## Handoff at a tie -/

section

def regroup (X Y : ThermalReg s.thermalScale) (i : ι) :
    ((X ◇ X) ◇ Y) i ≃ (X ◇ (X ◇ Y)) i := Equiv.prodAssoc ..

def rewire (c : ∀ i, Config (X i)) (Y : ThermalReg s.thermalScale) (i : ι) :
    (X ◇ (X ◇ Y)) i ≃ (X ◇ (X ◇ Y)) i :=
  (regroup X Y i).symm.trans <|
    ((c i).shear.prodCongr (Equiv.refl (Y i))).trans (regroup X Y i)

variable (m : Model s) [Basic m]

lemma shear_assoc (c : ∀ i, Config (X i)) (a d : Figure s X) (z : Figure s Y) :
    ((a.prod (d.prod z)).relabel (rewire c Y)).pt m =
      ((((a.prod d).relabel (fun i => (c i).shear)).prod z).relabel (regroup X Y)).pt m := by
  have ha : (((a.prod d).prod z).relabel (regroup X Y)).pt m = (a.prod (d.prod z)).pt m :=
    Basic.pt_assoc ..
  refine (Basic.relabel_congr ha.symm (rewire c Y)).trans ?_
  let e (i : ι) : ((X ◇ X) ◇ Y) i ≃ ((X ◇ X) ◇ Y) i :=
    (c i).shear.prodCongr (Equiv.refl (Y i))
  have he : (fun i => (regroup X Y i).trans (rewire c Y i)) =
      (fun i => (e i).trans (regroup X Y i)) := by
    funext i
    apply Equiv.ext
    intro u; simp [rewire, e]
  rw [Basic.pt_relabel_trans, he, ← Basic.pt_relabel_trans]
  apply Basic.relabel_congr
  refine (Basic.pt_relabel_prod ..).trans ?_
  exact Basic.prod_congr rfl (Basic.pt_relabel_refl _)

lemma handoff (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y : ℝ) {g : ℝ} (hg : 0 ≤ g) (z : Figure s Y) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    let p := (signed hX c (x+g) (y+g)).prod z
    let k := (signed hX c (x+g) (y+g+g)).prod z
    ((d.prod p).relabel (rewire c Y)).pt m = (d.prod p).pt m ∧
    Divides m CAT.halfTime (a.prod p) (d.prod p) ((d.prod k).relabel (rewire c Y)) := by
  have hx : x ≤ x + g := by linarith
  dsimp only
  constructor
  · rw [shear_assoc]
    have ht := h.tie hX c hx (y+g)
    refine (Basic.relabel_congr (Basic.prod_congr ht.symm (Eq.refl (z.pt m))) _).trans ?_
    exact Basic.pt_assoc ..
  · have hc : Divides m CAT.halfTime
        (west hX c x (x+g) y (y+g))
        (west hX c x (x+g) (y+g) (y+g))
        (east hX c x (x+g) (y+g+g) (y+g)) := by
      have e := h.chord_chart hX c hx hx y (y+g) (y+g+g) (y+g) CAT.halfTime
      have rs w : ray w w CAT.halfTime = w := by unfold ray; ring
      have ry : ray y (y+g+g) CAT.halfTime = y+g := by
        rw [ray, CAT.coe_halfTime]; ring
      rw [h.toStraight.toTie.chart_east hX c hx (show y+g ≤ y+g+g by linarith),
        rs, rs, rs, ry, chart, ite_eq_left (show y ≤ y+g by linarith), chart, ite_eq_left le_rfl] at e
      exact e.symm
    have h' := (hc.pad z).relabel (regroup X Y)
    unfold Divides east west regroup at h'
    rw [Basic.pt_assoc, Basic.pt_assoc] at h'
    rw [Divides, shear_assoc]
    exact h'

end

/-! ## Keeping endpoint distance under control -/

section

/-- Keep two figures centered and keep track of their squared distance. -/
structure Near (m : Model s) (a b : Figure s X) (d : ℝ) : Prop where
  left : Core m a
  right : Core m b
  cost : dist (a.pt m) (b.pt m) ^ 2 = d

namespace Near

variable {m : Model s} [Basic m] {a b : Figure s X} {d : ℝ}

lemma relabel (h : Near m a b d) (e : ∀ i, X i ≃ Y i) :
    Near m (a.relabel e) (b.relabel e) d :=
  ⟨h.left.relabel _, h.right.relabel _, by rw [Basic.dist_relabel, h.cost]⟩

lemma prod {a' b' : Figure s Y} {d' : ℝ} (h : Near m a b d) (k : Near m a' b' d') :
    Near m (a.prod a') (b.prod b') (d+d') :=
  ⟨h.left.prod k.left, h.right.prod k.right, by
    rw [h.left.dist_prod_sq h.right k.left k.right, h.cost, k.cost]⟩

lemma step (h : Ridge m) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ) :
    Near m (signed hX c x y) (Figure.wire hX x) (X.rate/2 * (y-x)^2) := by
  refine ⟨h.signed_core .., (h.signed_core ..).congr (Basic.pt_signed_diag hX c _), ?_⟩
  rw [← Basic.pt_signed_diag hX c, h.dist_signed_sq, sub_self]
  ring

end Near
end

/-! ## Induction -/

namespace Game

/-- Repeating the step n+1 times. The train will run:
* from a product of the step's source with a fixed tail z;
* through the product of its target with z (on the cold chord);
* to a point q.

Total deficit thus accumulates. Moreover we carry along a
matched pair of stamps p', q', close to start and finish. -/
lemma train (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) (n : ℕ) :
    let a := signed hX c x y
    let d := signed hX c x (y+g)
    ∃ (Y : ThermalReg s.thermalScale) (z : Figure s Y) (q p' q' : Figure s (X ◇ Y)),
      (X ◇ Y).Warm ∧ (X ◇ Y).rate = (n+1:ℝ)*X.rate ∧
      Divides t.cold (part n) (a.prod z) (d.prod z) q ∧
      (n+1:ℝ)*t.loss a d r ≤ t.loss (a.prod z) q ((n+1:ℝ)*r) ∧
      Stamped p' q' ∧
      Near t.cold (a.prod z) p' ((n+1:ℝ)*(X.rate/2 * (y-x)^2)) ∧
      Near t.cold q q' ((n+1:ℝ)*(X.rate/2 * (y+g-x)^2)) := by
  have := t.basic_cold
  induction n generalizing x y with
  | zero =>
    intro a d
    let z : Figure s unitR := Figure.wire ThermalReg.warm_unit 0
    have hz : Core t.cold z := Core.of_origin (Basic.pt_wire_zero _)
    have zz : Near t.cold z z 0 := ⟨hz,hz,by simp⟩
    refine ⟨_, z, d.prod z, _, _, hX.pair ThermalReg.warm_unit, ?_, ?_, ?_,
      (Stamped.wire hX x).prod (Stamped.wire ThermalReg.warm_unit 0), ?_, ?_⟩
    · rw [(hX.hasRate.pair ThermalReg.hasRate_unit).rate]; simp
    · rw [Divides, show part 0 = 1 by ext; norm_num [part], CAT.chord_one]
    · rw [loss_prod_right]; simp
    · simpa using (Near.step t.ridge hX c x y).prod zz
    · simpa using (Near.step t.ridge hX c x (y+g)).prod zz
  | succ n ih =>
    obtain ⟨Y,z,u,p',q',hw,hr,hd,hl,hs,hp,hq⟩ := ih (x+g) (y+g)
    intro a d
    let w := Figure.wire hX x
    let p := (signed hX c (x+g) (y+g)).prod z
    let e := rewire c Y
    let N := (n.succ+1:ℝ)
    let q := (d.prod u).relabel e
    obtain ⟨ht,hmid⟩ := handoff t.cold t.ridge hX c x y hg z

    -- straightness
    have hlink : Divides t.cold (part (n+1)) (a.prod p) (d.prod p) q := by
      refine link n hmid ?_
      have hk := (hd.prepend d).relabel e
      unfold Divides at hk
      rwa [ht] at hk

    refine ⟨_, p, q, w.prod p', (w.prod q').relabel e, hX.pair hw, ?_, hlink, ?_,
      ((Stamped.wire hX x).prod hs).relabel_right e, ?_, ?_⟩
    · rw [(hX.hasRate.pair hw.hasRate).rate, hr]
      push_cast
      ring
    · -- loss bound
      have hsc : (part (n+1):ℝ)*(N*r) = r :=
        inv_mul_cancel_left₀ (show N ≠ 0 from by unfold N; positivity) _
      have hrem : (1-(part (n+1):ℝ))*(N*r) = (n+1:ℝ)*r := by
        rw [sub_mul, hsc]
        unfold N
        push_cast
        ring
      have hrewire (s') : t.loss (d.prod p) q s' = t.loss p u s' :=
        calc
          _ = t.loss ((d.prod p).relabel e) ((d.prod u).relabel e) s' :=
            t.loss_congr ht.symm rfl s'
          _ = _ := by rw [loss_relabel, loss_prod_left]
      refine le_trans ?_ (t.loss_chain hlink (N*r))
      rw [hsc, hrem, hrewire, loss_prod_right]
      rw [loss_slide] at hl
      refine le_trans ?_ (add_le_add le_rfl hl)
      push_cast
      exact le_of_eq (by ring)
    · convert (Near.step t.ridge hX c x y).prod hp using 1
      push_cast
      ring
    · convert ((Near.step t.ridge hX c x (y+g)).prod hq).relabel e using 1
      push_cast
      ring

/-- Deficit vanishes in a single ascending step. -/
lemma no_loss [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i)) (x y : ℝ)
    {g : ℝ} (hg : 0 ≤ g) (r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x (y+g)) r = 0 := by
  refine le_antisymm ?_ (t.loss_nonneg ..)
  by_contra! h
  -- Choose a train long enough to swamp the square-root slack.
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := ((ht.atTop_mul_const h).eventually (eventually_gt_atTop (
    2000000 * (1 + X.rate) +
    2 * (Real.sqrt (X.rate/2 * (y-x)^2) + Real.sqrt (X.rate/2 * (y+g-x)^2))))).exists
  obtain ⟨Y,z,q,p',q',hw,hr,-,hl,hs,hp,hq⟩ := t.train hX c x y hg r n
  have pos : 0 < Real.sqrt (n+1:ℝ) := by positivity
  have H := hl.trans ((t.loss_bound ..).trans (add_le_add (t.bridge hw hs _ pos) le_rfl))
  have nn : 0 ≤ (n+1:ℝ) := by positivity
  have cost {a b : Figure s (X ◇ Y)} {d : ℝ} (k : Near t.cold a b ((n+1:ℝ)*d)) :
      dist (a.pt t.cold) (b.pt t.cold) = Real.sqrt (n+1:ℝ) * Real.sqrt d := by
    rw [← Real.sqrt_mul nn, ← k.cost, Real.sqrt_sq dist_nonneg]
  have adj : (X ◇ Y).rate / Real.sqrt (n+1:ℝ) = Real.sqrt (n+1:ℝ) * X.rate := by
    rw [hr, div_eq_iff pos.ne', mul_right_comm (Real.sqrt _), ← sq, Real.sq_sqrt nn]
  rw [cost hp, cost hq, adj] at H
  have hc := mul_lt_mul_of_pos_left hn pos
  rw [← mul_assoc _ _ (t.loss ..), ← sq, Real.sq_sqrt nn] at hc
  exact (hc.trans_le H).ne (by ring)

/-- Either orientation. -/
lemma no_loss' [VolumeComparison.DeviationBound] (t : Game s v) (hX : X.Warm) (c : ∀ i, Config (X i))
    (x y y' r : ℝ) :
    t.loss (signed hX c x y) (signed hX c x y') r = 0 := by
  rcases le_total y y' with a | a
  · simpa using t.no_loss hX c x y (sub_nonneg.mpr a) r
  · rw [loss_reflect]
    simpa using t.no_loss hX c x y' (sub_nonneg.mpr a) (-r)

end Game

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

theorem of_estimates [VolumeComparison.DeviationBound] : Agreement where
  agrees hv hc t _ b _ hX c x y y' r := by
    let game : Game _ _ := ⟨t, hv, hc, _, b⟩
    have k := game.agreement (game.no_loss' hX c x y y' r)
    exact k

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
