/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/Gauge.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Subquotient
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Series
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorProduct
public import Azurite.Theory.Schanuel.Schanuel.GHZ.MeanAgreement
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
public import Azurite.Theory.Schanuel.Schanuel.ExteriorCost.Switch
public import Azurite.Theory.Schanuel.Schanuel.GHZ.GaugeExistence
import Azurite.Theory.Schanuel.Schanuel.GHZ.Frequency
public import Azurite.Theory.Schanuel.Schanuel.GHZ.SwitchBound

set_option linter.all false -- as in the upstream build

section

/-!
# The cold model

This is an iterated ultrafilter: first take temperature to zero
at each fixed pace index. All phase-stable objects with a known
exact cold volume can be compared using switches.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat PeriodRelations.Score ShiftedLattice

variable {ι : Type} {v : Profile}

/-- Cold hypotheses and inner net. -/
structure ColdLimit (v : Profile) where
  snow : PeriodRelations.Score.ColdLimit v
  tight : v.Tight
  conic : Conic v
  paint : RotationTree v

namespace ColdLimit
variable (g : ColdLimit v) (s : Season ι)

def U : Ultrafilter (ι × g.snow.ι) :=
  s.U.bind fun i => g.snow.U.map (Prod.mk i)

lemma eventually_iff {p : ι × g.snow.ι → Prop} :
    (∀ᶠ j in g.U s, p j) ↔ ∀ᶠ i in s.U, ∀ᶠ k in g.snow.U, p (i,k) := .rfl

lemma tendsto_fst : Tendsto (Prod.fst : ι × g.snow.ι → ι) (g.U s) s.U :=
  fun _ h => (g.eventually_iff s).mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

/-- Patch exceptionally hot inner indices. -/
lemma fits (i : ι) : ∃ k, g.snow.t k ≤ s.eps i :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).exists

def atIndex (i : ι) (k : g.snow.ι) : g.snow.ι :=
  if g.snow.t k ≤ s.eps i then k else (g.fits s i).choose

lemma eventually_at (i : ι) : ∀ᶠ k in g.snow.U, g.atIndex s i k = k :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).mono fun _ h => ite_eq_left h

lemma tends_at (i : ι) : Tendsto (g.atIndex s i) g.snow.U g.snow.U :=
  tendsto_id.congr' ((g.eventually_at s i).mono fun _ h => h.symm)

@[implicit_reducible] def model : Model s where
  κ := ι × g.snow.ι
  W := {
    U := g.U s
    eps j := s.eps j.1
    eps_pos _ := s.eps_pos _
    eps_zero := s.eps_zero.comp (g.tendsto_fst s)
    side j := s.side j.1
    t j := g.snow.t (g.atIndex s j.1 j.2)
    price _ := g.snow.price _
    t_le j := by
      unfold atIndex
      split
      · assumption
      · exact (g.fits s j.1).choose_spec }
  ix := Prod.fst
  eps _ := rfl
  follows := g.tendsto_fst s

lemma trim_inner {f : ι × g.snow.ι → ℝ} {r : ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f (i,k)) g.snow.U (𝓝 (r i))) :
    trim (g.U s) f = trim (g.U s) (fun j => r j.1) := by
  rw [← sub_eq_zero, ← trim_sub, ← map_zero (algebraMap ℝ (RealGerm (g.U s))), trim_tendsto_iff]
  intro a ha
  refine (g.eventually_iff s).mpr (.of_forall fun i => ?_)
  exact (show Tendsto (fun k => f (i,k) - r i) _ (𝓝 0) from
    (sub_self (r i)) ▸ (h i).sub_const _).eventually ha

lemma tends_trim {f : ι → ℝ} {r : ℝ} :
    trim (g.U s) (fun j => f j.1) = liftH r ↔ Tendsto f s.U (𝓝 r) := by
  change trim _ _ = algebraMap ℝ (RealGerm (g.U s)) r ↔ _
  rw [trim_tendsto_iff]
  refine ⟨fun h a ha => ?_, fun h => h.comp (g.tendsto_fst s)⟩
  have h' : ∀ᶠ j : ι × g.snow.ι in g.U s, f j.1 ∈ a := h.eventually ha
  exact ((g.eventually_iff s).mp h').mono fun _ hi => hi.exists.choose_spec

end ColdLimit

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v)

lemma Tile.Uniform.firm {X : Type} {p : Tile X} (hp : p.Uniform) : p.gen.Firm := by
  intro σ
  obtain ⟨z,hz,he⟩ := hp σ
  exact ⟨fun _ => z, Layout.pure_const _ _, fun _ => hz, he⟩

lemma Tile.Balanced.volume {X : Type} [Fintype X] [Nonempty X] {p : Tile X}
    (h : p.Balanced v) (hp : p.Uniform) (side : Side) :
    Tendsto (fun k => p.gen.vol ⟨_, g.snow.price k, side⟩ + p.pay) g.snow.U (𝓝 0) := by
  have ht := p.gen.tendsto_coldVolume g.tight (.zero _) side
  simp_rw [Pi.zero_apply, fee_const _ _ p.gen.vec_ne, add_zero] at ht
  rw [← tendsto_nhds_unique (ht.add_const _) (h side)]
  simpa only [Gen.thaw_zero] using (g.snow.vol p.gen hp.firm (.zero _) side).add_const p.pay

variable [Sound]

/-- Switch-stable with cold volume zero. -/
structure UniformZeroVolume (p : Series s X) : Prop where
  uniform (i) : (p.tile i).Uniform
  zero : vol (p.lat (g.model s)) = 0

lemma uniform_zeroVolume_of_balanced (p : Series s X) (h : ∀ i, (p.tile i).Balanced v)
    (hp : ∀ i, (p.tile i).Uniform) : UniformZeroVolume g p := by
  refine ⟨hp, ?_⟩
  rw [Series.vol_lat]
  refine (g.trim_inner s (r := fun _ => 0) (fun i => ?_)).trans ?_
  · exact ((h i).volume g (hp i) (s.side i)).comp (g.tends_at s i)
  · simp

lemma uniform_zeroVolume_of_gem (p : Series s X) (h : ∀ i, (p.tile i).Gem) : UniformZeroVolume g p :=
  ⟨fun i => (h i).uniform, p.vol_zero _ h⟩

lemma Figure.uniform_zeroVolume (p : Figure s X) : UniformZeroVolume g p.toSeries :=
  uniform_zeroVolume_of_gem g _ p.gem

lemma Board.call_ice {p q : Series s X} (d : Board p q)
    (hp : UniformZeroVolume g p) (hq : UniformZeroVolume g q) (r : ℝ) :
    call (p.lat (g.model s)) (q.lat (g.model s)) r =
      trim (g.U s) (fun j => d.ice v r j.1) := by
  rw [d.call_fee _ r hp.zero]
  refine g.trim_inner s (fun i => ?_)
  exact ((d.bin i).snow_heat _ _ r g.snow (hp.uniform i) (hq.uniform i) (s.side i)).comp (g.tends_at s i)

lemma ColdLimit.cold_calls (hc : (g.model s).OK) (p q : Figure s X)
    (d : Panel p q) (r : ℝ) :
    Tendsto (d.ice v r) s.U (𝓝 (call (p.pt (g.model s)) (q.pt (g.model s)) r)) := by
  rw [← g.tends_trim s]
  exact (p.lift_call (g.model s) hc q r |>.trans
    (d.call_ice g (p.uniform_zeroVolume g) (q.uniform_zeroVolume g) _)).symm

namespace ColdLimit
variable (hc : (g.model s).OK) (a : Batch s v)
include hc

lemma warm_le (p q : Figure s X) (r : ℝ) :
    call (p.lat (s.warm a)) (q.lat (s.warm a)) r ≤
    liftH (call (p.pt (g.model s)) (q.pt (g.model s)) r) := by
  let d : Panel p q := .box ..
  have hu := (g.cold_calls hc p q d r).add (s.eps_zero.mul_const (Real.log 2))
  rw [zero_mul, add_zero] at hu
  rw [d.call_fee (s.warm a) r (p.vol_lat _)]
  exact (trim_mono (.of_forall fun i =>
    show d.heat r i (a i) ≤ d.ice v r i + s.eps i * Real.log 2 from
      (d.bin i).heat_le _ _ _ g.tight (p.gem i) (q.gem i) (a i) (s.side i))).trans
    (trim_tendsto_iff.mpr hu).le

lemma warm_thin (p q : Figure s X) :
    Thin (p.lat (s.warm a)) (q.lat (s.warm a)) :=
  ⟨_, integrable_call .., fun r _ => g.warm_le hc a p q r⟩

lemma warm_ok [Frames] : (s.warm a).OK where
  signed hX c x y := by
    rw [← Series.lat_wire_zero]
    let p := Figure.wire hX 0
    let q := Figure.signed hX c x y
    exact ⟨g.warm_thin hc a p q, g.warm_thin hc a q p⟩

def twin [Frames] [HasCellAction] [HasInterchange] (hc : (g.model s).OK)
    (hr : Ridge (g.model s)) : Twin v s where
  cold := g.model s
  basic_cold := hc.basic _
  ridge := hr
  basic_warm a := (g.warm_ok hc a).basic _
  contract_call a _ p q r :=
    (HeightGroup.strictMono_liftH.le_iff_le).mp <|
      (p.lift_call (s.warm a) (g.warm_ok hc a) q r).le.trans (g.warm_le hc a p q r)
  cold_calls := g.cold_calls hc
  warm_calls a := Figure.tends_fee _ (g.warm_ok hc a)

end ColdLimit

/-! ### Exact action of finite covers -/

open scoped Matrix.Norms.L2Operator

lemma uniform_zeroVolume_le_of_made (p q : Series s X)
    (h : ∀ i, (p.tile i).Made (q.tile i)) :
    p.lat (g.model s) ≤ q.lat (g.model s) := by
  classical
  let W := (g.model s).W
  change p.lat _ ≤ q.lat _
  refine p.lat_le_of_routes _ (c := W.eps) ?_ ((g.eventually_iff s).mpr ?_)
  · change W.Mild (fun j => W.eps j / W.eps j)
    simpa [div_self (W.eps_pos _).ne'] using W.mild_const 1
  refine .of_forall fun i => ?_
  obtain ⟨hp,E,hE,hm⟩ := h i
  have ht : Tendsto (fun k => W.t (i,k)) g.snow.U (𝓝 0) :=
    g.snow.zero.comp (g.tends_at s i)
  have he := ht.const_mul ‖E‖
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (s.eps_pos i))] with k hk
  have hn := (s.eps_pos i).le
  exact Tile.play_routes hp ⟨E, ⟨hn, hE.mono hn, (ThermalPrice.op_iff ..).mpr <|
    le_trans ((le_div_iff₀ (W.t_pos _)).mpr hk)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩, hm⟩

section
variable [HasInterchange]

/-- A family of masks presents the target lattice point, provided
that they cover a GEM representative. -/
lemma frosted_of_cover (q : Series s X) (hq : ∀ i, (q.tile i).Gem)
    (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (q.tile i)) :
    ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = q.lat (g.model s) := by
  let p : Series s X := ⟨f, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (h i).rad⟩
  have hp := uniform_zeroVolume_of_balanced g p (fun i => (h i).tight) (fun i => (h i).uniform)
  refine ⟨p, rfl, hp, ?_⟩
  choose u hu using fun i => (h i).made
  let t : Series s unitR := ⟨u, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (hu i).2.2.1⟩
  have ht := uniform_zeroVolume_of_balanced g t (fun i => (hu i).1) (fun i => (hu i).2.1)
  have htu : t.lat (g.model s) = (Series.wire unitR 0).lat (g.model s) := by
    rw [Series.lat_wire_zero]
    exact t.lat_scalar _ ht.zero

  apply eq_of_le_of_vol _ (by rw [hp.zero, q.vol_zero _ hq])
  have e := Series.relabel_lat_congr (g.model s)
    (Series.prod_lat_congr (p := q) rfl htu) (Y := X) (fun _ => .prodPUnit ..)
  rw [Series.lat_unit_right] at e
  rw [← e]
  exact uniform_zeroVolume_le_of_made g _ _ (fun i => (hu i).2.2.2)

end

/-! ### Patches as a convexity certificate -/

open scoped unitInterval

namespace ColdLimit

abbrev Pad (X : ThermalReg s.thermalScale) := Floor (g.model s).W ((g.model s).post X)

/-- A lattice point represented by a finite-level family. -/
def Frozen (f : ∀ i, Tile (X i)) (x : g.Pad X) : Prop :=
  ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = x

def Painted (t : I) (x y z : g.Pad X) : Prop :=
  ∃ F : ∀ i, Patch (X i),
    g.Frozen (fun i => (F i).tile 0) x ∧
    g.Frozen (fun i => (F i).tile 1) y ∧
    g.Frozen (fun i => (F i).tile t) z

theorem paint_uniq {f : ∀ i, Tile (X i)} {x y : g.Pad X}
    (h : g.Frozen f x) (k : g.Frozen f y) : x = y := by
  obtain ⟨p,rfl,_,rfl⟩ := h
  obtain ⟨q,e,_,rfl⟩ := k
  rw [Series.ext' (fun i => congrFun e i)]

lemma frozen_call {f h : ∀ i, Tile (X i)} {x y : g.Pad X}
    (hx : g.Frozen f x) (hy : g.Frozen h y) (r : ℝ) :
    call x y r =
      trim (g.U s) (fun j => (f j.1).ice (h j.1) 0 r v (s.side j.1)) := by
  obtain ⟨p,rfl,hp,rfl⟩ := hx
  obtain ⟨q,rfl,hq,rfl⟩ := hy
  exact (Board.box p q).call_ice g hp hq r

theorem convex_call {t : I} {x y z x' y' z' : g.Pad X}
    (h : g.Painted t x y z) (h' : g.Painted t x' y' z') (r s' : ℝ) :
    call z z' (ray r s' t) ≤
      algebraMap ℝ _ (1 - (t:ℝ)) * call x x' r +
      algebraMap ℝ _ (t:ℝ) * call y y' s' := by
  obtain ⟨F, fx, fy, fz⟩ := h
  obtain ⟨F', fx', fy', fz'⟩ := h'
  erw [g.frozen_call fz fz', g.frozen_call fx fx', g.frozen_call fy fy',
    ← trim_const_mul, ← trim_const_mul, ← trim_add]
  refine trim_mono (.of_forall fun j => ?_)
  simpa only [ray, mix, mul_zero, zero_add, sub_zero, sub_self, one_mul, zero_mul, add_zero]
    using (F j.1).ice_tile (F' j.1) (0,0) (r,s') g.tight g.conic (s.side j.1) t.property

omit [Sound] in
lemma const_patch {T : Type} (x : Tile T) : ∃ p : Patch T, ∀ r, p.tile r = x := by
  obtain ⟨⟨⟨port,net⟩,mat,hs⟩,a⟩ := x
  let f : ℝ → Legs := fun r => (r,r)
  refine ⟨⟨port,net.map f,mat,hs,f a⟩, fun r => ?_⟩
  have hm (y) : mix r (f y) = y := by unfold mix f; dsimp; ring
  have hi : mix r ∘ f = id := funext hm
  simp only [Patch.tile, hm]
  congr 3
  rw [← Layout.map_comp, hi, Layout.map_id]

lemma painted_const {f : ∀ i, Tile (X i)} {x : g.Pad X}
    (h : g.Frozen f x) (t : I) : g.Painted t x x x := by
  choose F hf using fun i => const_patch (f i)
  refine ⟨F, ?_⟩
  simpa only [hf] using And.intro h (And.intro h h)

lemma Painted.left {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t x x x :=
  g.painted_const h.choose_spec.1 _

lemma Painted.right {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t y y y :=
  g.painted_const h.choose_spec.2.1 _
end ColdLimit
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

section

/-!
# Mask segments are chords
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor.Flat Tensor ShiftedLattice
open scoped unitInterval

namespace ColdLimit
variable {ι : Type} {v : Profile} {s : Season ι}
variable {X : ThermalReg s.thermalScale} [Sound] {g : ColdLimit v}

def Clock {U : Ultrafilter ι} (t : I) (f g : ℝ → RealGerm U) : Prop :=
  ∀ r, f (t * r) ≤ algebraMap ℝ _ (t:ℝ) * g r

theorem Painted.left_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock t (call x z) (call x y) ∧ Clock t (call z x) (call y x) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call (h.left g) h 0 r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call h (h.left g) 0 r

theorem Painted.right_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock (σ t) (call y z) (call y x) ∧ Clock (σ t) (call z y) (call x y) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call (h.right g) h r 0
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call h (h.right g) r 0

lemma Clock.thin {t : I} {x y x' y' : g.Pad X}
    (h : Clock t (call x' y') (call x y)) (k : Thin x y) :
    Thin x' y' := by
  obtain ⟨f, hf, hk⟩ := k
  refine ⟨f, hf, fun r hr => (call_anti x' y' (mul_le_of_le_one_left hr t.2.2)).trans
    ((h r).trans ((mul_le_of_le_one_left (call_nonneg x y r) ?_).trans (hk r hr)))⟩
  rw [← map_one (algebraMap ℝ _)]
  exact HeightGroup.strictMono_liftH.monotone t.2.2

theorem Painted.same {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) (k : Same x y) : Same x z :=
  ⟨h.left_clock.1.thin k.1, h.left_clock.2.thin k.2⟩

abbrev Room (g : ColdLimit v) (X : ThermalReg s.thermalScale) :=
  Presentation.Space (g.model s).W ((g.model s).post X)

lemma Clock.lower {t : I} {x y x' y' : g.Room X}
    (h : Clock t (call x'.val y'.val) (call x.val y.val)) (r : ℝ) :
    call x' y' (t * r) ≤ t * call x y r := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).le_iff_le.mp
  rw [Component.liftH_call]
  change _ ≤ algebraMap ℝ _ _
  rw [map_mul, show algebraMap ℝ _ (call x y r) = _ from Component.liftH_call x y r]
  exact h r

lemma dist_clock {t : I} {x y z : g.Room X}
    (h : Clock t (call x.val z.val) (call x.val y.val) ∧
      Clock t (call z.val x.val) (call y.val x.val)) :
    dist z x ≤ t * dist x y := by
  by_cases ht : (t:ℝ) = 0
  · have h₁ := h.1.lower 0
    have h₂ := h.2.lower 0
    rw [ht, zero_mul, zero_mul, call_zero] at h₁ h₂
    have he : z = x := le_antisymm (gap_eq_zero.mp (h₁.antisymm (gap_nonneg ..)))
      (gap_eq_zero.mp (h₂.antisymm (gap_nonneg ..)))
    simp [he, ht]
  rw [← CAT.dist_chord_left]
  apply dist_le_of_call <;> intro r <;> rw [← mul_div_cancel₀ r ht]
  · rw [call_from_chord]
    exact h.2.lower _
  · rw [call_to_chord]
    exact h.1.lower _

theorem chord_painted {t : I} {x y z : g.Room X}
    (h : g.Painted t x.val y.val z.val) : CAT.chord x y t = z := by
  symm
  apply CAT.eq_chord (dist_clock h.left_clock)
  rw [dist_comm x y]
  exact dist_clock h.right_clock

/-! ## Applying paint -/

open Figure

def legs (e x y : ℝ) : Legs := (x*e,y*e)

omit [Sound] in
lemma mix_legs (e x y : ℝ) (t : I) :
    mix t (legs e x y) = ray x y t * e := by
  simp only [mix, legs, ray]; ring

omit [Sound] in
lemma legs_bound (e : ℝ) (he : 0 ≤ e) (x y : ℝ) {R : ℝ}
    (h : max |x| |y| ≤ R) : BoundedLegs (R*e) (legs e x y) := by
  simpa only [BoundedLegs, legs, abs_mul, abs_of_nonneg he,
    ← max_le_iff, ← max_mul_of_nonneg _ _ he]
    using mul_le_mul_of_nonneg_right h he

abbrev pane (g : ColdLimit v) (p : Figure s X) : g.Pad X := p.lat (g.model s)

lemma painted_path (f : I → g.Pad X) (F : ∀ i, Patch (X i))
    (h : ∀ t : I, g.Frozen (fun i => (F i).tile (t:ℝ)) (f t))
    (t : I) : g.Painted t (f 0) (f 1) (f t) :=
  ⟨F, h 0, h 1, h t⟩

variable [HasInterchange]
variable (g)

lemma frozen_pane (p : Figure s X) (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (p.tile i)) :
    g.Frozen f (g.pane p) :=
  frosted_of_cover g _ p.gem f R h

variable [Frames] (hX : X.Warm) (c : ∀ i, Config (X i))

lemma painted_signed (a b a' b' : ℝ) (t : I) :
    g.Painted t
      (g.pane (signed hX c a b)) (g.pane (signed hX c a' b'))
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
  let R := max (max |a| |a'|) (max |b| |b'|)
  choose F hF using fun i =>
    g.paint.signed (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_left ..))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_right ..))
  have h : ∀ t : I, g.Frozen (fun i => (F i).tile t)
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
    intro t
    refine g.frozen_pane _ _ R (fun i => ?_)
    have he := hF i t t.property
    rw [mix_legs, mix_legs] at he
    exact he
  simpa [ray] using painted_path (fun t => g.pane (signed hX c (ray a a' t) (ray b b' t))) F h t

def Color (f : ∀ i, Tile ((X ◇ X) i)) (a b u w : ℝ) : Prop :=
  (u ≤ w → g.Frozen f (g.pane (west hX c a b u w))) ∧
  (w ≤ u → g.Frozen f (g.pane (east hX c a b u w)))

lemma color_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) :
    ∃ F : ∀ i, Patch ((X ◇ X) i), ∀ t : I, g.Color hX c (fun i => (F i).tile t)
      (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t) := by
  let R := max (max (max |a| |a'|) (max |b| |b'|)) (max (max |u| |u'|) (max |w| |w'|))
  choose F hF using fun i =>
    g.paint.across (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_of_le_left (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_of_le_left (le_max_right ..)))
      (legs_bound _ (s.eps_pos i).le u u' (le_max_of_le_right (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le w w' (le_max_of_le_right (le_max_right ..)))
      ⟨mul_le_mul_of_nonneg_right h (s.eps_pos i).le,
        mul_le_mul_of_nonneg_right h' (s.eps_pos i).le⟩
  refine ⟨F, fun t => ⟨fun h => g.frozen_pane _ _ R (fun i => ?_),
    fun h => g.frozen_pane _ _ R (fun i => ?_)⟩⟩
  all_goals
    have he := hF i t t.property
    rw [mix_legs, mix_legs, mix_legs, mix_legs] at he
  · exact he.1 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)
  · exact he.2 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

lemma painted_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) (t : I) :
    g.Painted t
      (g.pane (chart hX c a b u w)) (g.pane (chart hX c a' b' u' w'))
      (g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h' u w u' w'
  let f (t : I) := g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))
  have hf (t : I) : g.Frozen (fun i => (F i).tile t) (f t) := by
    unfold f chart
    split
    · next h => exact (hF t).1 h
    · next h => exact (hF t).2 (not_le.mp h).le
  simpa [f, ray] using painted_path f F hf t

lemma chart_tie {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    g.pane (west hX c a b u u) = g.pane (east hX c a b u u) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h u u u u
  have he := hF 0
  simp [ray] at he
  exact g.paint_uniq (he.1 le_rfl) (he.2 le_rfl)

lemma straight (hc : (g.model s).OK) : Straight (g.model s) where
  tie hX c _ _ h u := pt_eq _ hc (g.chart_tie hX c h u)
  chord_signed hX c a b a' b' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_signed ..
  chord_chart hX c _ _ _ _ h h' u w u' w' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_chart hX c h h' u w u' w' p

/-! ## Qualifying by painting -/

variable [HasCellAction]

abbrev InRoom (p : Figure s X) : Prop :=
  Same (origin _ _) (g.pane p)

/-- Qualification from wires. -/
def InWires (s : Season ι) (g : ColdLimit v) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ), g.InRoom (Figure.wire hX a)

variable (hw : InWires s g)
include hw

omit [HasCellAction] [HasInterchange] in
lemma in_diag (a : ℝ) : g.InRoom (signed hX c a a) := by
  change Same _ ((Series.signed c a a).lat _)
  rw [Series.lat_diag]
  exact hw hX a

lemma in_west {a b u : ℝ} (h : a < b) (hu : u = (a+b)/2) :
    g.InRoom (west hX c a b u u) := by
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hp := g.painted_chart hX c h.le h.le a b b a t
  have hd (x) : ray x x t = x := by unfold ray; ring
  have hm : ray a b t = u := by rw [hu]; unfold ray t; dsimp; ring
  have hn : ray b a t = u := by rw [hu]; unfold ray t; dsimp; ring
  rw [hd, hd, hm, hn, chart, ite_eq_left h.le, chart, ite_eq_right h.not_ge, chart, ite_eq_left le_rfl] at hp
  have h₀ : g.InRoom (west hX c a b a b) :=
    Series.same_prod (g.in_diag hX c hw a) (g.in_diag hX c hw b)
  have h₁ : g.InRoom (east hX c a b b a) := by
    change Same _ ((Series.relabel (west hX c a b a b).toSeries
      (Y := X ◇ X) (fun i => (c i).shear)).lat _)
    rw [Series.lat_relabel]
    exact same_gate h₀ _
  exact h₀.trans (hp.same (h₀.symm.trans h₁))

lemma in_signed_pair {a u : ℝ} (h : a < u) :
    g.InRoom (signed hX c a u) ∧ g.InRoom (signed hX c u a) := by
  let b := 2*u-a
  let p := signed hX c a u
  let q := signed hX c b u
  have hw₀ : g.InRoom (p.prod q) := g.in_west hX c hw (by dsimp [b]; linarith) (by dsimp [b]; ring)
  have hw₁ : g.InRoom ((p.wing c).prod q) := by
    change Same _ (((p.toSeries.wing c).prod q.toSeries).lat _)
    rw [Series.lat_wing_prod]
    exact same_gate hw₀ _
  have hs := (Series.same_prod_right (g.model s) p.toSeries (p.toSeries.wing c) q.toSeries).mp
    (hw₀.symm.trans hw₁)
  change Same (g.pane p) (((Series.signed c a u).wing c).lat _) at hs
  rw [Series.lat_wing_signed] at hs
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hs' := (g.painted_signed hX c a u u a t).same hs
  rw [show ray u a t = ray a u t by unfold ray t; dsimp; ring] at hs'
  have hk := (g.in_diag hX c hw _).trans hs'.symm
  exact ⟨hk, hk.trans hs⟩

theorem ok : (g.model s).OK where
  signed hX c a b := by
    rcases lt_trichotomy a b with h|rfl|h
    · exact (g.in_signed_pair hX c hw h).1
    · exact g.in_diag hX c hw a
    · exact (g.in_signed_pair hX c hw h).2
end ColdLimit
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# Closing the gauge

The cold qualification and geometry input on wires comes from
the ExteriorCost law. We identify the prices by an option-packed bin.
We collect the cold and warm statements into GaugeExistence.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ExteriorCost ShiftedLattice PeriodRelations.Score Tensor Tensor.Flat

namespace OBin

section
variable (X : Type) [Fintype X] [Nonempty X] (a b : ℝ)

@[implicit_reducible] def bin :
    Bin (Tile.wire X a).gen.portLayout (Tile.wire X b).gen.portLayout where
  dst := (PortLayout.atom a (Option X)).prod (.atom b (Option X))
  inL x := (some x, none)
  inR x := (none, some x)
  injL _ _ h := Option.some.inj (congrArg Prod.fst h)
  injR _ _ h := Option.some.inj (congrArg Prod.snd h)
  localL _ _ _ h := ⟨fun k => congrArg some (h k), fun _ => rfl⟩
  localR _ _ _ h := ⟨fun _ => rfl, fun k => congrArg some (h k)⟩
  y := b
  tag i := i.2.isSome
  tagAt _ _ h := congrArg Option.isSome (h.2 rfl)
  tagL _ := rfl
  tagR _ := rfl

lemma rad : (bin X a b).dst.rad ≤ max |a| |b| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_atom_le ..) (PortLayout.rad_atom_le ..))

lemma gen :
    ThermalPrice.vec ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).mat = switchTensor X := by
  classical
  funext ⟨x, i⟩
  let d := bin X a b
  change ((Tile.wire X a).gen.mat * probe d.inL + (Tile.wire X b).gen.mat * probe d.inR) x i = _
  erw [Gen.wire_mat, Matrix.one_mul, Matrix.one_mul, Matrix.add_apply,
    probe_apply, probe_apply, switchTensor]
  dsimp [d, bin]
  change Option X × Option X at i
  split
  · next hi =>
      have hn : ¬(none,some x) = i := fun h => by cases h.trans hi.symm
      erw [ite_eq_right hn, ite_eq_left (Or.inl hi.symm), add_zero]
  · next hi =>
      split
      · next hj => erw [ite_eq_left (Or.inr hj.symm), zero_add]
      · next hj => rw [ite_eq_right (fun h => h.elim (fun e => hi e.symm) (fun e => hj e.symm)), zero_add]

lemma layout (side : Side) (h : ℝ) :
    ((bin X a b).gen (Tile.wire X a) (Tile.wire X b)).portLayout.scene (side.hub h) X =
    switchLayout X side h a b := by
  change (Layout.atom _ _).prod (((PortLayout.atom a _).prod (.atom b _)).bank) = _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  rfl

lemma score (r : ℝ) :
    (fun z => (bin X a b).score (Tile.wire X a) (Tile.wire X b) r z.2) =
    @switchScore X r := by
  funext z
  change (bif z.2.2.isSome then 0 + -r else 0) = _
  simp [switchScore]

theorem tower {v : Profile} (hv : v.Tight) (side : Side) (r : ℝ) :
    Tendsto (fun h => switchCost v X side h a b r - h * Real.log (Fintype.card X))
      atTop (𝓝 ((bin X a b).ice (Tile.wire X a) (Tile.wire X b) r v side)) := by
  refine (Gen.tendsto_coldVolume _ hv ((bin X a b).isScore _ _ r) side).congr (fun h => ?_)
  rw [switchCost, layout, gen, ← score X a b]
  rfl

end

end OBin

variable {ι : Type}

lemma tendsto_outer {f : ι × ℝ → ℝ} {l : Filter ι} {z : ℝ} {g : ι → ℝ}
    (h : Tendsto f (l.curry atTop) (𝓝 z))
    (hg : ∀ i, Tendsto (fun t => f (i,t)) atTop (𝓝 (g i))) :
    Tendsto g l (𝓝 z) := by
  intro s hs
  obtain ⟨t, ht, hc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have he : ∀ᶠ i in l, ∀ᶠ x in atTop, f (i,x) ∈ t := h.eventually ht
  exact he.mono fun i hi => hts (hc.mem_of_tendsto (hg i) hi)

namespace ColdLimit
variable {v : Profile} {s : Season ι}

def optionBoard (X : ThermalReg s.thermalScale) (a b : ℝ) :
    Board (Series.wire X a) (Series.wire X b) where
  bin i := OBin.bin (X i) (a * s.eps i) (b * s.eps i)
  rad := by
    refine (s.mild_const (max |a| |b|)).of_le (fun i => (div_le_iff₀ (s.eps_pos i)).mpr ?_)
    exact (OBin.rad ..).trans (by
      rw [abs_mul, abs_mul, abs_of_pos (s.eps_pos i), max_mul_of_nonneg _ _ (s.eps_pos i).le])

variable {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v) (h : SwitchLimit)
include h

include g in
lemma option_lim (hX : X.Warm) (a b r : ℝ) :
    Tendsto ((optionBoard X a b).ice v r) s.U
      (𝓝 (gaussianCall ((b - a)*Real.sqrt X.rate) r)) := by
  apply tendsto_outer (f := fun p => switchCost v (X p.1) (s.side p.1) p.2
    (s.eps p.1 * a) (s.eps p.1 * b) r - p.2 * Real.log (Fintype.card (X p.1)))
  · have he := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.east r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    have hw := h (v := fun _ => v) (fun _ => g.tight) (fun _ => g.conic) X Side.west r
      (.of_forall s.eps_pos) s.eps_zero hX.hasRate
      (tendsto_const_nhds (x := a)) (tendsto_const_nhds (x := b))
    intro t ht
    refine ((he.eventually ht).and (hw.eventually ht)).mono (fun p k => ?_)
    dsimp
    cases s.side p.1
    · exact k.1
    · exact k.2
  · intro i
    dsimp
    rw [mul_comm _ a, mul_comm _ b]
    exact OBin.tower (X i) _ _ g.tight _ _

variable [Sound] [Frames]

lemma call_wire (hX : X.Warm) (a b r : ℝ) :
    call (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) r =
      liftH (gaussianCall ((b - a)*Real.sqrt X.rate) r) :=
  ((optionBoard X a b).call_ice g
    ((Figure.wire hX a).uniform_zeroVolume g) ((Figure.wire hX b).uniform_zeroVolume g) r).trans
    ((g.tends_trim s).mpr (g.option_lim h hX a b r))

lemma thin_wire (hX : X.Warm) (a b : ℝ) :
    Thin (g.pane (Figure.wire hX a)) (g.pane (Figure.wire hX b)) :=
  ⟨_, integrableOn_gaussianCall _, fun _ _ => (g.call_wire h hX a b _).le⟩

lemma in_wires : InWires s g := by
  intro X hX a
  unfold InRoom
  rw [← Series.lat_wire_zero]
  exact ⟨g.thin_wire h hX 0 a, g.thin_wire h hX a 0⟩

open MeasureTheory

lemma wmetric (hc : (g.model s).OK) : WireMetric (g.model s) := by
  intro X hX a b
  have hw (a b r : ℝ) :
      call ((Figure.wire hX a).pt (g.model s)) ((Figure.wire hX b).pt (g.model s)) r =
      gaussianCall ((b-a)*Real.sqrt X.rate) r :=
    (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).injective
      ((Figure.lift_call _ hc _ _ _).trans (g.call_wire h hX a b r))
  rw [Priced.dist_sq]
  simp_rw [hw]
  rw [integral_add (integrableOn_gaussianCall _).integrable (integrableOn_gaussianCall _).integrable,
    integral_gaussianCall, integral_gaussianCall, mul_pow, mul_pow, Real.sq_sqrt hX.hasRate.nonneg]
  ring

end ColdLimit

/-- Assemble through the gauge input to width selection. -/
theorem GaugeExistence.of_estimates [HasInterchange] [MetricLaw] [Agreement] (h : ExteriorCost.SwitchLimit) :
    GaugeExistence := by
  intro _ _ _ v hv hc hs
  obtain ⟨μ,hμ⟩ := hs
  obtain ⟨snow⟩ := PeriodRelations.Score.ColdLimit.nonempty hv hμ
  let g : ColdLimit v := ⟨snow,hv,hc,paint hv hc⟩
  have hok {ι} (s : Season ι) : (g.model s).OK := g.ok (g.in_wires h)
  have hr {ι} (s : Season ι) : Ridge (g.model s) := by
    let := (hok s).basic _
    exact MetricLaw.cold (g.straight (hok s)) (g.wmetric h (hok s))
  exact ⟨⟨gaugeOfTwin hv hc (fun s => g.twin (hok s) (hr s))⟩,
    fun s a => g.warm_ok (hok s) a⟩
