/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Microstates/Tightness.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.Digits
public import Azurite.Theory.Schanuel.Schanuel.CAT.PointedLimit
public import Mathlib.Topology.ContinuousMap.Compact
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws

set_option linter.all false -- as in the upstream build

section

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

structure Microstates where
  A : StateSpace
  lo : ℝ
  hi : ℝ
  ok : lo ≤ hi

namespace Microstates

/-- Pad register: `ι` complex wires, digits numbered `[-n,n)`. -/
abbrev Board (n : ℕ) (ι : Type) := ComplexDigits (n+n) ι

abbrev u : Ultrafilter ℕ := Filter.hyperfilter ℕ
abbrev filt : Filter ℕ := u

theorem filt_le : filt ≤ atTop := Nat.hyperfilter_le_atTop

theorem eventually_large (k : ℕ) : ∀ᶠ n in filt, k ≤ n :=
  (eventually_ge_atTop k).filter_mono filt_le

/-- Insert low `[-n,-t)` digits. The part not translated is *not*
immune from carries when this is added! -/
def tiny (n t : ℕ) (ι : Type) (x : ComplexDigits (n-t) ι) : Board n ι := fun i =>
  ((x i).1.place 0 (n+n), (x i).2.place 0 (n+n))

/-- Extract high `[t,n)` digits. -/
def coarse (n t : ℕ) (ι : Type) (x : Board n ι) : ComplexDigits (n-t) ι :=
  ComplexDigits.cut (n+t) (n-t) x

variable (d : Microstates)

/-- Cold anchor. -/
abbrev cold (X : Type) [Alphabet X] : d.A X := d.A.anchor X d.lo
/-- Hot anchor. -/
abbrev hot (X : Type) [Alphabet X] : d.A X := d.A.anchor X d.hi

variable {a b c n p q r : ℕ} {ι : Type}

/-- Join two digit bands, low first. -/
def splice (h : n = a+b) (x : d.A (ComplexDigits a ι)) (y : d.A (ComplexDigits b ι)) : d.A (ComplexDigits n ι) :=
  run (ComplexDigits.chart a b h ι).symm (x ⊠ y)

variable [Finite ι]

lemma splice_anchor (h : n = a+b) (t : ℝ) :
    d.splice h (d.A.anchor (ComplexDigits a ι) t) (d.A.anchor (ComplexDigits b ι) t) = d.A.anchor _ t := by
  rw [splice, ← d.A.anchor_prod, d.A.run_anchor]

/-- Extend a register below with `p` cold bits and above with `q` hot bits. -/
def extendDigits (p q : ℕ) (h : n = p+r+q) (x : d.A (ComplexDigits r ι)) : d.A (ComplexDigits n ι) :=
  d.splice h (d.splice rfl (d.cold (ComplexDigits p ι)) x) (d.hot (ComplexDigits q ι))

lemma dist_extendDigits (h : n = p+r+q) (x y : d.A (ComplexDigits r ι)) :
    dist (d.extendDigits p q h x) (d.extendDigits p q h y) = dist x y := by
  simp [extendDigits, splice]

/-- Step state: negative digits cold, nonnegative hot. -/
def step (ι : Type) [Finite ι] (n : ℕ) : d.A (Board n ι) :=
  d.splice rfl (d.cold (ComplexDigits n ι)) (d.hot (ComplexDigits n ι))

abbrev Series (ι : Type) := ∀ n : ℕ, d.A (Board n ι)

/-- Ambient pointed ultralimit. -/
abbrev Ambient (ι : Type) [Finite ι] := UL u (d.step ι)

/-- Grow a board to arbitrary larger radii, using a junk value at smaller radii. -/
def grow (x : d.A (Board r ι)) : d.Series ι := fun n =>
  if h : r ≤ n then d.extendDigits (n-r) (n-r) (by omega) x else d.step ι n

lemma grow_eq (h : r ≤ n) (x : d.A (Board r ι)) :
    d.grow x n = d.extendDigits (n-r) (n-r) (by omega) x := dite_eq_left h

lemma dist_grow (h : r ≤ n) (x y : d.A (Board r ι)) :
    dist (d.grow x n) (d.grow y n) = dist x y := by
  rw [grow_eq _ h, grow_eq _ h, dist_extendDigits]

section
variable (hp : p = a+b) (h : n = p+c) (hq : q = b+c)
include hp h hq

omit [Finite ι] in
lemma jam_assoc (x : ComplexDigits a ι) (y : ComplexDigits b ι) (z : ComplexDigits c ι) :
    (ComplexDigits.chart p c h ι).symm ((ComplexDigits.chart a b hp ι).symm (x, y), z) =
      (ComplexDigits.chart a q (by omega) ι).symm (x, (ComplexDigits.chart b c hq ι).symm (y, z)) := by
  have H (x : Bits a) (y : Bits b) (z : Bits c) :
      (Bits.chart p c h).symm ((Bits.chart a b hp).symm (x,y), z) =
        (Bits.chart a q (by omega)).symm (x, (Bits.chart b c hq).symm (y,z)) := by
    apply ZMod.val_injective
    simp only [Bits.chart_symm_val, add_assoc, mul_add, ← mul_assoc, ← pow_add, ← hp]
  exact funext fun i =>
    Prod.ext (H (x i).1 (y i).1 (z i).1) (H (x i).2 (y i).2 (z i).2)

omit [Finite ι] in
lemma splice_assoc (x : d.A (ComplexDigits a ι)) (y : d.A (ComplexDigits b ι)) (z : d.A (ComplexDigits c ι)) :
    d.splice h (d.splice hp x y) z =
      d.splice (by omega) x (d.splice hq y z) := by
  have hg : (((ComplexDigits.chart a b hp ι).symm ⨷ idG) ⨟ (ComplexDigits.chart p c h ι).symm :
      (ComplexDigits a ι ◇ ComplexDigits b ι) ◇ ComplexDigits c ι ⇝ ComplexDigits n ι) =
      assocG ⨟ (idG ⨷ (ComplexDigits.chart b c hq ι).symm) ⨟ (ComplexDigits.chart a q (by omega) ι).symm :=
    Equiv.ext fun xyz => jam_assoc hp h hq xyz.1.1 xyz.1.2 xyz.2
  have hz := congrArg (run · ((x ⊠ y) ⊠ z)) hg
  rw [run_seq, run_seq, run_assoc, run_seq, run_par, run_par, run_id, run_id] at hz
  exact hz
end

lemma grow_step (h : r ≤ n) :
    d.grow (d.step ι r) n = d.step ι n := by
  rw [grow_eq _ h, extendDigits, step,
    ← splice_assoc d (p := n) (by omega) (by omega),
    splice_assoc d (q := n) _ _ (by omega)]
  rw [splice_anchor, splice_anchor]
  rfl

lemma grow_near (x : d.A (Board r ι)) : UL.Near u (d.grow x) (d.step ι) := by
  refine ⟨dist x (d.step ι r), (eventually_large r).mono fun n h => ?_⟩
  exact ((congrArg _ (d.grow_step (ι := ι) h).symm).trans (d.dist_grow h ..)).le

/-- Isometric embedding of states on a fixed finite band into the ambient UL.
Not required to take values in the pad! Used for comparing states and programs
between macro (finite radius) and micro (pad), without accumulation of metric
errors per operation. -/
def embed (x : d.A (Board r ι)) : d.Ambient ι := (d.grow_near x).pt

lemma lim_embed (x : d.A (Board r ι)) :
    UL.Lim (d.grow x) (d.embed x) := (d.grow_near x).lim_pt

lemma dist_embed (x y : d.A (Board r ι)) :
    dist (d.embed x) (d.embed y) = dist x y :=
  tendsto_nhds_unique ((d.lim_embed x).dist (d.lim_embed y))
    (tendsto_const_nhds.congr' ((eventually_large r).mono fun _ h => (d.dist_grow h ..).symm))

lemma isometry_embed : Isometry (d.embed (r := r) (ι := ι)) :=
  Isometry.of_dist_eq d.dist_embed

lemma grow_half (h : r ≤ n) (x : d.A (ComplexDigits r ι)) :
    d.grow (r := r) (d.splice rfl x (d.hot _)) n =
    d.extendDigits (n-r) n (by omega) x := by
  rw [grow_eq _ h, extendDigits,
    ← splice_assoc d (p := (n-r)+r) (by rfl) (by omega),
    splice_assoc d (q := n) _ _ (by omega), splice_anchor]
  rfl
end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
end

end

/-!
# Tight states

These ultralimit points admit eventually capped representatives with
vanishing displacement in both tail tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

/-- Radii through which to look for leakage. -/
def Probe (t : ℕ → ℕ) : Prop :=
  Tendsto t filt atTop ∧ ∀ n, t n ≤ n

variable (d : Microstates) {n : ℕ} {ι : Type} [Finite ι]

def lowTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (tiny n t ι) (d.cold _) x

def highTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (coarse n t ι) x (d.hot _)

abbrev Capped {X : Type} [AddCommGroup X] : d.A X → Prop :=
  Caps d.lo d.hi

structure Tight (f : d.Series ι) : Prop where
  low {t} (ht : Probe t) : Tendsto (fun n => d.lowTest (t n) (f n)) filt (𝓝 0)
  high {t} (ht : Probe t) : Tendsto (fun n => d.highTest (t n) (f n)) filt (𝓝 0)

structure Fine (f : d.Series ι) : Prop where
  near : UL.Near u f (d.step ι)
  caps : ∀ᶠ n in filt, d.Capped (f n)
  tight : d.Tight f

def tightSet (ι : Type) [Finite ι] : Set (d.Ambient ι) :=
  {x | ∃ f, UL.Lim f x ∧ d.Fine f}

def Pad (ι : Type) [Finite ι] := ↥(d.tightSet ι)

instance : MetricSpace (d.Pad ι) := inferInstanceAs (MetricSpace ↥(d.tightSet ι))

variable {d}

namespace Pad

def val (x : d.Pad ι) : d.Ambient ι := x.1

lemma isometry_val : Isometry (val (d := d) (ι := ι)) :=
  isometry_subtype_coe

@[ext]
lemma ext {x y : d.Pad ι} (h : x.val = y.val) : x = y := isometry_val.injective h

@[simp] lemma dist_val (x y : d.Pad ι) : dist x.val y.val = dist x y := rfl

@[fun_prop] lemma continuous_val : Continuous (val (d := d) (ι := ι)) :=
  isometry_val.continuous

end Pad

/-- Representation in the ambient UL only (doesn't require `Fine`).
Implemented in terms of `UL.Lim`; methods such as `.eq_iff`, `.congr`,
`.congr_dist`, `.dist` also work here. -/
abbrev Realizes (f : d.Series ι) (x : d.Pad ι) : Prop :=
  UL.Lim f x.val

lemma Realizes.unique {f : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes f y) : x = y :=
  Pad.ext (UL.Lim.unique hx hy)

lemma Realizes.dist {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 (dist x y)) :=
  UL.Lim.dist hx hy

lemma Realizes.eq_iff {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    x = y ↔ Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 0) :=
  Pad.isometry_val.injective.eq_iff.symm.trans (UL.Lim.eq_iff hx hy)

def Fine.pad {f : d.Series ι} (hf : d.Fine f) : d.Pad ι :=
  ⟨hf.near.pt, f, hf.near.lim_pt, hf⟩

lemma Fine.realizes {f : d.Series ι} (hf : d.Fine f) : Realizes f hf.pad := hf.near.lim_pt

namespace Pad

lemma exists_realizes (x : d.Pad ι) : ∃ f, Realizes f x ∧ d.Fine f := x.2

def rep (x : d.Pad ι) : d.Series ι := x.exists_realizes.choose

lemma realizes (x : d.Pad ι) : Realizes x.rep x := x.exists_realizes.choose_spec.1

lemma fine (x : d.Pad ι) : d.Fine x.rep := x.exists_realizes.choose_spec.2

end Pad

/-- Assembly interface: nonemptiness, even near each embedded capped state.
We include the nonempty corollary explicitly. -/
class Ready : Prop where
  nonempty_pad (d : Microstates) (ι : Type) [Finite ι] : Nonempty (d.Pad ι)
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Microstates) {ι : Type} [Finite ι] {n}
    (x : d.A (Board n ι)), d.Capped x →
    ∃ y : d.Pad ι, dist (d.embed x) y.val ≤ C * (d.hi - d.lo) * √(Nat.card ι)

attribute [instance] Ready.nonempty_pad

variable (d)

lemma lowTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.lowTest t x := dist_nonneg

lemma highTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.highTest t x := dist_nonneg

lemma lowTest_le (t) (x y : d.A (Board n ι)) :
    d.lowTest t x ≤ d.lowTest t y + 2 * dist x y := by
  unfold lowTest displacement
  refine (dist_triangle4 _ (run (shear (tiny n t ι)) (d.cold _ ⊠ y)) (d.cold _ ⊠ y) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, dist_comm y x]
  exact le_of_eq (by ring)

lemma highTest_le (t) (x y : d.A (Board n ι)) :
    d.highTest t x ≤ d.highTest t y + 2 * dist x y := by
  unfold highTest displacement
  refine (dist_triangle4 _ (run (shear (coarse n t ι)) (y ⊠ d.hot _)) (y ⊠ d.hot _) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm y x]
  exact le_of_eq (by ring)

variable {d}

lemma Tight.congr_dist {f g : d.Series ι} (hf : d.Tight f)
    (h : Tendsto (fun n => dist (g n) (f n)) filt (𝓝 0)) : d.Tight g where
  low {_} ht := squeeze_zero (fun _ => lowTest_nonneg ..)
    (fun n => lowTest_le d _ _ (f n))
    (by simpa using (hf.low ht).add (h.const_mul 2))
  high {_} ht := squeeze_zero (fun _ => highTest_nonneg ..)
    (fun n => highTest_le d _ _ (f n))
    (by simpa using (hf.high ht).add (h.const_mul 2))

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
