/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Interpolation/Configuration.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Estimate
import Azurite.Theory.Schanuel.Schanuel.Growth.ContinuousRepresentatives
import Azurite.Theory.Schanuel.Schanuel.StateSpace.Disk
public import Azurite.Theory.Schanuel.Schanuel.Register.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.RoundingLaws
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Pairing

set_option linter.all false -- as in the upstream build

section

/-!
# A matching penalty

Take the infimum of φ(w) + d(x,a(w)) + d(y,b(w)) over witnesses w. Continuous selection of
approximate witnesses on loops transfers the submean inequality to this infimum.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory
open scoped unitInterval

structure Hull (W : Type*) [TopologicalSpace W] where
  mix : W → W → I → W
  zero : ∀ a b, mix a b 0 = a
  one : ∀ a b, mix a b 1 = b
  cont : Continuous (fun p : W × W × I => mix p.1 p.2.1 p.2.2)
  center : C(Circle, W) → W

namespace Hull

variable {W V : Type*} [TopologicalSpace W] [TopologicalSpace V]
variable {X Y : Type*} [MetricSpace X] [Space X] [WSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y]
variable (H : Hull W) (G : Hull V)

structure Plot (a : W → X) : Prop where
  continuous : Continuous a
  map (p q t) : a (H.mix p q t) = chord (a p) (a q) t
  halo (u : C(Circle, W)) : OrbitDisk (fun z => a (u z)) (a (H.center u))

structure Meter (φ : W → ℝ) : Prop where
  nonneg (p) : 0 ≤ φ p
  continuous : Continuous φ
  convex (p q t) : φ (H.mix p q t) ≤ (1 - t : ℝ) * φ p + t * φ q
  submean (u : C(Circle, W)) :
    φ (H.center u) ≤ ∫ z, φ (u z) ∂circleMeasure

def prod : Hull (W × V) where
  mix p q t := (H.mix p.1 q.1 t,G.mix p.2 q.2 t)
  zero _ _ := Prod.ext (H.zero ..) (G.zero ..)
  one _ _ := Prod.ext (H.one ..) (G.one ..)
  cont :=
    (H.cont.comp (continuous_fst.fst.prodMk
      (continuous_snd.fst.fst.prodMk continuous_snd.snd))).prodMk
    (G.cont.comp (continuous_fst.snd.prodMk
      (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  center u := (H.center ⟨_, u.continuous.fst⟩, G.center ⟨_, u.continuous.snd⟩)

theorem Plot.fst {H : Hull W} {a} (ha : H.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.1) :=
  ⟨ha.continuous.comp continuous_fst,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.fst⟩⟩

theorem Plot.snd {G : Hull V} {a} (ha : G.Plot (X := X) a) :
    (H.prod G).Plot (fun p => a p.2) :=
  ⟨ha.continuous.comp continuous_snd,
    fun _ _ _ => ha.map .., fun u => ha.halo ⟨_, u.continuous.snd⟩⟩

theorem plot_const (x : X) : H.Plot (fun _ => x) :=
  ⟨continuous_const, fun _ _ _ => (chord_same ..).symm,
    fun _ => ⟨continuous_const,wCenter_const _⟩⟩

variable {H} {a : W → X} {b : W → Y} {φ ψ : W → ℝ}

theorem Plot.comp (ha : H.Plot a) {f : X → Y} (hi : Isometry f) (hw : WMap f) :
    H.Plot (fun w => f (a w)) :=
  ⟨hw.continuous.comp ha.continuous, fun _ _ _ => by rw [ha.map, hi.map_chord],
   fun u => (ha.halo u).map hw⟩

theorem Meter.add (hp : H.Meter φ) (hq : H.Meter ψ) :
    H.Meter (fun w => φ w + ψ w) where
  nonneg w := add_nonneg (hp.nonneg w) (hq.nonneg w)
  continuous := hp.continuous.add hq.continuous
  convex p q t := by linarith [hp.convex p q t,hq.convex p q t]
  submean u := by
    rw [integral_add]
    · exact add_le_add (hp.submean u) (hq.submean u)
    · exact loop_integrable (hp.continuous.comp u.continuous)
    · exact loop_integrable (hq.continuous.comp u.continuous)

theorem Meter.smul (hp : H.Meter φ) {r : ℝ} (hr : 0 ≤ r) :
    H.Meter (fun w => r * φ w) where
  nonneg w := mul_nonneg hr (hp.nonneg w)
  continuous := hp.continuous.const_mul _
  convex p q t := by linear_combination r * hp.convex p q t
  submean u := by rw [integral_const_mul]; gcongr; exact hp.submean u

section
variable (φ a b)

/-- Matching price. Data: witness charge, witness images. -/
def price (x : X) (y : Y) : ℝ :=
  ⨅ w, φ w + dist x (a w) + dist y (b w)

end

variable (hp : H.Meter φ)

include hp in
omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem Meter.price_le (w : W) (x : X) (y : Y) :
    price a b φ x y ≤ φ w + dist x (a w) + dist y (b w) := by
  apply ciInf_le _ w
  use 0
  rintro _ ⟨p,rfl⟩
  have := hp.nonneg p
  positivity

variable [Nonempty W]

omit [TopologicalSpace W] [Space X] [WSpace X] [Space Y] [WSpace Y] in
theorem price_approx (a : W → X) (b : W → Y) (φ : W → ℝ) (x : X) (y : Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ w, φ w + dist x (a w) + dist y (b w) < price a b φ x y + ε :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right (price a b φ x y) he)

include hp

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.lip (x : X) (y : Y) (x' : X) (y' : Y) :
    price a b φ x y ≤ price a b φ x' y' + dist x x' + dist y y' := by
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_ciInf (fun w => ?_)
  linarith [hp.price_le (a:=a) (b:=b) w x y, dist_triangle x x' (a w), dist_triangle y y' (b w)]

omit [Space X] [WSpace X] [Space Y] [WSpace Y] in
private theorem Meter.pc : Continuous (Function.uncurry (price a b φ)) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨x',y'⟩
  simp only [Function.uncurry_apply_pair, Real.dist_eq, NNReal.coe_ofNat, Prod.dist_eq]
  rw [abs_le]
  constructor <;>
    linarith [hp.lip (a:=a) (b:=b) x y x' y', hp.lip (a:=a) (b:=b) x' y' x y,
      dist_comm x x', dist_comm y y', le_max_left (dist x x') (dist y y'),
      le_max_right (dist x x') (dist y y')]

private theorem Meter.select (ha : H.Plot a) (hb : H.Plot b)
    {f : Circle → X} {g : Circle → Y}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ u : C(Circle, W), ∀ z,
      φ (u z) + dist (f z) (a (u z)) + dist (g z) (b (u z)) ≤ price a b φ (f z) (g z) + ε := by
  let S (z : Circle) (w : W) :=
    φ w + dist (f z) (a w) + dist (g z) (b w) ≤ price a b φ (f z) (g z) + ε
  obtain ⟨u,cu,h⟩ : ∃ u : Circle → W, Continuous u ∧ ∀ z, S z (u z) := by
    apply Growth.mix_select H.mix H.zero H.one H.cont
    · intro z p q sp sq t
      unfold S at *
      rw [ha.map,hb.map]
      have d1 := dist_chord_le (f z) (f z) (a p) (a q) t
      have d2 := dist_chord_le (g z) (g z) (b p) (b q) t
      rw [chord_same] at d1 d2
      have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.property.2
      have ht0 := unitInterval.nonneg t
      linear_combination d1 + d2 + hp.convex p q t + (1 - (t:ℝ))*sp + (t:ℝ)*sq
    · intro z
      obtain ⟨w,hw⟩ := price_approx a b φ (f z) (g z) he
      refine ⟨fun _ => w,continuous_const,?_⟩
      have o : IsOpen {t | φ w + dist (f t) (a w) + dist (g t) (b w) <
          price a b φ (f t) (g t) + ε} :=
        isOpen_lt (by fun_prop) ((hp.pc.comp (hf.prodMk hg)).add continuous_const)
      filter_upwards [o.mem_nhds hw] with t ht
      exact le_of_lt ht
  exact ⟨⟨u,cu⟩,h⟩

theorem Meter.penalty (ha : H.Plot a) (hb : H.Plot b) : Penalty (price a b φ) where
  nonneg x y := le_ciInf (fun w => by have := hp.nonneg w; positivity)
  lip := hp.lip
  continuous := hp.pc
  submean {x y f g} hf hg := by
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨u,hu⟩ := hp.select ha hb hf.continuous hg.continuous he
    refine (hp.price_le (H.center u) x y).trans ?_
    refine le_trans (add_le_add
      (add_le_add (hp.submean u) (hf.dist_le (ha.halo u))) (hg.dist_le (hb.halo u))) ?_
    have i := loop_integrable (hp.continuous.comp u.continuous)
    have ia := loop_integrable (hf.continuous.dist (ha.halo u).continuous)
    have ib := loop_integrable (hg.continuous.dist (hb.halo u).continuous)
    have ip : Integrable (fun z => price a b φ (f z) (g z)) circleMeasure :=
      loop_integrable (hp.pc.comp (hf.continuous.prodMk hg.continuous))
    have h := integral_mono ((i.add ia).add ib) (ip.add (integrable_const ε)) hu
    rw [integral_add' (i.add ia) ib, integral_add' i ia, integral_add' ip,
      integral_const, probReal_univ, one_smul] at h
    · exact h
    · exact integrable_const _

end Hull

theorem Penalty.comp {X Y X' Y' : Type*} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]
    [MetricSpace X'] [MetricSpace Y'] [WSpace X'] [WSpace Y']
    {P : X → Y → ℝ} (h : Penalty P)
    {a : X' → X} {b : Y' → Y}
    (ha : WMap a) (hb : WMap b) (ia : Isometry a) (ib : Isometry b) :
    Penalty (fun x y => P (a x) (b y)) where
  nonneg _ _ := h.nonneg ..
  lip _ _ _ _ := (h.lip ..).trans (by rw [ia.dist_eq, ib.dist_eq])
  continuous := h.continuous.comp
    ((ha.continuous.comp continuous_fst).prodMk (hb.continuous.comp continuous_snd))
  submean hu hv := h.submean (hu.map ha) (hv.map hb)

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end

end

section

/-!
# Order and length constraints

Shear defects and length discrepancies measure the error in a prescribed constraint. The
resulting penalty satisfies a submean inequality.
-/

public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open CAT MeasureTheory Growth

namespace Hull.Plot

variable {A : StateSpace} {X Y : Type} {W : Type*} [TopologicalSpace W]
    {H : Hull W} {a : W → A X} {b : W → A Y}

theorem defect [StateSpace.Facts] [AddCommGroup Y] (ha : H.Plot a) (hb : H.Plot b)
    (f : X → Y) :
    H.Meter (fun w => StateSpace.defect f (a w) (b w)) where
  nonneg _ := StateSpace.defect_nonneg ..
  continuous := ((StateSpace.continuous_defect f).comp (ha.continuous.prodMk hb.continuous) :)
  convex p q t := by rw [ha.map, hb.map]; exact StateSpace.defect_chord ..
  submean u := by
    rw [← (ha.halo u).eqn, ← (hb.halo u).eqn]
    exact StateSpace.defect_wCenter ..

theorem length (ha : H.Plot a) (r : ℝ) :
    H.Meter (fun w => |A.length (a w) - r|) where
  nonneg _ := abs_nonneg _
  continuous := ((A.continuous_length.comp ha.continuous).sub continuous_const).abs
  convex p q t := by
    rw [ha.map, StateSpace.length_chord]
    have e (u v : ℝ) : (1 - t : ℝ) * u + t * v - r =
        (1 - t : ℝ) * (u - r) + t * (v - r) := by ring
    rw [e]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t.property.2),
      abs_of_nonneg t.property.1]
  submean u := by
    rw [← (ha.halo u).eqn, StateSpace.length_wCenter]
    refine le_trans ?_ abs_integral_le_integral_abs
    rw [integral_sub _ (integrable_const _), integral_const, probReal_univ, one_smul]
    · exact le_rfl
    · exact loop_integrable (A.continuous_length.comp (ha.halo u).continuous)

end Hull.Plot

open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {α : Type} [Finite α]

@[expose] section

abbrev SlotState (M : DigitScale ι) (α : Type) (i : ι) :=
  M.arena i (ComplexDigits (M.width i) α)

abbrev SlotRaw (M : DigitScale ι) (α : Type) :=
  StateFamily M.toScaledFamily fun i => ComplexDigits (M.width i) α

abbrev Cell (M : DigitScale ι) (α : Type) (i : ι) :=
  {x : SlotState M α i // StateSpace.Caps 0 1 x}

theorem cell_nonempty (i : ι) : Nonempty (Cell M α i) :=
  ⟨_, StateSpace.caps_anchor _ le_rfl zero_le_one⟩

def cell (M : DigitScale ι) (α : Type) (i : ι) : Hull (Cell M α i) where
  mix p q t := ⟨_,p.property.chord q.property t⟩
  zero _ _ := Subtype.ext (chord_zero ..)
  one _ _ := Subtype.ext (chord_one ..)
  cont := by fun_prop
  center u :=
    let v : C(Circle, SlotState M α i) := ⟨_,continuous_subtype_val.comp u.continuous⟩
    ⟨_, StateSpace.caps_wCenter v (fun _ => (u _).property)⟩

omit [Finite α] in
theorem plot_cell (i : ι) : (cell M α i).Plot Subtype.val :=
  ⟨continuous_subtype_val, fun _ _ _ => rfl,
    fun u => ⟨continuous_subtype_val.comp u.continuous,rfl⟩⟩

/-- Slot parameters. -/
structure Slot (M : DigitScale ι) (α : Type) [Finite α] where
  lo : FullRegister M α
  hi : FullRegister M α
  ref : FullRegister M α

namespace Slot

variable (S : Slot M α)

/-- Slot specification. -/
structure Fits (x : FullRegister M α) : Prop where
  band : LimitState.Band 0 1 x
  lower : S.lo ≤ x
  upper : x ≤ S.hi
  size : x.length = S.ref.length

/-- Cost for slot realization. -/
def charge (i : ι) (x : SlotState M α i) :=
  StateSpace.defect id x x + StateSpace.defect Neg.neg x x +
  StateSpace.D (S.lo.rep i) x + StateSpace.D x (S.hi.rep i) +
  |(M.arena i).length x - (M.arena i).length (S.ref.rep i)|

theorem charge_meter {W : Type*} [TopologicalSpace W] {H : Hull W} {i : ι}
    {a : W → SlotState M α i} (ha : H.Plot a) :
    H.Meter (fun w => S.charge i (a w)) :=
  ((((ha.defect ha id).add (ha.defect ha _)).add
    (ha.defect (H.plot_const _) _)).add
    ((H.plot_const _).defect ha _)).add (ha.length _)

theorem charge_nonneg (i : ι) (x : SlotState M α i) : 0 ≤ S.charge i x := by
  unfold charge StateSpace.D
  with_reducible repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateSpace.defect_nonneg ..

private theorem bill (a : SlotRaw M α) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔
      ((((a.D a = 0 ∧ a.defect (fun _ => Neg.neg) a = 0) ∧ S.lo.rep.D a = 0) ∧
        a.D S.hi.rep = 0) ∧ a.length = S.ref.length) := by
  simp only [charge, Scale.eval_add, Scale.eval_abs, Scale.eval_sub]
  change a.D a + a.defect (fun _ => Neg.neg) a + S.lo.rep.D a +
    a.D S.hi.rep + |a.length - S.ref.length| = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg,
    add_eq_zero_iff_of_nonneg, add_eq_zero_iff_of_nonneg, abs_eq_zero, sub_eq_zero]
  all_goals with_reducible
    repeat' first | apply add_nonneg | exact abs_nonneg _ | exact StateFamily.D_nonneg .. | exact StateFamily.defect_nonneg ..

theorem charge_iff {a : SlotRaw M α} (cap : a.Caps 0 1) :
    M.eval (fun i => S.charge i (a i)) = 0 ↔ ∃ x, a.Represents x ∧ S.Fits x := by
  rw [S.bill]
  constructor
  · rintro ⟨⟨⟨⟨self,neg⟩,l⟩,u⟩,size⟩
    have live : a.Admissible := ⟨⟨_,_,cap⟩,self,neg⟩
    have h := live.represents
    exact ⟨_,h,h.band cap,(S.lo.represents.le_iff h).mpr l,(h.le_iff S.hi.represents).mpr u,
      h.length_eq.symm.trans size⟩
  · rintro ⟨x,h,f⟩
    exact ⟨⟨⟨⟨h.live.self_id,h.live.self_neg⟩,(S.lo.represents.le_iff h).mp f.lower⟩,
      (h.le_iff S.hi.represents).mp f.upper⟩,h.length_eq.trans f.size⟩

end Slot

end
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end

end

/-!
# Interpolation with three constraints

Maps from a middle component to two outer components impose compatibility conditions. Penalties
satisfying the submean inequality detect the pairs arising from such a configuration.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth Register FullRegister Microstates MovingFlags CAT
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts]

/-- Three-slot setup. -/
structure Clip (M : DigitScale ι) (α β γ : Type) [Finite α] [Finite β] [Finite γ] where
  left : Slot M α
  middle : Slot M β
  right : Slot M γ
  j : Matrix α β (UltraGerm M.U ℂ)
  p : Matrix γ β (UltraGerm M.U ℂ)

namespace Clip

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {M : DigitScale ι} (C : Clip M α β γ)

structure Config (a : FullRegister M α) (b : FullRegister M β) (c : FullRegister M γ) : Prop where
  left : C.left.Fits a
  middle : C.middle.Fits b
  right : C.right.Fits c
  join : Arrow C.j b a
  view : Arrow C.p b c

@[expose] def Bracket (x : M.Micro α) (y : M.Micro γ) : Prop :=
  ∃ a b c, C.Config a b c ∧ Pairs a x ∧ Pairs c y

private abbrev W (M : DigitScale ι) (α β γ : Type) (i : ι) :=
  Cell M α i × Cell M β i × Cell M γ i

private def bill (i : ι) (w : W M α β γ i) :=
  C.left.charge i w.1 + C.middle.charge i w.2.1 + C.right.charge i w.2.2 +
  StateSpace.defect (q M.width C.j i) w.1.val w.2.1.val +
  StateSpace.defect (q M.width C.p i) w.2.2.val w.2.1.val

private def table (M : DigitScale ι) (α β γ : Type) (i : ι) : Hull (W M α β γ i) :=
  (cell M α i).prod ((cell M β i).prod (cell M γ i))

private theorem meter (i : ι) : (table M α β γ i).Meter (C.bill i) := by
  let H := table M α β γ i
  have l : H.Plot (fun w => w.1.val) := (plot_cell i).fst _
  have m : H.Plot (fun w => w.2.1.val) := ((plot_cell i).fst _).snd _
  have r : H.Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact ((((C.left.charge_meter l).add (C.middle.charge_meter m)).add
    (C.right.charge_meter r)).add (l.defect m _)).add (r.defect m _)

omit [StateSpace.Facts] in
private theorem five {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {a b c d e : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    a + b + c + d + e = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have ab := add_nonneg ha hb
  have abc := add_nonneg ab hc
  rw [add_eq_zero_iff_of_nonneg (add_nonneg abc hd) he,
    add_eq_zero_iff_of_nonneg abc hd, add_eq_zero_iff_of_nonneg ab hc,
    add_eq_zero_iff_of_nonneg ha hb]
  simp only [and_assoc]

private theorem bill_iff [DigitScale.Facts] (w : ∀ i, W M α β γ i) :
    let A : SlotRaw M α := fun i => (w i).1
    let B : SlotRaw M β := fun i => (w i).2.1
    let D : SlotRaw M γ := fun i => (w i).2.2
    M.eval (fun i => C.bill i (w i)) = 0 ↔
      ∃ a b c, C.Config a b c ∧ A.Represents a ∧ B.Represents b ∧ D.Represents c := by
  intro A B D
  have ca : A.Caps 0 1 := .of_forall fun i => (w i).1.property
  have cb : B.Caps 0 1 := .of_forall fun i => (w i).2.1.property
  have cd : D.Caps 0 1 := .of_forall fun i => (w i).2.2.property
  simp only [bill, Scale.eval_add]
  change M.eval (fun i => C.left.charge i (A i)) +
    M.eval (fun i => C.middle.charge i (B i)) +
    M.eval (fun i => C.right.charge i (D i)) +
    A.defect (q _ C.j) B + D.defect (q _ C.p) B = 0 ↔ _
  rw [five, C.left.charge_iff ca, C.middle.charge_iff cb, C.right.charge_iff cd]
  · constructor
    · rintro ⟨⟨a,ha,fa⟩,⟨b,hb,fb⟩,⟨c,hc,fc⟩,aj,ap⟩
      exact ⟨a,b,c,⟨fa,fb,fc,ha.map hb (M.quasi_q ..) aj,hc.map hb (M.quasi_q ..) ap⟩,ha,hb,hc⟩
    · rintro ⟨a,b,c,h,ha,hb,hc⟩
      rw [ha.defect_eq hb (M.quasi_q ..),hc.defect_eq hb (M.quasi_q ..)]
      exact ⟨⟨a,ha,h.left⟩,⟨b,hb,h.middle⟩,⟨c,hc,h.right⟩,h.join.map.vanishes,h.view.map.vanishes⟩
  · exact M.eval_nonneg (.of_forall fun _ => C.left.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.middle.charge_nonneg ..)
  · exact M.eval_nonneg (.of_forall fun _ => C.right.charge_nonneg ..)
  · exact StateFamily.defect_nonneg ..
  · exact StateFamily.defect_nonneg ..

def cost (i : ι) (x : (M.microstates i).Pad α) (y : (M.microstates i).Pad γ) : ℝ :=
  Hull.price (fun w : W M α β γ i => M.inset i w.1.val)
    (fun w => M.inset i w.2.2.val) (fun w => √(M.weight i) * C.bill i w) x.val y.val

private theorem inhabit_w (i : ι) : Nonempty (W M α β γ i) :=
  ⟨(cell_nonempty i).some,(cell_nonempty i).some,(cell_nonempty i).some⟩

theorem cost_penalty (i : ι) : Penalty (C.cost i) := by
  have := inhabit_w (M:=M) (α:=α) (β:=β) (γ:=γ) i
  have l : (table M α β γ i).Plot (fun w => w.1.val) := (plot_cell i).fst _
  have r : (table M α β γ i).Plot (fun w => w.2.2.val) := ((plot_cell i).snd _).snd _
  exact (((C.meter i).smul (Real.sqrt_nonneg (M.weight i))).penalty
    (l.comp (M.isometry_inset i) (M.wMap_inset i))
    (r.comp (M.isometry_inset i) (M.wMap_inset i))).comp
    Pad.wMap_val Pad.wMap_val Pad.isometry_val Pad.isometry_val

private theorem light (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔
      ∃ w : ∀ i, W M α β γ i,
        M.eval (fun i => C.bill i (w i)) = 0 ∧
        (M.Negligible fun i => dist (x i).val (M.inset i (w i).1)) ∧
        (M.Negligible fun i => dist (y i).val (M.inset i (w i).2.2)) := by
  let f i w := √(M.weight i) * C.bill i w
  have meter (i) : (table M α β γ i).Meter (f i) :=
    (C.meter i).smul (by positivity)
  let a i (w : W M α β γ i) := M.inset i w.1.val
  let b i (w : W M α β γ i) := M.inset i w.2.2.val
  have nw (i) : Nonempty (W M α β γ i) := inhabit_w i
  have eqn (w : ∀ i, W M α β γ i) :
      M.eval (fun i => C.bill i (w i)) = 0 ↔ M.Negligible (fun i => f i (w i)) := by
    rw [Scale.eval_eq_zero_iff, Scale.negligible_iff]
    simp only [f, ← mul_assoc, Real.mul_self_sqrt (M.nonneg _)]
  constructor
  · intro h
    choose w hw using fun i =>
      Hull.price_approx (a i) (b i) (f i) (x i).val (y i).val one_pos
    have s := h.add (Scale.negligible_const M.weight_tendsto 1)
    have nf (i) := (meter i).nonneg (w i)
    exact ⟨w, (eqn w).mpr (s.mono nf (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right dist_nonneg) dist_nonneg)
          (hw i).le)),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (nf i)) dist_nonneg) (hw i).le),
      s.bound_dist (.of_forall fun i =>
        le_trans (le_add_of_nonneg_left (add_nonneg (nf i) dist_nonneg)) (hw i).le)⟩
  · rintro ⟨w,h,dx,dy⟩
    refine ((((eqn w).mp h).add dx).add dy).mono (fun i => (C.cost_penalty i).nonneg ..)
      (.of_forall fun i => ?_)
    exact (meter i).price_le (a := a i) (b := b i) ..

theorem cost_faint_iff [DigitScale.Facts] [RepDistance] (x : M.Micro α) (y : M.Micro γ) :
    (M.Negligible fun i => C.cost i (x i) (y i)) ↔ C.Bracket x y := by
  rw [light]
  constructor
  · rintro ⟨w,h,dx,dy⟩
    obtain ⟨a,b,c,e,ha,_,hc⟩ := (C.bill_iff w).mp h
    exact ⟨a,b,c,e,(pairs_iff ha).mpr dx,(pairs_iff hc).mpr dy⟩
  · rintro ⟨a,b,c,e,hx,hy⟩
    obtain ⟨A,ha,ca⟩ := e.left.band.exists_caps
    obtain ⟨B,hb,cb⟩ := e.middle.band.exists_caps
    obtain ⟨D,hc,cd⟩ := e.right.band.exists_caps
    let w i : W M α β γ i := (⟨_,ca i⟩,⟨_,cb i⟩,⟨_,cd i⟩)
    exact ⟨w, (C.bill_iff w).mpr ⟨a,b,c,e,ha,hb,hc⟩, hx.tracks ha, hy.tracks hc⟩

end Clip
end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
