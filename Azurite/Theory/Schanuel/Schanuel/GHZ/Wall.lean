/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/Wall.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Basic
public import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Module

set_option linter.all false -- as in the upstream build

section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [Space X]

variable {A B : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]

def blend (a b : A) (t : I) : A :=
  (1 - (t:ℝ)) • a + (t:ℝ) • b

@[simp] lemma blend_fst (x y : A × B) (t : I) :
    (blend x y t).1 = blend x.1 y.1 t := rfl

@[simp] lemma blend_snd (x y : A × B) (t : I) :
    (blend x y t).2 = blend x.2 y.2 t := rfl

@[simp] lemma blend_pair (x₁ x₂ : A) (y₁ y₂ : B) (t : I) :
    blend (x₁, y₁) (x₂, y₂) t = (blend x₁ x₂ t, blend y₁ y₂ t) := rfl

@[simp] lemma blend_same (a : A) (t : I) :
    blend a a t = a := by
  unfold blend; module

lemma blend_rev (a b : A) (t : I) :
    blend b a (σ t) = blend a b t := by
  rw [blend, blend, unitInterval.coe_symm_eq]
  module

def mirror (a b : A) : A := b + (b-a)

lemma blend_mirror (a b : A) :
    blend a (mirror a b) halfTime = b := by
  rw [blend, mirror, coe_halfTime]
  module

/-- A squared distance model satisfying Euclidean comparison equality.
We don't need positivity here. -/
structure Form (A : Type*) [AddCommGroup A] [Module ℝ A] where
  d : A → A → ℝ
  symm (x y : A) : d x y = d y x
  self (x : A) : d x x = 0
  chord (a b : A) (t : I) (x : A) : d x (blend a b t) =
    (1-t) * d x a + t * d x b - (1-t) * (t:ℝ) * d a b

def Form.line (s : ℝ) : Form ℝ where
  d x y := s * (x-y)^2
  symm _ _ := by ring
  self _ := by ring
  chord _ _ _ _ := by simp only [blend, smul_eq_mul]; ring

def Form.add (q : Form A) (r : Form B) : Form (A × B) where
  d x y := q.d x.1 y.1 + r.d x.2 y.2
  symm _ _ := by rw [q.symm, r.symm]
  self _ := by rw [q.self, r.self, add_zero]
  chord _ _ _ _ := by
    rw [blend_fst, blend_snd, q.chord, r.chord]
    ring

lemma Form.left (q : Form A) (a b : A) (t : I) :
    q.d a (blend a b t) = (t:ℝ)^2 * q.d a b := by
  rw [q.chord, q.self]; ring

lemma Form.right (q : Form A) (a b : A) (t : I) :
    q.d b (blend a b t) = (1-t)^2 * q.d a b := by
  rw [q.chord, q.self, q.symm b a]; ring

variable {S : Set A} {q : Form A} {f : A → X} {a b : A}

/-- The map contracts relative to the cost. -/
def Cheap (S : Set A) (q : Form A) (f : A → X) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → dist (f x) (f y) ^ 2 ≤ q.d x y

def Exact (q : Form A) (f : A → X) (x y : A) : Prop :=
  dist (f x) (f y) ^ 2 = q.d x y

omit [Space X] in
lemma Exact.symm (h : Exact q f a b) : Exact q f b a := by
  rw [Exact, dist_comm, q.symm]; exact h

lemma Cheap.chord (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) (t : I) (ht : blend a b t ∈ S) :
    f (blend a b t) = chord (f a) (f b) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, e, ← q.left, dist_comm]
    exact h ha ht
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, e, ← q.right, dist_comm]
    exact h hb ht

/-- One end; reverse the segment to get the other as well. -/
lemma Cheap.back (h : Cheap S q f) (ha : a ∈ S) (hb : b ∈ S)
    (e : Exact q f a b) {z : A} (hz : z ∈ S)
    (t : I) (h1 : (t:ℝ) < 1)
    (ht : blend a b t ∈ S)
    (hm : Exact q f z (blend a b t)) :
    Exact q f z a := by
  have g := cn (f a) (f b) t (f z)
  rw [← h.chord ha hb e t ht, e, hm, q.chord] at g
  refine le_antisymm (h hz ha) ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h1)
  linarith only [g, mul_le_mul_of_nonneg_left (h hz hb) t.2.1]

lemma axes {r : Form B} {f : A × B → X}
    (h : Cheap Set.univ (q.add r) f)
    (hA : ∀ a b c, dist (f (a,c)) (f (b,c)) ^ 2 = q.d a b)
    (hB : ∀ a c d, dist (f (a,c)) (f (a,d)) ^ 2 = r.d c d)
    (x y : A × B) :
    Exact (q.add r) f x y := by
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  refine h.back trivial (b := (mirror b a, d)) trivial ?_
    trivial halfTime (by rw [coe_halfTime]; norm_num) trivial ?_
  · simp [Exact, Form.add, hA, r.self]
  · simp [Exact, Form.add, blend_mirror, hB, q.self]

/-! ## Wall argument -/

section Wall

variable {side : A → ℝ}

structure Chambers (S : Set A) (q : Form A) (f : A → X) (side : A → ℝ) : Prop where
  west ⦃x y : A⦄ : x ∈ S → y ∈ S → side x ≤ 0 → side y ≤ 0 → Exact q f x y
  east ⦃x y : A⦄ : x ∈ S → y ∈ S → 0 ≤ side x → 0 ≤ side y → Exact q f x y
  cut ⦃x y : A⦄ : x ∈ S → y ∈ S → side x < 0 → 0 < side y →
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t ∈ S ∧ side (blend x y t) = 0

omit [Space X] in
lemma Chambers.complete (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b → Exact q f a b)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  by_cases w : side a ≤ 0 ∧ side b ≤ 0
  · exact c.west ha hb w.1 w.2
  by_cases e : 0 ≤ side a ∧ 0 ≤ side b
  · exact c.east ha hb e.1 e.2
  rcases not_and_or.mp w with lt|lt
  · have la := lt_of_not_ge lt
    exact (h _ _ hb ha (lt_of_not_ge fun hb => e ⟨la.le, hb⟩) la).symm
  · have lb := lt_of_not_ge lt
    exact h _ _ ha hb (lt_of_not_ge fun ha => e ⟨ha, lb.le⟩) lb

/-- Cold case: straightness extends chamber metrics across the wall. -/
lemma Chambers.straight (c : Chambers S q f side)
    (h : ∀ a b, a ∈ S → b ∈ S → side a < 0 → 0 < side b →
      ∀ t : I, f (blend a b t) = chord (f a) (f b) t)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  obtain ⟨t, h0, -, ht, w⟩ := c.cut hx hy lx ly
  have e := c.west hx ht lx.le w.le
  rw [Exact, h x y hx hy lx ly t, dist_comm, dist_chord_left,
      mul_pow, q.left] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 h0.ne') e

/-- Warm case: contraction, chamber metrics and one transverse test. -/
lemma Chambers.propagate (c : Chambers S q f side)
    (h : Cheap S q f) {w e : A} (hw : w ∈ S) (he : e ∈ S)
    (lw : side w < 0) (le : 0 < side e) (test : Exact q f w e)
    (ha : a ∈ S) (hb : b ∈ S) :
    Exact q f a b := by
  refine c.complete ?_ ha hb
  intro x y hx hy lx ly
  have hwy : Exact q f y w := by
    obtain ⟨t, -, h1, ht, eq⟩ := c.cut hw he lw le
    exact h.back hw he test hy t h1 ht (c.east hy ht ly.le eq.ge)
  obtain ⟨t, h0, -, ht, eq⟩ := c.cut hw hy lw ly
  rw [← blend_rev w y] at ht eq
  exact h.back hy hw hwy hx (σ t) (by rw [unitInterval.coe_symm_eq]; linarith)
    ht (c.west hx ht lx.le eq.le)

lemma secant {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    ∃ t : I, 0 < (t:ℝ) ∧ (t:ℝ) < 1 ∧ blend x y t = 0 := by
  have ha : 0 < y-x := by linarith
  have h0 : 0 < -x/(y-x) := div_pos (neg_pos.mpr hx) ha
  have h1 : -x/(y-x) < 1 := (div_lt_one ha).mpr (by linarith)
  refine ⟨⟨_, h0.le, h1.le⟩, h0, h1, ?_⟩
  change (1- -x/(y-x)) * x + -x/(y-x) * y = 0
  linear_combination div_mul_cancel₀ (-x) ha.ne'

end Wall

/-! ## Straightness -/

def Straight (f : A → X) : Prop :=
  ∀ (a b : A) (t : I), f (blend a b t) = chord (f a) (f b) t

lemma straight_of_exact (h : ∀ a b, Exact q f a b) :
    Straight f :=
  fun a b t => (show Cheap Set.univ q f from fun _ _ _ _ => le_of_eq (h ..)).chord
    trivial trivial (h a b) t trivial

private lemma Straight.step_le (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) ≤ dist (f a) (f b) := by
  let c := mirror a b
  let d := mirror a x
  have hac : blend a c halfTime = b := blend_mirror ..
  have hda : blend d a halfTime = x := by
    simpa only [symm_halfTime] using (blend_rev a d halfTime).trans (blend_mirror ..)
  have hdc : blend d c halfTime = y := by
    calc
      _ = x + (b-a) := by dsimp [blend, d, c, mirror]; module
      _ = y := by rw [← e]; abel
  rw [← hda, ← hdc, h, h]
  apply (dist_chord_tip ..).trans
  apply le_of_eq
  calc
    _ = dist (chord (f a) (f c) halfTime) (f a) := (dist_chord_left ..).symm
    _ = dist (f a) (f b) := by rw [← h, hac, dist_comm]

lemma Straight.step (h : Straight f) (x y a b : A)
    (e : y - x = b - a) : dist (f x) (f y) = dist (f a) (f b) :=
  le_antisymm (h.step_le _ _ _ _ e) (h.step_le _ _ _ _ e.symm)

variable {Y : Type*} [MetricSpace Y] [Space Y]

lemma Straight.congr (h : Straight f) {g : A → Y}
    (d : ∀ a b, dist (g a) (g b) = dist (f a) (f b)) :
    Straight g := by
  intro a b t
  apply eq_chord
  · rw [d, h, d, dist_chord_left]
  · rw [d, h, d, dist_chord_right]

private lemma product_le (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c))
    (x y : A × A) (t : I) :
    dist (p (blend x y t)) (p x) ≤ t * dist (p x) (p y) := by
  have l a b c := h.congr (g := fun x => p (x,c)) (fun _ _ => L ..) a b t
  have r a b c := h.congr (g := fun x => p (a,x)) (fun _ _ => R ..) b c t
  dsimp only at l r
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  rw [blend_pair, l, dist_comm]
  refine le_of_sq_le_sq ((cn ..).trans ?_) (mul_nonneg t.2.1 dist_nonneg)
  rw [R, L, dist_comm (f c), h, dist_chord_left, r]
  have g := cn (p (b,c)) (p (b,d)) t (p (a,c))
  rw [L, R] at g
  have ht : 0 ≤ (t:ℝ) := t.2.1
  linear_combination (t:ℝ) * g

lemma Straight.product (h : Straight f) {p : A × A → Y}
    (L : ∀ a b c, dist (p (a,c)) (p (b,c)) = dist (f a) (f b))
    (R : ∀ a b c, dist (p (a,b)) (p (a,c)) = dist (f b) (f c)) :
    Straight p := by
  intro x y t
  refine eq_chord (product_le h L R x y t) ?_
  rw [dist_comm (p x)]
  simpa only [blend_rev, unitInterval.coe_symm_eq] using product_le h L R y x (σ t)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open CAT
open scoped unitInterval

abbrev Duo := ℝ × ℝ
abbrev Four := Duo × Duo

def domain : Set Four := {x | x.1.1 ≤ x.2.1}

lemma blend_mem {x y : Four} (hx : x ∈ domain) (hy : y ∈ domain) (t : I) :
    blend x y t ∈ domain :=
  add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1)

def turn (x : Four) : Four :=
  ((x.1.1, x.2.2), (x.2.1, x.1.2))

def side (x : Four) : ℝ := x.1.2 - x.2.2

lemma side_blend (x y : Four) (t : I) :
    side (blend x y t) = blend (side x) (side y) t := by
  simp only [side, blend_fst, blend_snd]
  simp only [blend, smul_eq_mul]
  ring

structure Tent (X Y : Type*) where
  rate : ℝ
  single : Duo → X
  pair : Four → Y
  roof : Four → Y

namespace Tent

variable {X Y : Type*}

def area (T : Tent X Y) : Form Duo :=
  (Form.line (T.rate/2)).add (Form.line (T.rate/2))

def volume (T : Tent X Y) : Form Four :=
  T.area.add T.area

lemma area_d (T : Tent X Y) (x y : Duo) :
    T.area.d x y = T.rate/2 * (x.1-y.1)^2 + T.rate/2 * (x.2-y.2)^2 :=
  rfl

lemma volume_d (T : Tent X Y) (x y : Four) :
    T.volume.d x y = T.area.d x.1 y.1 + T.area.d x.2 y.2 :=
  rfl

lemma volume_turn (T : Tent X Y) (x y : Four) :
    T.volume.d (turn x) (turn y) = T.volume.d x y := by
  simp only [volume_d, area_d, turn]
  ring

variable [MetricSpace X] [MetricSpace Y]

structure Base (T : Tent X Y) : Prop where
  reversal (a b c d : ℝ) :
    dist (T.single (b,a)) (T.single (d,c)) =
      dist (T.single (a,b)) (T.single (c,d))
  left (a b c : Duo) :
    dist (T.pair (a,c)) (T.pair (b,c)) = dist (T.single a) (T.single b)
  right (a b c : Duo) :
    dist (T.pair (a,b)) (T.pair (a,c)) = dist (T.single b) (T.single c)
  west ⦃x : Four⦄ :
    x ∈ domain → x.1.2 ≤ x.2.2 → T.roof x = T.pair x
  east ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.2.2 ≤ x.1.2 → y.2.2 ≤ y.1.2 →
    dist (T.roof x) (T.roof y) = dist (T.pair (turn x)) (T.pair (turn y))

structure Full (T : Tent X Y) : Prop where
  single : ∀ x y, Exact T.area T.single x y
  pair : ∀ x y, Exact T.volume T.pair x y
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → Exact T.volume T.roof x y

def Ortho (T : Tent X Y) : Prop :=
  ∀ x y, dist (T.pair x) (T.pair y) ^ 2 =
    dist (T.single x.1) (T.single y.1) ^ 2 +
    dist (T.single x.2) (T.single y.2) ^ 2

variable {T : Tent X Y}

def probe : Four := ((0,0),(0,1))

structure Warm (T : Tent X Y) : Prop where
  single : Cheap Set.univ T.area T.single
  pair : Cheap Set.univ T.volume T.pair
  roof : Cheap domain T.volume T.roof
  top (a b c : ℝ) :
    dist (T.single (a,b)) (T.single (a,c)) ^ 2 = T.rate/2 * (b-c)^2
  test :
    dist (T.roof probe) (T.roof (turn probe)) =
    dist (T.pair probe) (T.pair (turn probe))

lemma Base.chambers (b : T.Base) (h : ∀ x y, Exact T.volume T.pair x y) :
    Chambers domain T.volume T.roof side where
  west _ _ hx hy sx sy := by
    rw [Exact, b.west hx (sub_nonpos.mp sx), b.west hy (sub_nonpos.mp sy)]
    exact h _ _
  east _ _ hx hy sx sy := by
    rw [Exact, b.east hx hy (sub_nonneg.mp sx) (sub_nonneg.mp sy), h, volume_turn]
  cut _ _ hx hy sx sy := by
    obtain ⟨t, h0, h1, ht⟩ := secant sx sy
    exact ⟨t, h0, h1, blend_mem hx hy t, by rwa [side_blend]⟩

variable [Space X] [Space Y]

structure Cold (T : Tent X Y) : Prop where
  single : Straight T.single
  roof ⦃x y : Four⦄ :
    x ∈ domain → y ∈ domain → x.1.2 ≤ x.2.2 → y.2.2 ≤ y.1.2 →
    ∀ t : I, T.roof (blend x y t) = chord (T.roof x) (T.roof y) t
  wire (a b : ℝ) :
    dist (T.single (a,a)) (T.single (b,b)) ^ 2 = T.rate * (a-b)^2

lemma Full.cold (h : T.Full) : T.Cold where
  single := straight_of_exact h.single
  roof _ _ hx hy _ _ t :=
    Cheap.chord (fun _ _ hx hy => le_of_eq (h.roof hx hy))
      hx hy (h.roof hx hy) t (blend_mem hx hy t)
  wire a b := by rw [h.single, area_d]; ring

lemma Warm.full (w : T.Warm) (b : T.Base) : T.Full := by
  have one : ∀ x y, Exact T.area T.single x y := by
    refine axes w.single (fun a c d => ?_) w.top
    rw [b.reversal]
    exact w.top ..
  have two : ∀ x y, Exact T.volume T.pair x y := by
    refine axes w.pair ?_ ?_
    · intros; rw [b.left]; exact one _ _
    · intros; rw [b.right]; exact one _ _
  refine ⟨one, two, ?_⟩
  have pw : probe ∈ domain := le_refl (0:ℝ)
  have pe : turn probe ∈ domain := le_refl (0:ℝ)
  intro x y hx hy
  refine (b.chambers two).propagate w.roof pw pe
    (by norm_num [side, probe]) (by norm_num [side, turn, probe]) ?_ hx hy
  rw [Exact, w.test]
  exact two _ _

/-! ## Cold computation

Measure a plane displacement by striding to the wall and measuring
instead the next stride on the other side.
-/

lemma Cold.pair (c : T.Cold) (b : T.Base) : Straight T.pair :=
  c.single.product b.left b.right

private def price (T : Tent X Y) (a u : ℝ) : ℝ :=
  dist (T.single (0,0)) (T.single (a,u)) ^ 2

private lemma neg_price (c : T.Cold) (a u : ℝ) :
    price T (-a) (-u) = price T a u := by
  unfold price
  rw [dist_comm]; congr 1
  exact c.single.step _ _ _ _ (by ext <;> simp)

private lemma divide_pos (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ)
    (hu : 0 ≤ u) :
    price T a u = price T a 0 + price T u 0 := by
  let d := |a|
  let x : Four := ((-a,-u),(d,0))
  let m : Four := ((0,0),(d,0))
  let y : Four := ((a,u),(d,0))
  have hx : x ∈ domain := neg_le_abs a
  have hy : y ∈ domain := le_abs_self a
  have hm : m ∈ domain := abs_nonneg a
  have lx : x.1.2 ≤ x.2.2 := neg_nonpos.mpr hu
  have ly : y.2.2 ≤ y.1.2 := hu
  have hmid := c.roof hx hy lx ly halfTime
  have h : blend x y halfTime = m := by
    simp only [x, m, y, blend_pair, blend_same]
    simp [blend]; constructor <;> ring
  rw [h] at hmid
  have e : dist (T.roof x) (T.roof m) = dist (T.roof m) (T.roof y) := by
    rw [hmid, dist_comm, dist_chord_left, dist_chord_right, coe_halfTime]
    ring
  rw [b.east hm hy le_rfl ly, b.west hx lx, b.west hm le_rfl, b.left] at e
  rw [← neg_price c a u]
  rw [price, dist_comm, e, o]
  apply congrArg ((dist (T.single (0,0)) (T.single (a,0)) ^ 2) + ·)
  rw [price, b.reversal 0 0 0 u] -- RHS reversal
  exact congrArg (· ^ 2) (c.single.step _ _ _ _ (by ext <;> simp [turn, m, y]))

private lemma divide (c : T.Cold) (b : T.Base) (o : T.Ortho) (a u : ℝ) :
    price T a u = price T a 0 + price T u 0 := by
  cases le_total 0 u with
  | inl h => exact divide_pos c b o a u h
  | inr h =>
    rw [← neg_price c a u, ← neg_price c a 0, ← neg_price c u 0, neg_zero]
    exact divide_pos c b o (-a) (-u) (neg_nonneg.mpr h)

lemma Cold.full (c : T.Cold) (b : T.Base) (o : T.Ortho) : T.Full := by
  have p (a : ℝ) : price T a 0 = T.rate/2 * a^2 := by
    have h := divide c b o a a
    rw [price, c.wire] at h
    linarith only [h]
  have one : ∀ x y, Exact T.area T.single x y := by
    intro x y
    rw [Exact, area_d, ← p, ← p, ← divide c b o, price, dist_comm (T.single x)]
    rw [c.single.step y x (0,0) (x.1-y.1,x.2-y.2) (by ext <;> simp)]
  have two : ∀ x y, Exact T.volume T.pair x y := by
    intro x y
    rw [Exact, volume_d, o, one, one]
  refine ⟨one, two, fun _ _ hx hy => (b.chambers two).straight ?_ hx hy⟩
  exact fun _ _ hx hy lx ly => c.roof hx hy (sub_nonpos.mp lx.le) (sub_nonneg.mp ly.le)

/-! ## MidpointBound synthesis

Interpolate between opposite-chamber products of wires.
Reverse the second factor, average with swap. This produces a
doubled signed interval. Repeating symmetries allows both signs.
-/

lemma Cold.duplicate (c : T.Cold) (b : T.Base)
    (P : Y → Prop)
    (mid : ∀ x y, P x → P y → P (chord x y halfTime))
    (swap : ∀ x y, P (T.pair (x,y)) → P (T.pair (y,x)))
    (flip : ∀ x a d, P (T.pair (x,(a,d))) → P (T.pair (x,(d,a))))
    (w : ∀ a d, P (T.pair ((a,a),(d,d))))
    (e : ∀ a d, a ≤ d → P (T.roof ((a,d),(d,a))))
    (p q : ℝ) :
    P (T.pair ((p,q),(p,q))) := by
  have main (p q : ℝ) (lp : p ≤ q) : P (T.pair ((p,q),(p,q))) := by
    let a := (3*p-q)/2
    let d := (3*q-p)/2
    let u := (p+q)/2
    have h : a ≤ d := by dsimp [a,d]; linarith
    let x : Four := ((a,a),(d,d))
    let y : Four := ((a,d),(d,a))
    let m : Four := ((a,u),(d,u))
    have hx : x ∈ domain := h
    have hy : y ∈ domain := h
    have hm : m ∈ domain := h
    have eq : blend x y halfTime = m := by
      ext <;> simp only [x,y,m, blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    have v := c.roof hx hy h h halfTime
    rw [eq, b.west hm le_rfl, b.west hx h] at v
    have gm : P (T.pair m) := v.symm ▸ mid _ _ (w a d) (e a d h)
    have gf := flip (a,u) d u gm
    have gt := mid _ _ gf (swap _ _ gf)
    rw [← c.pair b] at gt
    have diag : blend (((a,u),(u,d)) : Four) ((u,d),(a,u)) halfTime =
        ((p,q),(p,q)) := by
      ext <;> simp only [blend_fst, blend_snd] <;>
        simp [blend, u, a, d] <;> ring
    rwa [diag] at gt
  rcases le_total p q with l | l
  · exact main p q l
  · exact flip _ _ _ (swap _ _ (flip _ _ _ (main q p l)))

end Tent

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment
