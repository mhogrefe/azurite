/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/Projection.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Lattice
public import Azurite.Theory.Schanuel.Schanuel.Growth.MetricSlope
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiagonalClosure
public import Azurite.Theory.Schanuel.Schanuel.Growth.SquareLimits
import Azurite.Theory.Schanuel.Schanuel.Recurrence.Projection
import Azurite.Theory.Schanuel.Schanuel.Growth.Root

set_option linter.all false -- as in the upstream build

section

/-!
# Proof tools: dry-out between narrow stops

The relative clip cuts any object down to a thin neighborhood of another.
Compared to the original object it only sees D at shifted temperatures.

We also work with an envelope, the real supremum of shifted D, when
bounded.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet
variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts] [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {l u s : ℝ} {x y : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

/-- Clip x between narrow stops around y. -/
@[expose] def dry (x y : LimitState B X) (s : ℝ) : LimitState B X :=
  (x ⊔ y.shift (-s)) ⊓ y.shift s

theorem le_dry (hs : 0 ≤ s) : y.shift (-s) ≤ dry x y s :=
  le_inf le_sup_right (shift_mono_right y (by linarith))

theorem dry_le : dry x y s ≤ y.shift s := inf_le_right

theorem Band.dry (hx : Band l u x) (hy : Band l u y) (hs : 0 ≤ s) : Band l u (LimitState.dry x y s) :=
  ⟨hx.ordered,
   le_inf (hx.lower.trans le_sup_left) (hy.lower.trans (le_shift _ hs)),
   inf_le_left.trans (sup_le hx.upper ((shift_le _ (neg_nonpos.mpr hs)).trans hy.upper))⟩

theorem D_dry (hs : 0 ≤ s) : D (dry x y s) x = D (y.shift (-s)) x := by
  refine le_antisymm ?_ (D_mono_left (le_dry hs) _)
  refine (D_mono_left inf_le_left x).trans ?_
  rw [sup_comm, D_sup_left_of_le le_rfl]

theorem D_to_dry : D x (dry x y s) = D (x.shift (-s)) y := by
  rw [dry, inf_comm, D_inf_right_of_le le_sup_left,
    ← D_shift _ _ (-s), shift_neg_cancel]

theorem D_dry_le (hs : 0 ≤ s) : D (dry x y s) y ≤ D x y := by
  refine (D_mono_left inf_le_left y).trans ?_
  rw [D_sup_left_of_le (shift_le y (neg_nonpos.mpr hs))]

theorem D_to_dry_le (hs : 0 ≤ s) : D y (dry x y s) ≤ D y x := by
  rw [dry, D_inf_right_of_le (le_shift y hs)]
  exact D_anti_right le_sup_left _

theorem shifted_triangle (x y z : LimitState B X) (s t : ℝ) :
    D (x.shift (-(s+t))) z ≤ D (x.shift (-s)) y + D (y.shift (-t)) z := by
  rw [neg_add, ← shift_shift]
  simpa using D_triangle ((x.shift (-s)).shift (-t)) (y.shift (-t)) z

structure Envelope (x y : LimitState B X) (L : ℝ) : Prop where
  bound (s : ℝ) (hs : 0 < s) : D (x.shift (-s)) y ≤ ofR L
  approx (ε : ℝ) (hε : 0 < ε) : ∃ s > (0:ℝ), ofR L ≤ D (x.shift (-s)) y + ofR ε

theorem exists_envelope (h : ∃ c, ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ ofR c) :
    ∃ L, Envelope x y L := by
  let S := {c | ∀ s > (0:ℝ), D (x.shift (-s)) y ≤ ofR c}
  have hs : S.Nonempty := h
  have hb : BddBelow S :=
    ⟨0, fun _ hc => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
        ((map_zero _).trans_le ((D_nonneg ..).trans (hc 1 one_pos)))⟩
  refine ⟨sInf S, ?_, ?_⟩
  · intro s hs'
    rw [← (x.shift _).represents.D_eq y.represents, ← trim_const]
    apply trim_gap
    intro ε hε
    obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hε)
    rw [trim_const, ← map_add]
    exact le_trans (((x.shift _).represents.D_eq y.represents).trans_le (hc s hs'))
      ((algebraMap_strictMono _).monotone hc'.le)
  · intro ε hε
    by_contra! hn
    apply (sub_lt_self (sInf S) hε).not_ge
    apply csInf_le hb
    intro s hs'
    rw [map_sub, le_sub_iff_add_le]
    exact (hn s hs').le

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
end
end

end

section

/-!
# Normalization by clipping and diagonal extraction

At soft pairs D is lower semicontinuous along square limits. On normal classes
square distance separates, and bounded-D regions are complete.

The central lemma is normalization: given trigger pair y,w local and a
possibly radically different reference r with squared distance zero from w,
extract z normal to r with squared distance zero from y.
This works by drying-out at r, with edge mass control by comparison to w.
-/

public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

variable {s t : ℝ} {a b : ℕ → LimitState B X}

private theorem shift_small {ε : ℝ} (hs : 0 < s) (h : sq x y ≤ ofR (2 * s * ε)) :
    D (x.shift (-s)) y ≤ ofR ε := by
  rw [map_mul, map_mul, map_ofNat] at h
  exact le_of_mul_le_mul_left ((D_shift_le x y hs.le).trans h) (by positivity)

theorem thin_sq (hs : 0 ≤ s) (ha : x ≤ y.shift s) (hb : y ≤ x.shift s) :
    sq x y ≤ ofR s * (D x y + D y x) := by
  rw [← sq_diagonal x y]
  have e : D (x ⊔ y) (x ⊓ y) = D x y + D y x := by
    rw [D_of_le (inf_le_left.trans le_sup_left), length_sup, inf_comm, length_inf]; ring
  rw [← e]
  apply sq_le_of_shift (inf_le_left.trans le_sup_left)
  rw [shift_inf]
  exact le_inf (sup_le (le_shift x hs) hb) (sup_le ha (le_shift y hs))

theorem Soft.lsc (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, D x y ≤ D (a n) (b n) + ofR ε := by
  let d := ε / 3
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨t, ht, hf⟩ := h _ hd
  have pos : 0 < 2 * (t/2) * d := by positivity
  filter_upwards [ha _ pos, hb _ pos] with n hn kn
  have hx := shift_small (half_pos ht) ((sq_comm ..).trans_le hn)
  have hy := shift_small (half_pos ht) kn
  have mid : D ((a n).shift (-(t/2))) y ≤ D (a n) (b n) + ofR d := by
    refine (D_triangle _ ((b n).shift (-(t/2))) _).trans ?_
    rw [D_shift]
    exact add_le_add le_rfl hy
  have both := (shifted_triangle x (a n) y _ _).trans (add_le_add hx mid)
  rw [add_halves] at both
  have hs : ofR d + ofR d + ofR d = ofR ε := by
    rw [← map_add, ← map_add]; congr 1; dsimp [d]; ring
  rw [fee] at hf
  linarith

/-- Defect bound persists if right-hand side is trimmed. -/
theorem Soft.lsc_trim (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {g : ι → ℝ} (hc : ∀ n, D (a n) (b n) ≤ trim B.U g) :
    D x y ≤ trim B.U g := by
  rw [← x.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  obtain ⟨n, hn⟩ := (h.lsc ha hb hε).exists
  exact ((x.represents.D_eq y.represents).trans_le hn).trans (add_le_add (hc n) le_rfl)

theorem Soft.lsc_real (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    {c : ℝ} (hc : ∀ n, D (a n) (b n) ≤ ofR c) :
    D x y ≤ ofR c := by
  rw [← trim_const]
  exact h.lsc_trim ha hb (by simpa)

theorem Soft.lsc_D (h : Soft x y) (ha : SqLim a x) (hb : SqLim b y)
    (hc : ∀ n, D (a n) (b n) ≤ D u v) :
    D x y ≤ D u v := by
  rw [← u.represents.D_eq v.represents] at hc ⊢
  exact h.lsc_trim ha hb hc

theorem Soft.dual_bound (h : Soft x y) (hx : sq u x = 0) (hy : sq v y = 0) :
    D x y ≤ D u v :=
  h.lsc_D (.of_sq_zero hx) (.of_sq_zero hy) fun _ => le_rfl

theorem SqLE.le (h : SqLE x y) (hs : Soft x y) : x ≤ y :=
  le_def.mpr (le_antisymm ((hs.dual_bound (sq_backwards h) (sq_self _)).trans
    (le_def.mp inf_le_right).le) (D_nonneg ..))

theorem Normal.le_iff (h : Normal x y) : x ≤ y ↔ SqLE x y :=
  ⟨SqLE.of_le, fun hs => hs.le h.soft⟩

theorem Normal.eq (h : Normal x y) (hs : sq x y = 0) : x = y :=
  le_antisymm (h.le_iff.mpr (.of_eq hs)) (h.symm.le_iff.mpr (.of_eq (sq_backwards hs)))

/-- Sandwich with possibly foreign stop. -/
theorem Normal.stop_le (h : Normal x y) (hz : z ≤ x) (hs : SqLE z y) : z ≤ y :=
  hs.le ((Soft.of_le hz).trans h.soft)

theorem Normal.le_stop (h : Normal x y) (hz : x ≤ z) (hs : SqLE y z) : y ≤ z :=
  hs.le (h.soft'.trans (.of_le hz))

/-! ## Drying -/

private theorem shift_bound (hx : sq x u = 0) (hy : sq y v = 0)
    (hs : 0 < s) (t : ℝ) :
    D (x.shift (-(s+t))) y ≤ D (u.shift (-t)) v := by
  let m := s / 2
  calc
    _ = D (((x.shift (-m)).shift (-t)).shift (-m)) y := by
      rw [shift_shift, shift_shift]
      congr 2
      dsimp [m]
      ring
    _ ≤ D (((x.shift (-m)).shift (-t)).shift (-m)) (v.shift (-m)) :=
      D_anti_right (shift_le_of_sq_eq_zero (sq_backwards hy) (half_pos hs)) _
    _ ≤ _ := by
      rw [D_shift]
      exact D_mono_left (shift_mono_left (shift_le_of_sq_eq_zero hx (half_pos hs)) _) _

private theorem env (hx : sq x u = 0) (hy : sq y v = 0) (h : Local u v) :
    ∃ L, Envelope x y L := by
  obtain ⟨c, hc⟩ := h.finite
  refine exists_envelope ⟨c, fun s hs => le_trans ?_ hc⟩
  simpa using shift_bound hx hy hs 0

private theorem clean {L : ℝ} (hx : sq x u = 0) (hy : sq y v = 0)
    (h : Envelope x y L) (hd : D u v ≤ ofR L) : Soft u v := by
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := h.approx ε hε
  have h' := shift_bound hx hy (half_pos hs) (s/2)
  rw [add_halves] at h'
  exact ⟨_, half_pos hs, sub_le_iff_le_add'.mpr ((hd.trans hs').trans (add_le_add h' le_rfl))⟩

variable {r : LimitState B X}

private theorem dry_close (h : Local x w) (hr : sq r w = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ s > (0:ℝ), sq (dry r x s) x ≤ ofR ε := by
  obtain ⟨a, ha⟩ := h.finite'
  obtain ⟨b, hb⟩ := h.finite
  let c := max (a+b) 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right ..)
  let s := ε / 2 / c
  have hs : 0 < s := by positivity
  refine ⟨s, hs, ?_⟩
  have dry_zero : sq (dry r x s) (dry w x s) ≤ 0 :=
    (sq_inf_left ..).trans ((sq_sup_left ..).trans hr.le)
  have dry_shift : x ≤ (dry w x s).shift s := by
    simpa using shift_mono_left (show _ ≤ dry w x s from le_dry hs.le) s
  have dl : D (dry w x s) x + D x (dry w x s) ≤ ofR c :=
    (add_le_add ((D_dry_le hs.le).trans ha) ((D_to_dry_le hs.le).trans hb)).trans
      (by rw [← map_add]; exact (algebraMap_strictMono _).monotone (le_max_left ..))
  have sm := (thin_sq hs.le dry_le dry_shift).trans
    (mul_le_mul_of_nonneg_left dl (by positivity))
  rw [← map_mul, show s * c = ε/2 from div_mul_cancel₀ _ hc.ne', map_div₀, map_ofNat] at sm
  exact (sq_triangle _ (dry w x s) _).trans (by linarith)

theorem recorded_sq_left (x : LimitState B X) : Recorded (fun y => sq y x) :=
  ⟨fun i z => dist z (x.rep i) ^ 2, fun h => h.sq_eq x.represents⟩

theorem Normal.unique (h : Normal r x) (k : Normal r y) (hx : sq z x = 0) (hy : sq z y = 0) :
    x = y :=
  (h.symm.trans k).eq (sq_trans (sq_backwards hx) hy)

theorem Normal.normalize (h : Normal r y) (hx : sq x y = 0) :
    LimitState.normalize r x = y := by
  obtain ⟨k, hk⟩ := normalize_of_exists ⟨_,h,hx⟩
  exact k.unique h hk hx

variable [CAT.UL.Free B.U] {l t : ℝ}

theorem sq_closure {l t : ℝ} {P : LimitState B X → Prop} (hp : Test P)
    (h : ∀ ε > (0:ℝ), ∃ y, Band l t y ∧ P y ∧ sq y x ≤ ofR ε) :
    ∃ y, Band l t y ∧ P y ∧ sq y x = 0 := by
  obtain ⟨y, hy, hy'⟩ := diagonal (l := l) (u := t)
    (fun (n : ℕ) y => P y ∧ sq y x ≤ ofR (1/(n+1:ℝ)))
    (fun _ => hp.and ((recorded_sq_left _).test _))
    (fun n => by
      obtain ⟨z,hz,hp,hs⟩ := h (1/(n+1:ℝ)) (by positivity)
      exact ⟨_, hz, fun j hj => ⟨hp, hs.trans ((algebraMap_strictMono _).monotone
        (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩⟩)
  refine ⟨_, hy, (hy' 0).1, sq_small fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact (hy' n).2.trans ((algebraMap_strictMono _).monotone hn.le)

/-- Normalization across possibly non-local zero-square change of base. -/
theorem normalize_band (h : Local x w) (hr : sq r w = 0)
    (hb : Band l t r) (hx : Band l t x) :
    Band l t (normalize r x) ∧ Normal r (normalize r x) ∧ sq x (normalize r x) = 0 := by
  obtain ⟨L,hL⟩ := env hr (sq_self x) h.symm
  obtain ⟨R,hR⟩ := env (sq_self x) hr h
  obtain ⟨z,hz,⟨hl,hr'⟩,hs⟩ := sq_closure (l := l) (t := t) (x := x)
    (((recorded_D_right r).test L).and ((recorded_D_left r).test R)) (by
      intro ε he
      obtain ⟨s, hs, hs'⟩ := dry_close h hr ε he
      exact ⟨_, hb.dry hx hs.le,
        ⟨(D_to_dry).trans_le (hL.bound s hs),
         (D_dry hs.le).trans_le (hR.bound s hs)⟩, hs'⟩)
  have hs' := sq_backwards hs
  have n : Normal r z :=
    ⟨⟨⟨_,hl⟩, ⟨_,hr'⟩⟩, clean (sq_self _) hs' hL hl, clean hs' (sq_self _) hR hr'⟩
  rw [n.normalize hs']
  exact ⟨hz,n,hs'⟩

theorem complete_sq {P : LimitState B X → Prop} (hp : Test P)
    (ha : ∀ n, Band l t (a n)) (h : ∀ n, P (a n))
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ ofR ε) :
    ∃ x, Band l t x ∧ P x ∧ SqLim a x := by
  choose N hN using fun n : ℕ => hc (1/(n+1:ℝ)) (by positivity)
  obtain ⟨y, hy, hy'⟩ := diagonal_seq
    (fun n y => P y ∧ sq y (a (N n)) ≤ ofR (1/(n+1:ℝ)))
    (fun n => hp.and ((recorded_sq_left _).test _))
    a ha
    (fun n => (eventually_ge_atTop (N n)).mono fun m hm => ⟨h _, hN n _ hm _ le_rfl⟩)
  refine ⟨_,hy,(hy' 0).1, fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε/4 by positivity)
  have hv := (algebraMap_strictMono (RealGerm B.U)).monotone hn.le
  filter_upwards [eventually_ge_atTop (N n)] with m hm
  refine (sq_triangle _ (a (N n)) _).trans ?_
  rw [sq_comm _ y]
  rw [map_div₀ _ ε, map_ofNat] at hv
  linarith [hN n _ hm _ le_rfl, (hy' n).2]

theorem complete_here_sq {p q : ℝ} (hr : Band 0 1 r) (ha : ∀ n, Band 0 1 (a n))
    (h : ∀ n, D r (a n) ≤ ofR p ∧ D (a n) r ≤ ofR q)
    (hc : ∀ ε > (0:ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, sq (a m) (a n) ≤ ofR ε) :
    ∃ x, Here r x ∧ SqLim a x := by
  obtain ⟨y,hy,⟨hp,hq⟩,hl⟩ := complete_sq
    (((recorded_D_right r).test p).and ((recorded_D_left r).test q))
    ha h hc
  have h' : Local y r := ⟨⟨_,hq⟩,⟨_,hp⟩⟩
  obtain ⟨hb,hn,hs⟩ := normalize_band h' (sq_self _) hr hy
  exact ⟨_,⟨hb,hn⟩, hl.trans hs⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
end
end

end

/-!
# The joint return projector

Starting at reference r fixed in square by return steps T, we
correct each T-step back into the normal class. Correction
preserves D contraction by softness. The CAT space of objects here
allows common fixed point projection as a joint limit of the terms in
corrected T and chords. Though possibly not complete, the orbits are
D bounded so have complete closures.

Consequences used in grid-building: preservation of stable relations,
order preservation/D contraction, and lattice stability of fixed points.
-/

public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

variable {A : Type*} {T : A → LimitState B X → LimitState B X} {r : LimitState B X}
open Recurrence

theorem Here.normal₂ (h : Here r x) (k : Here r y) : Normal x y :=
  h.normal.symm.trans k.normal

theorem Here.inf (h : Here r x) (k : Here r y) : Here r (x ⊓ y) :=
  ⟨h.band.inf k.band, h.normal.inf k.normal⟩

theorem Nice.seed_fixed (h : Nice T r) : Fixed T r r :=
  ⟨⟨h.band,.refl r⟩, h.seed⟩

theorem Nice.loc (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    Local (T a x) (T a y) :=
  ⟨(hx.normal₂ hy).finite.imp fun _ => (h.D_le a hx.band hy.band).trans,
    (hx.normal₂ hy).finite'.imp fun _ => (h.D_le a hy.band hx.band).trans⟩

theorem eval_leaf : evalTree T r x .leaf = x := by simp [evalTree, Tree.run]

theorem eval_node (a) (t : Recurrence.Tree A) :
    evalTree T r x (.node a t) = turn T r a (evalTree T r x t) := by
  simp [evalTree, Tree.run]

theorem eval_chord (t u : Recurrence.Tree A) (s : I) :
    evalTree T r x (.chord t u s) = geo (evalTree T r x t) (evalTree T r x u) s := by
  simp [evalTree, Tree.run]

theorem Fixed.eval (hx : Fixed T r x) (t : Recurrence.Tree A) : evalTree T r x t = x := by
  induction t with
  | leaf => rw [eval_leaf]
  | node a t ih => rw [eval_node, ih, turn, hx.normal.normalize (hx.sq_turn a)]
  | chord _ _ _ ih ik => simp [eval_chord, ih, ik]

section
variable [CAT.UL.Free B.U]

private theorem nice (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) ∧ sq (T a x) (turn T r a x) = 0 := by
  obtain ⟨hb,hn,hs⟩ := normalize_band (h.loc a hx h.seed_fixed.toHere)
    (sq_backwards (h.seed a)) h.band (h.stays a hx.band)
  exact ⟨⟨hb,hn⟩,hs⟩

theorem Nice.turn_here (h : Nice T r) (a) (hx : Here r x) :
    Here r (turn T r a x) := (nice h a hx).1

theorem Nice.turn_zero (h : Nice T r) (a) (hx : Here r x) :
    sq (T a x) (turn T r a x) = 0 := (nice h a hx).2

theorem Nice.D_turn (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    D (turn T r a x) (turn T r a y) ≤ D x y :=
  (((h.turn_here a hx).normal₂ (h.turn_here a hy)).soft.dual_bound
    (h.turn_zero a hx) (h.turn_zero a hy)).trans (h.D_le a hx.band hy.band)

theorem Nice.eval_here (h : Nice T r) (hx : Here r x) (t : Recurrence.Tree A) :
    Here r (evalTree T r x t) := by
  induction t with
  | leaf => rwa [eval_leaf]
  | node a t ih => rw [eval_node]; exact h.turn_here a ih
  | chord _ _ _ ih ik => rw [eval_chord]; exact ih.geo ik _

theorem Nice.D_eval (h : Nice T r) (hx : Here r x) (hy : Here r y) (t : Recurrence.Tree A) :
    D (evalTree T r x t) (evalTree T r y t) ≤ D x y := by
  induction t with
  | leaf => rw [eval_leaf, eval_leaf]
  | node a t ih =>
    rw [eval_node, eval_node]
    exact (h.D_turn a (h.eval_here hx t) (h.eval_here hy t)).trans ih
  | chord _ _ s ih ik =>
    rw [eval_chord, eval_chord]
    refine (D_geo ..).trans ((add_le_add (mul_le_mul_of_nonneg_left ih ?_)
      (mul_le_mul_of_nonneg_left ik ?_)).trans (le_of_eq (by ring)))
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.one_minus_nonneg s)
    · simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.nonneg s)

end

theorem Local.sq_finite (h : Local x y) : ∃ c : ℝ, sq x y ≤ ofR c := by
  obtain ⟨l,t,hx,hy⟩ := exists_band_pair x y
  obtain ⟨a,ha⟩ := h.finite
  obtain ⟨b,hb⟩ := h.finite'
  exact ⟨(t-l)*(a+b), (hx.sq_le hy).trans (by
    rw [map_mul, map_add]
    have h' : 0 ≤ t-l := sub_nonneg.mpr hx.ordered
    exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))⟩

private def span (x y : LimitState B X) := √(sq x y).toReal

private theorem Local.square (h : Local x y) : sq x y = ofR (span x y ^ 2) := by
  obtain ⟨a,ha⟩ := h.sq_finite
  have e : sq x y = ofR (sq x y).toReal :=
    trim_bounded ((map_zero _).trans_le (sq_ge_zero x y)) ha
  have he := (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
    (((map_zero _).trans_le (sq_ge_zero x y)).trans_eq e)
  rwa [span, Real.sq_sqrt he]

private theorem span_nn : 0 ≤ span x y := Real.sqrt_nonneg _

private theorem Local.root (h : Local x y) :
    StateFamily.distRoot x.rep y.rep = ofR (span x y) :=
  (StateFamily.distRoot_eq_iff _ _ span_nn).mpr h.square

private theorem span_tri (h : Local x y) (k : Local y z) :
    span x z ≤ span x y + span y z := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [map_add, ← (h.trans k).root, ← h.root, ← k.root]
  exact StateFamily.distRoot_triangle ..

theorem Local.replace_sq (h : Local x y) (hx : sq x u = 0) (hy : sq y v = 0) :
    sq x y = sq u v := by
  have same (x u : LimitState B X) (hx : sq x u = 0) (y : LimitState B X) :
      StateFamily.distRoot x.rep y.rep = StateFamily.distRoot u.rep y.rep := by
    have e : StateFamily.distRoot x.rep u.rep = 0 := (StateFamily.distRoot_eq_zero_iff ..).mpr hx
    refine le_antisymm ?_ ?_
    · simpa [e] using StateFamily.distRoot_triangle x.rep u.rep y.rep
    · rw [StateFamily.distRoot_comm] at e
      simpa [e] using StateFamily.distRoot_triangle u.rep x.rep y.rep
  have e := h.root
  rw [same x u hx, StateFamily.distRoot_comm, same y v hy, StateFamily.distRoot_comm] at e
  exact h.square.trans ((StateFamily.distRoot_eq_iff _ _ span_nn).mp e).symm

theorem Nice.sq_turn [CAT.UL.Free B.U] (h : Nice T r) (a) (hx : Here r x) (hy : Here r y) :
    sq (turn T r a x) (turn T r a y) ≤ sq x y := by
  rw [← (h.loc a hx hy).replace_sq (h.turn_zero a hx) (h.turn_zero a hy)]
  exact h.sq_le a hx.band hy.band (hx.normal₂ hy).toLocal

private structure Room (r : LimitState B X) where
  val : LimitState B X
  here : Here r val

private theorem Room.ext {d e : Room r} (h : d.val = e.val) : d = e := by
  cases d
  cases e
  congr

private local instance : MetricSpace (Room r) where
  dist d e := span d.val e.val
  dist_self d := by
    rw [span, sq_self, ← map_zero ofR, RealGerm.toReal_ofReal, Real.sqrt_zero]
  dist_comm d e := by rw [span, sq_comm]; rfl
  dist_triangle d e f := span_tri (d.here.normal₂ e.here).toLocal (e.here.normal₂ f.here).toLocal
  eq_of_dist_eq_zero {d e} h := by
    change span d.val e.val = 0 at h
    have n := d.here.normal₂ e.here
    exact Room.ext (n.eq (by simp [n.toLocal.square, h]))

private theorem metr (d e : Room r) :
    ofR (dist d e ^ 2) = sq d.val e.val :=
  (d.here.normal₂ e.here).toLocal.square.symm

private theorem metr_le (d e f g : Room r) :
    dist d e ≤ dist f g ↔ sq d.val e.val ≤ sq f.val g.val := by
  rw [← metr, ← metr, (algebraMap_strictMono _).le_iff_le,
    sq_le_sq₀ dist_nonneg dist_nonneg]

private def arc (d e : Room r) (t : I) : Room r :=
  ⟨_, d.here.geo e.here t⟩

private local instance : CAT.Space (Room r) where
  segment d e t := by
    refine ⟨arc d e t, fun f => (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_⟩
    simp only [map_add, map_sub, map_mul, map_one, metr]
    exact sq_geo ..

private theorem chord_val (d e : Room r) (t : I) :
    (CAT.chord d e t).val = geo d.val e.val t := by
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  suffices h : arc d e t = CAT.chord d e t from congrArg Room.val h.symm
  apply CAT.eq_chord <;>
    refine le_of_sq_le_sq ((algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp ?_) (by positivity) <;>
    rw [mul_pow, map_mul, metr, metr, map_pow]
  · exact (sq_geo_left ..).le
  · rw [map_sub, map_one]
    exact (sq_geo_right ..).le

private theorem sqsmall {d e : Room r} {ε : ℝ} (hε : 0 ≤ ε) :
    sq d.val e.val ≤ ofR ε ↔ dist d e ≤ √ε := by
  rw [← metr, (algebraMap_strictMono _).le_iff_le, Real.le_sqrt dist_nonneg hε]

private theorem conv {f : ℕ → Room r} {d : Room r} :
    Tendsto f atTop (𝓝 d) ↔ SqLim (fun n => (f n).val) d.val := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε he => (h _ (Real.sqrt_pos.mpr he)).mono fun _ hn =>
    (sqsmall he.le).mpr hn.le, fun h ε he => ?_⟩
  filter_upwards [h ((ε/2)^2) (by positivity)] with n hn
  refine ((sqsmall (by positivity)).mp hn).trans_lt ?_
  rw [Real.sqrt_sq (by positivity)]
  exact half_lt_self he

variable [CAT.UL.Free B.U]

private theorem complete (hr : Band 0 1 r) {s : Set (Room r)} {p q : ℝ}
    (h : ∀ d ∈ s, D r d.val ≤ ofR p ∧ D d.val r ≤ ofR q) :
    IsComplete (closure s) := by
  apply completeSpace_coe_iff_isComplete.mp
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hd (n) : D r (f n).val.val ≤ ofR p ∧ D (f n).val.val r ≤ ofR q := by
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (f n).property
    have soft := (f n).val.here.normal
    exact ⟨soft.soft.lsc_real (.const _) (conv.mp hl) (fun i => (h _ (hu i)).1),
      soft.soft'.lsc_real (conv.mp hl) (.const _) (fun i => (h _ (hu i)).2)⟩
  obtain ⟨z, hz, hl⟩ := complete_here_sq hr (fun n => (f n).val.here.band) hd (by
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (Real.sqrt_pos.mpr he)
    exact ⟨N,fun _ hm _ hn => (sqsmall he.le).mpr (hN _ hm _ hn).le⟩)
  have hl' : Tendsto (fun n => (f n).val) atTop (𝓝 ⟨z,hz⟩) := conv.mpr hl
  exact ⟨⟨_,isClosed_closure.mem_of_tendsto hl'
    (Eventually.of_forall fun n => (f n).property)⟩, tendsto_subtype_rng.mpr hl'⟩

private def Nice.action (h : Nice T r) (a : A) (d : Room r) : Room r :=
  ⟨_, h.turn_here a d.here⟩

private theorem Nice.fixed (h : Nice T r) (d : Room r) :
    d ∈ Recurrence.fixed h.action ↔ Fixed T r d.val := by
  constructor
  · intro hd
    refine ⟨d.here,fun a => ?_⟩
    simpa only [show turn T r a d.val = d.val from congrArg Room.val (hd a)]
      using h.turn_zero a d.here
  · exact fun hd a => Room.ext (hd.normal.normalize (hd.sq_turn a))

private theorem Nice.run (h : Nice T r) (d : Room r) (t : Recurrence.Tree A) :
    (t.run h.action CAT.chord d).val = evalTree T r d.val t := by
  induction t with
  | leaf => rw [Tree.run, eval_leaf]
  | node a _ ih => rw [Tree.run, eval_node, ← ih]; rfl
  | chord _ _ _ ih ik => rw [Tree.run, eval_chord, chord_val, ih, ik]

private theorem Nice.stable (h : Nice T r) (d : Room r) :
    Stable h.action d where
  contract a e f := (metr_le ..).mpr (h.sq_turn a e.here f.here)
  nonempty := ⟨⟨_,h.seed_fixed.toHere⟩, (h.fixed _).mpr h.seed_fixed⟩
  complete := by
    obtain ⟨p,hp⟩ := d.here.normal.finite
    obtain ⟨q,hq⟩ := d.here.normal.finite'
    apply complete h.band (p := p) (q := q)
    rintro _ ⟨t, rfl⟩
    have h₁ := h.D_eval h.seed_fixed.toHere d.here t
    have h₂ := h.D_eval d.here h.seed_fixed.toHere t
    rw [h.seed_fixed.eval] at h₁ h₂
    rw [h.run]
    exact ⟨h₁.trans hp, h₂.trans hq⟩

private theorem Nice.projects_val (h : Nice T r) (d : Room r) :
    Projects T r d.val (CAT.project (Recurrence.fixed h.action) d).val := by
  have hd := (h.stable d).projects
  exact ⟨(h.fixed _).mp hd.mem, fun {z} hz => (metr_le _ _ _ ⟨_,hz.toHere⟩).mp
    (hd.dist_le ((h.fixed _).mpr hz))⟩

theorem Nice.projects (h : Nice T r) (hx : Here r x) :
    Projects T r x (project T r x) :=
  projects_of_exists ⟨_, h.projects_val ⟨x,hx⟩⟩

theorem Nice.project_fixed (h : Nice T r) (hx : Here r x) :
    Fixed T r (project T r x) := (h.projects hx).fixed

private theorem Nice.pval (h : Nice T r) (d : Room r) :
    (CAT.project (Recurrence.fixed h.action) d).val = project T r d.val := by
  have hp := h.projects d.here
  have hall := (h.stable d).projects
  exact congrArg Room.val
    (hall.unique ((h.fixed ⟨_,hp.fixed.toHere⟩).mpr hp.fixed)
      ((metr_le ..).mpr (hp.least ((h.fixed _).mp hall.mem)))).symm

theorem Nice.project_eq (h : Nice T r) (hx : Fixed T r x) : project T r x = x :=
  ((h.project_fixed hx.toHere).toHere.normal₂ hx.toHere).eq (sq_backwards
    (le_antisymm (((h.projects hx.toHere).least hx).trans (sq_self x).le) (sq_ge_zero ..)))

section joint
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {s p : LimitState B Y} {S : A → LimitState B Y → LimitState B Y}

theorem Nice.approx (h : Nice T r) (g : Nice S s) (hx : Here r x) (hp : Here s p) :
    ∃ t : ℕ → Recurrence.Tree A,
      SqLim (fun n => evalTree T r x (t n)) (project T r x) ∧
      SqLim (fun n => evalTree S s p (t n)) (project S s p) := by
  obtain ⟨t,ht,hp⟩ := (h.stable ⟨_,hx⟩).approx (g.stable ⟨_,hp⟩)
  refine ⟨t, ?_, ?_⟩
  · simpa only [h.run, h.pval] using conv.mp ht
  · simpa only [g.run, g.pval] using conv.mp hp

theorem Nice.project_rel_here (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, Here r (u k)) → (∀ k : ℕ, Here s (v k)) → Here r a → Here s b →
      (∀ k, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, Here r a → Here s b → Here r c → Here s d →
      R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, Here r a → Here s b → R a b → R (turn T r j a) (turn S s j b))
    (hxp : R x p) :
    R (project T r x) (project S s p) := by
  obtain ⟨t,tx,tp⟩ := h.approx g hx hp
  have ev (u : Recurrence.Tree A) : R (evalTree T r x u) (evalTree S s p u) := by
    induction u with
    | leaf => rwa [eval_leaf, eval_leaf]
    | node _ _ ih =>
      rw [eval_node, eval_node]
      exact ht _ (h.eval_here hx _) (g.eval_here hp _) ih
    | chord _ _ _ ih ik =>
      rw [eval_chord, eval_chord]
      exact hg (h.eval_here hx _) (g.eval_here hp _) (h.eval_here hx _) (g.eval_here hp _) ih ik _
  exact hl (fun n => h.eval_here hx (t n)) (fun n => g.eval_here hp (t n))
    (h.project_fixed hx).toHere (g.project_fixed hp).toHere (fun n => ev _) tx tp

theorem Nice.project_rel (h : Nice T r) (g : Nice S s)
    (R : LimitState B X → LimitState B Y → Prop)
    (hx : Here r x) (hp : Here s p)
    (hl : ∀ {u v a b}, (∀ k : ℕ, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hg : ∀ {a b c d}, R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (ht : ∀ j {a b}, R a b → R (T j a) (S j b)) :
    R x p → R (project T r x) (project S s p) :=
  h.project_rel_here g R hx hp (fun _ _ _ _ => hl) (fun _ _ _ _ => hg)
    fun j _ _ ha hb hab => hl (fun _ => ht j hab) (.of_sq_zero (h.turn_zero _ ha))
      (.of_sq_zero (g.turn_zero _ hb))

end joint

theorem Nice.D_project (h : Nice T r) (hx : Here r x) (hy : Here r y) :
    D (project T r x) (project T r y) ≤ D x y := by
  obtain ⟨t,tx,ty⟩ := h.approx h hx hy
  exact ((h.project_fixed hx).toHere.normal₂ (h.project_fixed hy).toHere).soft.lsc_D tx ty
    fun _ => h.D_eval hx hy _

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
