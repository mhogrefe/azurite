/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MovingFlags/Interpolation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Products
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Filtration
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiscOperations
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.BoundedObject

set_option linter.all false -- as in the upstream build

section

/-!
# Splitting a filtration at a generic exponent

At a generic exponent, positive powers of the decaying scalar induce the same image and kernel
on the chosen interval. The Fitting decomposition separates the active and dormant parts.
Their lengths determine the contribution of each filtration step.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}

/-- For a suitable pair of panels, outside countably many exponents,
one has the Fitting hypotheses for fixed image and kernel and all
positive powers of the activating scalar. -/
lemma generic_fitting {p b : BoundedObject M Unit} (hp : p.Maxwell) (hb : b.Maxwell)
    (hle : p ≤ b) {c : ℝ} (hc : score.D b p ≤ algebraMap ℝ _ c) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < 1 → β ∉ E →
        ∃ i j, ∀ a, 0 < a →
          (shaft M Unit ((M.K.pow β lo).shade a)).Fitting p b i j := by
  let read (z : UltraGerm M.U ℂ) := score.D ((shaft M Unit z).push b) p
  have realized {z} (h : M.K.log.Sub z) : algebraMap ℝ _ (read z).toReal = read z :=
    realized_D ((score.D_mono (hb _ h) p).trans hc)
  obtain ⟨E,hE,const⟩ := LogScale.generic_shade (K := M.K)
    (fun z => (read z).toReal) fun x y hx hy => by
      rw [← algebraMap_le_algebraMap (β := RealGerm M.U), realized (hy.mul hx), realized hx]
      exact score.D_mono (hb.monotone_factor hx hy) _
  refine ⟨E, hE, fun β lo hi hβ => ?_⟩
  let R := M.K.pow β lo
  have hs : IntermediateScale M.K R := IntermediateScale.pow M.K lo hi
  have sub {a} (ha : 0 < a) := LogScale.shade_sub hs ha
  let i (a : ℝ) := p ⊔ (shaft M Unit (R.shade a)).push b
  let j (a : ℝ) := b ⊓ (shaft M Unit (R.shade a)).pull p
  have constant {a} (ha : 0 < a) : read (R.shade a) = read (R.shade 1) := by
    rw [← realized (sub ha), ← realized (sub one_pos), const β hβ lo hi _ ha]
  have cmp {a d} (ha : 0 < a) (ad : a ≤ d) : i d = i a ∧ j d = j a := by
    have eq := (constant ha).trans (constant (ha.trans_le ad)).symm
    obtain ⟨t,ht,ht'⟩ := LogScale.shade_factor hs ad
    refine ⟨score.eq_of_gap (p := p) (sup_le_sup le_rfl (show (shaft M Unit (R.shade d)).push b ≤ _
      from ht' ▸ hb.monotone_factor (sub ha) ht)) le_sup_left
      (by simpa only [i, score.D_join] using eq.le), ?_⟩
    unfold read at eq
    rw [RankAdjunction.rank, RankAdjunction.rank, score.meet, score.meet, sub_right_inj] at eq
    exact (score.eq_of_le (inf_le_inf le_rfl (show _ ≤ (shaft M Unit (R.shade d)).pull p
      from ht' ▸ hp.anti_factor (sub ha) ht)) eq.ge).symm
  have cmp' {a} (ha : 0 < a) : i a = i 1 ∧ j a = j 1 :=
    (le_total 1 a).elim (cmp one_pos) fun h => ⟨(cmp ha h).1.symm, (cmp ha h).2.symm⟩
  refine ⟨i 1, j 1, fun a ha => ⟨hle, hp _ (sub ha), hb _ (sub ha), (cmp' ha).1, (cmp' ha).2, ?_⟩⟩
  rw [← RankAdjunction.comp_push, ← shaft_mul (sub ha) (sub ha), ← LogScale.shade_add]
  exact (cmp' (add_pos ha ha)).1

/-- Ladder with fitting hypotheses at a suitable scale and depth already
chosen. -/
structure SplitFiltration (M : DigitScale ι) [MatrixLaws M] (S : LogScale M.U) (N : ℕ) where
  mid : IntermediateScale M.K S
  p : ℕ → BoundedObject M Unit
  axis : Mode → BoundedObject M Unit
  anti : Antitone p
  degree (n : ℕ) : score.length (p 0) - score.length (p n) = n
  maxwell (n : ℕ) : (p n).Maxwell
  tight (n : ℕ) : FullRegister.Tight (p n).val
  transv (n : ℕ) : p n ⊔ (p n).bar = p 0
  fitting {a} (ha : 0 < a) :
    (shaft M Unit (S.shade a)).Fitting (p N) (p 0) (axis active) (axis dormant)

namespace SplitFiltration

variable (s : SplitFiltration M S N)

lemma axes : Axes (s.p N) (s.p 0) (s.axis active) (s.axis dormant) :=
  (s.fitting one_pos).axes

lemma bar_zero : (s.p 0).bar = s.p 0 := by
  have h := le_sup_right.trans_eq (s.transv 0)
  exact h.antisymm (bar_le.mp h)

lemma bar_axes (n : ℕ) : Axes (s.p n ⊓ (s.p n).bar) (s.p 0) (s.p n) (s.p n).bar :=
  ⟨rfl,s.transv n⟩

variable (m : Mode)

lemma le_axis : s.p N ≤ s.axis m := by
  cases m
  · exact s.axes.low
  · exact s.axes.symm.low

lemma axis_le : s.axis m ≤ s.p 0 := by
  cases m
  · exact s.axes.high
  · exact s.axes.symm.high

lemma axis_maxwell : (s.axis m).Maxwell := by
  have h := shaft_small Unit (LogScale.shade_sub s.mid one_pos)
  cases m
  · rw [← (s.fitting one_pos).image_eq]
    exact (s.maxwell _).sup ((s.maxwell _).push h)
  · rw [← (s.fitting one_pos).kernel_eq]
    exact (s.maxwell _).inf ((s.maxwell _).pull h)

lemma reaches {a} (ha : 0 < a) :
    (shaft M Unit (m.shade S a)).Reaches (s.p N) (s.axis m) := by
  cases m
  · exact (s.fitting ha).reach
  · rw [shade, shaft_one]
    exact .one (s.le_axis _)

lemma kill {z : UltraGerm M.U ℂ} (hz : m.Noise M.K S z) :
    (shaft M Unit z).push (s.axis m) ≤ s.p N := by
  cases m
  · exact ((shaft M Unit z).push_mono (s.axis_le active)).trans
      (tight_kill (s.tight _) (s.tight _) hz)
  · obtain ⟨a,ha,y,hy,rfl⟩ := LogScale.Good.factor_shade hz
    have h := (hy.stepDn s.mid.lower).toLow.toSub
    rw [shaft_mul h (LogScale.shade_sub s.mid ha), RankAdjunction.comp_push]
    exact ((shaft M Unit y).push_mono (s.fitting ha).kills).trans (s.maxwell _ _ h)

/-- Degree on one of the axes. -/
def row (n : ℕ) : BoundedObject M Unit :=
  s.p n ⊓ s.axis m

lemma row_anti : Antitone (s.row m) := fun _ _ h => inf_le_inf (s.anti h) le_rfl

lemma row_high (n : ℕ) : s.row m n ≤ s.axis m := inf_le_right

lemma row_low {n : ℕ} (hn : n ≤ N) : s.p N ≤ s.row m n :=
  le_inf (s.anti hn) (s.le_axis _)

lemma row_zero : s.row m 0 = s.axis m :=
  inf_eq_right.mpr (s.axis_le _)

lemma row_maxwell (n : ℕ) : (s.row m n).Maxwell :=
  (s.maxwell _).inf (s.axis_maxwell _)

lemma rows {n : ℕ} (hn : n ≤ N) :
    Axes (s.p N) (s.p n) (s.row active n) (s.row dormant n) :=
  (s.fitting one_pos).axes_of_self (s.anti hn) (s.anti (Nat.zero_le _))
    (s.maxwell _ _ (LogScale.shade_sub s.mid one_pos))

/-! ## Measurement the rows -/

def toll (n : ℕ) : RealGerm M.U :=
  score.length (s.axis m) - score.length (s.row m n)

lemma toll_zero : s.toll m 0 = 0 := by
  rw [toll, s.row_zero, sub_self]

lemma toll_nonneg (n : ℕ) : 0 ≤ s.toll m n :=
  sub_nonneg.mpr (score.mono (s.row_high ..))

lemma toll_mono : Monotone (s.toll m) :=
  fun _ _ h => sub_le_sub_left (score.mono (s.row_anti m h)) _

lemma tolls {n : ℕ} (hn : n ≤ N) :
    s.toll active n + s.toll dormant n = n := by
  rw [toll, toll, ← add_sub_add_comm,
    ← score.valn, ← score.valn (s.row _ n), s.axes.inf, s.axes.sup,
    (s.rows hn).inf, (s.rows hn).sup, add_sub_add_right_eq_sub, s.degree]

/-- Active cost schedule. -/
def cost (n : ℕ) : ℝ := (s.toll active n).toReal

lemma active_cost {n : ℕ} (hn : n ≤ N) :
    s.toll active n = algebraMap ℝ _ (s.cost n) := by
  have h : s.toll active n ≤ algebraMap ℝ _ (n : ℝ) := by
    rw [map_natCast, ← s.tolls hn]
    exact le_add_of_nonneg_right (s.toll_nonneg ..)
  unfold cost
  rw [toll, ← score.gap (s.row_high ..)] at h ⊢
  exact (realized_D h).symm

lemma dormant_cost {n : ℕ} (hn : n ≤ N) :
    s.toll dormant n = algebraMap ℝ _ ((n : ℝ) - s.cost n) := by
  rw [map_sub, map_natCast, ← s.active_cost hn, ← s.tolls hn, add_sub_cancel_left]

lemma cost_zero : s.cost 0 = 0 :=
  (algebraMap ℝ (RealGerm M.U)).injective
    (by rw [← s.active_cost (Nat.zero_le _), s.toll_zero, map_zero])

lemma inc_le {n : ℕ} (hn : n < N) :
    s.cost (n+1) - s.cost n ≤ 1 := by
  have h := s.toll_mono dormant (Nat.le_succ n)
  rw [s.dormant_cost hn.le, s.dormant_cost hn, algebraMap_le_algebraMap,
    Nat.cast_succ] at h
  linarith

lemma inc_lower {n : ℕ} (hn : n < N)
    {t : UltraGerm M.U ℂ} (ht : M.K.log.Sub t) :
    score.D ((shaft M Unit (t * S.shade 1)).push (s.p n)) (s.p (n+1))
      ≤ algebraMap ℝ _ (s.cost (n+1) - s.cost n) := by
  have hs := LogScale.shade_sub s.mid one_pos
  have ha := (s.fitting one_pos).active (s.anti hn.le) (s.anti (Nat.zero_le n))
    (s.maxwell _ _ hs)
  have h : (shaft M Unit (t * S.shade 1)).push (s.p n) ≤ s.row active n :=
    ((s.maxwell _).monotone_factor hs ht).trans (le_sup_right.trans_eq ha)
  have h' : s.row active (n+1) ≤ s.p (n+1) := inf_le_left
  refine (score.D_mono h _).trans ((score.D_anti h' _).trans_eq ?_)
  rw [score.gap (s.row_anti active (Nat.le_succ n)), map_sub,
    ← s.active_cost hn, ← s.active_cost hn.le, toll, toll, sub_sub_sub_cancel_left]

/-! ## Endpoints and rows on many slots -/

def foot := s.p N ⊓ (s.p N).bar

lemma foot_maxwell : s.foot.Maxwell :=
  (s.maxwell _).inf (maxwell_bar (s.maxwell _))

variable (I : Type) [Fintype I] [DecidableEq I]

abbrev A := s.foot.repeatAt I
abbrev B := (s.p 0).repeatAt I
abbrev P := (s.p N).repeatAt I
abbrev W := (s.axis m).repeatAt I

lemma axesW : Axes (s.P I) (s.B I) (s.W active I) (s.W dormant I) :=
  axes_repeat s.axes

lemma axesP : Axes (s.A I) (s.B I) (s.P I) (s.P I).bar := by
  rw [repeat_bar]
  exact axes_repeat (s.bar_axes N)

lemma barB : (s.B I).bar = s.B I := by
  rw [repeat_bar, s.bar_zero]

lemma maxP : (s.P I).Maxwell :=
  Maxwell.lineup (fun _ => s.maxwell _)

lemma leW : s.P I ≤ s.W m I :=
  repeat_mono (s.le_axis _)

lemma highW : s.W m I ≤ s.B I :=
  repeat_mono (s.axis_le _)

lemma sweep {a} (ha : 0 < a) : (shaft M I (m.shade S a)).Reaches (s.P I) (s.W m I) :=
  reaches_repeat (s.reaches _ ha)

variable {I} {J : Type} [Fintype J] [DecidableEq J]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma pushP (hg : M.Small g) : (wire M g).push (s.P I) ≤ s.P J :=
  (s.maxwell _).repeat_push_le hg

lemma pushW (hg : M.Small g) : (wire M g).push (s.W m I) ≤ s.W m J :=
  (s.axis_maxwell _).repeat_push_le hg

def rowsAt (e : I → ℕ) : BoundedObject M I :=
  lineup (fun i => s.row m (e i))

lemma maxRows (e : I → ℕ) : (s.rowsAt m e).Maxwell :=
  Maxwell.lineup (fun i => s.row_maxwell m (e i))

lemma lowRows {e : I → ℕ} (he : ∀ i, e i ≤ N) : s.P I ≤ s.rowsAt m e :=
  lineup_mono (fun i => s.row_low _ (he i))

lemma highRows (e : I → ℕ) : s.rowsAt m e ≤ s.W m I :=
  lineup_mono (fun i => s.row_high m (e i))

lemma rowsAt_eq (e : I → ℕ) : s.rowsAt m e = lineup (fun i => s.p (e i)) ⊓ s.W m I :=
  (lineup_inf ..).symm

lemma lengthRows (e : I → ℕ) :
    score.length (s.W m I) - score.length (s.rowsAt m e) = ∑ i, s.toll m (e i) := by
  rw [W, repeatAt, rowsAt, lineup_length, lineup_length, ← Finset.sum_sub_distrib]
  rfl

/-- Entrywise criterion on an axis. -/
lemma pushRows {e : I → ℕ} {f : J → ℕ} (hf : ∀ j, f j ≤ N) (hg : M.Small g)
    (h : ∀ j i, e i < f j → m.Noise M.K S (g j i)) :
    (wire M g).push (s.rowsAt m e) ≤ s.rowsAt m f := by
  refine wire_lineup (fun i j => ?_)
  rcases lt_or_ge (e i) (f j) with hlt|hle
  · exact ((shaft M Unit (g j i)).push_mono (s.row_high ..)).trans
      ((s.kill _ (h j i hlt)).trans (s.row_low _ (hf j)))
  · exact (s.row_maxwell m (e i) _ (hg j i)).trans (s.row_anti m hle)

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
end
end

end

section

/-!
# Images of frames in a split filtration

For each frame, select the filtration steps prescribed by the column degrees and apply a
scalar multiple of the basis matrix. Once the scalar compensates for the growth of the matrix,
the image is independent of the choice of scalar. Combining the two images gives the length
and mapping laws for a profile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N) (m : Mode)

/-- FrameImage of a frame on one axis, with shade a. We will use this
at any a which is `Ready`, i.e., for which the matrix in the push
(and the analogous one using the inverse) has small entries. -/
def imageAt (F : Frame I (UltraGerm M.U ℂ)) (a : ℝ) : BoundedObject M I :=
  s.P I ⊔ (wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree)

/-- This panel is an imprint from some suitable shade. -/
structure FrameImage (F : Frame I (UltraGerm M.U ℂ)) (x : BoundedObject M I) : Prop where
  degree : ∀ i, F.degree i ≤ N
  atShade : ∃ a, m.Ready M.K S a F.basis ∧ x = s.imageAt m F a

variable {F : Frame I (UltraGerm M.U ℂ)} {G : Frame J (UltraGerm M.U ℂ)}
variable {a b : ℝ}

lemma reaches_mat {g : GL I (UltraGerm M.U ℂ)}
    (h : m.Ready M.K S a g) :
    (wire M (m.shade S a • g.val)).Reaches (s.P I) (s.W m I) := by
  apply RankAdjunction.Reaches.of_comp_right (wire M (m.shade S a • g⁻¹.val))
  · rw [← wire_mul h.2.1 h.2.2, Matrix.smul_mul, Matrix.mul_smul, Units.mul_inv, smul_smul,
      ← m.shade_add]
    exact s.sweep m I (add_pos h.1 h.1)
  · exact s.pushP h.2.1
  · exact s.pushW m h.2.1
  · exact s.pushW m h.2.2

variable {m}
variable {g : Matrix J I (UltraGerm M.U ℂ)}

/-- Conjugated arrow on rows, suitably shaded to make all intervening
matrices small. -/
lemma push_sandwich
    (h : m.Arrow M.K S F G g)
    (hd : ∀ j, G.degree j ≤ N)
    (ha : m.Ready M.K S a F.basis)
    (hb : m.Ready M.K S b G.basis) :
    (wire M (m.shade S b • G.coor)).push
      ((wire M g).push
        ((wire M (m.shade S a • F.mat)).push (s.rowsAt m F.degree))) ≤ s.rowsAt m G.degree := by
  rw [← RankAdjunction.comp_push, ← wire_mul hb.2.2 h.bound, ← RankAdjunction.comp_push,
    ← wire_mul (hb.2.2.mul h.bound) ha.2.1]
  refine s.pushRows m hd ((hb.2.2.mul h.bound).mul ha.2.1) ?_
  intro j i hij
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← m.shade_add,
    Matrix.smul_apply, smul_eq_mul]
  exact (h.noise j i hij).mul s.mid (m.shade_sub s.mid (add_pos ha.1 hb.1)).toMild

variable {s}
variable {x : BoundedObject M I} {y : BoundedObject M J}

namespace FrameImage

lemma bottom (hx : s.FrameImage m F x) : s.P I ≤ x := by
  obtain ⟨a,_,rfl⟩ := hx.atShade
  exact le_sup_left

lemma top (hx : s.FrameImage m F x) : x ≤ s.W m I := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  unfold imageAt
  exact sup_le (s.leW ..) (((wire M _).push_mono (s.highRows ..)).trans (s.pushW m ha.2.1))

lemma image_invariant (hx : s.FrameImage m F x) : x.Maxwell := by
  obtain ⟨a,ha,rfl⟩ := hx.atShade
  exact (s.maxP I).sup ((s.maxRows m F.degree).push ha.2.1)

lemma same_size (hx : s.FrameImage m F x) :
    score.length x = score.length (s.rowsAt m F.degree) := by
  have gap : score.D x (s.P I) = score.D (s.rowsAt m F.degree) (s.P I) := by
    obtain ⟨a,ha,rfl⟩ := hx.atShade
    exact (s.reaches_mat m ha).gap (s.lowRows m hx.degree) (s.highRows ..)
  rw [score.gap hx.bottom, score.gap (s.lowRows m hx.degree), sub_left_inj] at gap
  exact gap

lemma recover (hx : s.FrameImage m F x) (ha : 0 < a) :
    s.P I ⊔ (shaft M I (m.shade S a)).push x = x :=
  (s.sweep m I ha).recover hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha))

lemma strip (hx : s.FrameImage m F x) (ha : 0 < a) {z : BoundedObject M I}
    (hz : z ≤ s.W m I)
    (h : (shaft M I (m.shade S a)).push z ≤ x) :
    z ≤ x :=
  (s.sweep m I ha).strip hx.bottom hx.top
    (hx.image_invariant _ (m.shade_sub s.mid ha)) hz h

lemma decode (hx : s.FrameImage m F x) (ha : m.Ready M.K S a F.basis)
    (he : x = s.imageAt m F a) {z : BoundedObject M I} (hz : z ≤ s.W m I)
    (h : (wire M (m.shade S a • F.coor)).push z ≤ s.rowsAt m F.degree) :
    z ≤ x := by
  have h' := (wire M (m.shade S a • F.mat)).push_mono h
  rw [← RankAdjunction.comp_push, ← wire_mul ha.2.1 ha.2.2, Matrix.smul_mul, Matrix.mul_smul,
    Frame.mat_mul_coor, smul_smul, ← m.shade_add] at h'
  apply hx.strip (add_pos ha.1 ha.1) hz
  rw [he]
  exact h'.trans le_sup_right

/-- Main arrow lemma for imprints. -/
lemma push_le (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) :
    (wire M g).push x ≤ y := by
  obtain ⟨a,ha,ea⟩ := hx.atShade
  obtain ⟨b,hb,eb⟩ := hy.atShade
  have high := ((wire M g).push_mono hx.top).trans (s.pushW m h.bound)
  rw [ea, imageAt, RankAdjunction.push_sup] at high ⊢
  exact sup_le
    ((s.pushP h.bound).trans hy.bottom)
    (hy.decode hb eb (le_sup_right.trans high) (s.push_sandwich h hy.degree ha hb))

lemma le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G 1) : x ≤ y := by
  have h' := hx.push_le hy h
  rwa [wire_one, RankAdjunction.one_push] at h'

lemma eq_of_le (hx : s.FrameImage m F x) {G : Frame I (UltraGerm M.U ℂ)} {y : BoundedObject M I}
    (hy : s.FrameImage m G y) (h : x ≤ y) (hd : F.degree = G.degree) :
    x = y :=
  score.eq_of_le h (by rw [hx.same_size, hy.same_size, hd])

lemma push_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Onto g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      g * f = m.shade S a • (1 : Matrix J J (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).push x = y := by
  refine (hx.push_le hy h).antisymm ?_
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hi := (wire M g).push_mono (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul h.bound hf.bound, e] at hi
  have hp := (wire M g).push_mono hx.bottom
  rw [hg.repeat_push (s.maxwell _)] at hp
  exact (hy.recover ha).ge.trans (sup_le hp hi)

lemma pull_eq (hx : s.FrameImage m F x) (hy : s.FrameImage m G y)
    (h : m.Arrow M.K S F G g) (hg : Into g)
    (hs : ∃ a > (0 : ℝ), ∃ f : Matrix I J (UltraGerm M.U ℂ),
      f * g = m.shade S a • (1 : Matrix I I (UltraGerm M.U ℂ)) ∧ m.Arrow M.K S G F f) :
    (wire M g).pull y = x := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.push_le hy h))
  obtain ⟨a,ha,f,e,hf⟩ := hs
  have hw := (wire M g).pull_mono hy.top
  rw [hg.repeat_pull (s.axis_maxwell _)] at hw
  have hi := ((wire M f).push_mono ((wire M g).counit y)).trans (hy.push_le hx hf)
  rw [← RankAdjunction.comp_push, ← wire_mul hf.bound h.bound, e] at hi
  exact hx.strip ha hw hi

end FrameImage

/-! ## Combined panel for a profile -/

variable (s) (d : WeightScale M.K) (m : Mode)

def individually (X : Profile M.U I) : BoundedObject M I := by
  classical
  exact if h : ∃ x, s.FrameImage m (m.scaled d X) x then h.choose else s.P I

def combine (X : Profile M.U I) : BoundedObject M I :=
  s.individually d active X ⊔ s.individually d dormant X

def total (X : Profile M.U I) : BoundedObject M I :=
  s.combine d X ⊓ (s.combine d X).bar

variable {d} {X : Profile M.U I} {Y : Profile M.U J}

lemma each (h : X.ScaledTame d S N) :
    s.FrameImage m (m.scaled d X) (s.individually d m X) := by
  obtain ⟨a,ha⟩ := (m.ready_scaled s.mid h).exists
  have he : ∃ x, s.FrameImage m (m.scaled d X) x :=
    ⟨_,m.degree_le h,a,ha,rfl⟩
  rw [individually, dite_eq_left he]
  exact he.choose_spec

lemma low_combine (h : X.ScaledTame d S N) : s.P I ≤ s.combine d X :=
  (s.each active h).bottom.trans le_sup_left

lemma high_combine (h : X.ScaledTame d S N) : s.combine d X ≤ s.B I :=
  sup_le ((s.each active h).top.trans (s.highW ..))
    ((s.each dormant h).top.trans (s.highW ..))

lemma high_bar (h : X.ScaledTame d S N) : (s.combine d X).bar ≤ s.B I :=
  (bar_mono (s.high_combine h)).trans_eq (s.barB I)

lemma low_total (h : X.ScaledTame d S N) : s.A I ≤ s.total d X :=
  (s.axesP I).inf.ge.trans (inf_le_inf (s.low_combine h) (bar_mono (s.low_combine h)))

lemma high_total (h : X.ScaledTame d S N) : s.total d X ≤ s.B I :=
  inf_le_left.trans (s.high_combine h)

/-- Total degree cost on one side (before meeting the conjugate). -/
def loss (X : Profile M.U I) : ℝ :=
  (∑ i, (X.wt i : ℝ)) - X.degreeSum s.cost

lemma length_combine (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.combine d X) =
      algebraMap ℝ _ (s.loss X) := by
  have inf := (s.axesW I).cross (s.each active h).bottom (s.each active h).top
    (s.each dormant h).bottom (s.each dormant h).top
  rw [← add_sub_add_right_eq_sub (score.length (s.B I)) (score.length (s.combine d X))
    (score.length (s.P I)), combine]
  rw [show score.length (s.B I) + score.length (s.P I) =
      score.length (s.W active I) + score.length (s.W dormant I) by
        rw [← score.valn (s.W active I), (s.axesW I).inf, (s.axesW I).sup]]
  rw [← inf, score.valn, (s.each active h).same_size, (s.each dormant h).same_size,
    add_sub_add_comm, lengthRows, lengthRows, ← Finset.sum_add_distrib]
  rw [loss, Profile.degreeSum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change s.toll active (X.act.degree i) + s.toll dormant (X.dorm.degree i) = _
  rw [s.active_cost (h.act_le i), s.dormant_cost (h.dorm_le i), ← map_add]
  congr 1
  abel

lemma length_total (h : X.ScaledTame d S N) :
    score.length (s.B I) - score.length (s.total d X) =
      algebraMap ℝ _ (2 * s.loss X) := by
  have sup : s.combine d X ⊔ (s.combine d X).bar = s.B I :=
    (sup_le (s.high_combine h) (s.high_bar h)).antisymm
      ((s.axesP I).sup.ge.trans (sup_le_sup (s.low_combine h) (bar_mono (s.low_combine h))))
  rw [two_mul, map_add, ← s.length_combine h, total,
    ← add_sub_add_right_eq_sub _ _ (score.length (s.B I)), ← sup,
    add_comm (score.length (_ ⊓ _)), score.valn, bar_length, add_sub_add_comm]

lemma total_zero (h : X.ScaledTame d S N) (h0 : s.loss X = 0) :
    s.total d X = s.B I := by
  apply score.eq_of_le (s.high_total h)
  rw [← sub_nonpos, s.length_total h, h0, mul_zero, map_zero]

/-! ## Morphisms -/

section Hom

variable {z : Matrix J I (UltraGerm M.U ℤ)}
local notation "φ" => d.turn X.wt Y.wt (z.map (glow M.U))

lemma push_total_le
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.ScaledArrow d S Y z) (hr : RealEntries φ) :
    (wire M φ).push (s.total d X) ≤ s.total d Y := by
  have hc : (wire M φ).push (s.combine d X) ≤ s.combine d Y := by
    rw [combine, combine, RankAdjunction.push_sup]
    exact sup_le_sup
      ((s.each active hX).push_le (s.each active hY) (active.arrow_scaled s.mid h))
      ((s.each dormant hX).push_le (s.each dormant hY) (dormant.arrow_scaled s.mid h))
  unfold total
  refine le_inf (((wire M φ).push_mono inf_le_left).trans hc)
    (((wire M φ).push_mono inf_le_right).trans ?_)
  rw [bar_push hr]
  exact bar_mono hc

lemma push_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Surj M.K S Y z) (hr : RealEntries φ) :
    (wire M φ).push (s.total d X) = s.total d Y := by
  have ha := h.toArrow.dial d
  have ho : Onto φ := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.section_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M φ).push (s.combine d X) = s.combine d Y := by
    have he (m : Mode) := (s.each m hX).push_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) ho (m.section_scaled s.mid d h)
    rw [combine, RankAdjunction.push_sup, he, he]
    rfl
  have hm := (s.axesP I).map_inf (wire M φ).push_mono (wire M φ).push_sup
    (by
      rw [ho.repeat_push s.foot_maxwell, ho.repeat_push (s.maxwell 0),
        bar_push hr, ho.repeat_push (s.maxwell N)]
      exact s.axesP J)
    (s.low_combine hX) (s.high_combine hX) (bar_mono (s.low_combine hX)) (s.high_bar hX)
  rw [total, total, hm, bar_push hr, hc]

lemma pull_total
    (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (h : X.Inj M.K S Y z) (hr : RealEntries φ) :
    (wire M φ).pull (s.total d Y) = s.total d X := by
  have ha := h.toArrow.dial d
  have hi : Into φ := by
    obtain ⟨a,_,f,e,hf⟩ := dormant.retract_scaled s.mid d h
    rw [shade, one_smul] at e
    exact ⟨ha.bound,f,hf.bound,e⟩
  have hc : (wire M φ).pull (s.combine d Y) = s.combine d X := by
    have he (m : Mode) := (s.each m hX).pull_eq (s.each m hY)
      (m.arrow_scaled s.mid ha) hi (m.retract_scaled s.mid d h)
    have hm := (s.axesW J).map_sup (wire M φ).pull_mono (wire M φ).pull_inf
      (by
        rw [hi.repeat_pull (s.maxwell N), hi.repeat_pull (s.maxwell 0),
          hi.repeat_pull (s.axis_maxwell active), hi.repeat_pull (s.axis_maxwell dormant)]
        exact s.axesW I)
      (s.each active hY).bottom (s.each active hY).top
      (s.each dormant hY).bottom (s.each dormant hY).top
    rw [combine, combine, hm, he, he]
  rw [total, total, RankAdjunction.pull_inf, pull_bar hr, hc]

end Hom

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
end
end

end

/-!
# Interpolation of frame images

Intersect an interpolating family with one component of a split filtration, apply a constant
matrix and take the join with a fixed object. These operations preserve one-sided
interpolation inequalities. Constancy of length then gives interpolation for the resulting
family.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth Specialization
open BoundedObject BoundedObject.MatrixLaws Mode
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}
variable [MatrixLaws M] {S : LogScale M.U} {N : ℕ}
variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace SplitFiltration

variable (s : SplitFiltration M S N)

/-- HorizontalDisc interpolation input. -/
def DiscMotion : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I),
    Disc (fun z =>
      ((wire M (b.see z).val).push (lineup fun i => s.p (b.degree i))).val)

variable (m : Mode)

lemma moving {e : I → ℕ} (he : ∀ i, e i ≤ N)
    {g : GL I (UltraGerm M.U ℂ)} (hg : M.K.log.Guard .sub g) :
    (wire M g.val).push (s.rowsAt m e) =
      (wire M g.val).push (lineup fun i => s.p (e i)) ⊓ s.W m I ∧
    score.length ((wire M g.val).push (s.rowsAt m e)) = score.length (s.rowsAt m e) := by
  have hi : Into g.val := ⟨hg.val, _, hg.rev, Units.inv_mul _⟩
  have ho : Onto g.val := ⟨hg.val, _, hg.rev, Units.mul_inv _⟩
  constructor
  · rw [rowsAt_eq, ← RankAdjunction.push_proj, hi.repeat_pull (s.axis_maxwell _)]
  · have low := (wire M g.val).push_mono (s.lowRows m he)
    rw [ho.repeat_push (s.maxwell _)] at low
    have h := (wire M g.val).rank (s.rowsAt m e) (s.P I)
    rwa [hi.repeat_pull (s.maxwell _), score.gap low, score.gap (s.lowRows m he),
      sub_left_inj] at h

lemma moving_disc (hr : s.DiscMotion) (b : HorizontalDisc M.U I) (he : ∀ i, b.degree i ≤ N) :
    Disc (fun z => ((wire M (b.see z).val).push (s.rowsAt m b.degree)).val) := by
  have h (z) := s.moving m he (b.guard M.K.log z)
  have hs := (hr b).superDisc.inf (Disc.const (s.W m I).band).superDisc
  refine (hs.congr (fun z => ?_)).disc (a := score.length (s.rowsAt m b.degree)) (fun z => ?_)
  · exact congrArg BoundedObject.val (h z).1.symm
  · exact (h z).2

variable {d : WeightScale M.K}

/-- Freedom of adapted basis for the imprint formula. -/
lemma individually_eq
    {X : Profile M.U I} (hX : X.ScaledTame d S N)
    (e : I → ℕ) (he : (m.frame X).degree = e)
    (C g : GL I (UltraGerm M.U ℂ))
    (halign : PreservesFlag e e ((m.frame X).coor * (C * g).val))
    (C' : GL I (UltraGerm M.U ℂ)) (hC' : (d.D X.wt)⁻¹ * C = C')
    {a : ℝ} (ha : m.Ready M.K S a C')
    (hg : M.K.log.Guard .sub g) :
    s.individually d m X = s.P I ⊔
      (wire M (m.shade S a • C'.val)).push
        ((wire M g.val).push (s.rowsAt m e)) := by
  let F : Frame I (UltraGerm M.U ℂ) := ⟨e,C' * g⟩
  have hd : (m.scaled d X).degree = F.degree := he
  have hF : s.FrameImage m F (s.imageAt m F a) :=
    ⟨hd ▸ m.degree_le hX,a,ha.perturb hg,rfl⟩
  have harr : F.Arrow (m.scaled d X) 1 := by
    rw [Frame.Arrow, hd, Frame.Twist, Matrix.mul_one]
    change PreservesFlag e e (((d.dress X.wt (m.frame X).basis)⁻¹).val * (C' * g).val)
    rw [← hC', ← WeightScale.dress_inv, WeightScale.dress,
      ← Units.val_mul, mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel_left,
      Units.val_mul, Units.val_mul]
    exact (d.keeps X.wt e).inv.mul halign
  have hx := s.each m hX
  rw [← hF.eq_of_le hx (hF.le hx (.strict LogScale.All.sub_one harr)) hd.symm,
    imageAt, ← RankAdjunction.comp_push, ← wire_mul ha.2.1 hg.val, Matrix.smul_mul]
  rfl

variable {X : DiscPoints ι → Profile M.U I}

lemma individually_sub (hr : s.DiscMotion) (h : Interpolable d S N X) :
    SubDisc (fun z => (s.individually d m (X z)).val) := by
  let z₀ : DiscPoints ι := still ι
  obtain ⟨b,C,hb,a,ha⟩ : ∃ (b : HorizontalDisc M.U I) (C : GL I (UltraGerm M.U ℂ)),
      b.Align C (fun z => m.frame (X z)) ∧
      ∃ a, m.Ready M.K S a ((d.D (X z₀).wt)⁻¹ * C) := by
    cases m
    · obtain ⟨b,C,hC,hb⟩ := h.act
      exact ⟨b,C,hb,(ready_active s.mid
        (((d.mild_D _).inv.stepUp s.mid.lower).toMild.mul hC)).exists⟩
    · obtain ⟨b,C,hC,hb⟩ := h.dorm
      exact ⟨b,C,hb,1, ready_dormant (hC _) one_pos⟩
  have hd : ∀ i, b.degree i ≤ N := by
    rw [← hb.degree z₀]
    exact m.degree_le (h.tame _)
  let C' := (d.D (X z₀).wt)⁻¹ * C
  have hmove := s.moving_disc m hr b hd
  have hpush := hmove.subDisc.back (MatrixBounds.q_quasi (M := M) (m.shade S a • C'.val))
  refine ((Disc.const (s.P I).band).subDisc.sup hpush).congr (fun z => ?_)
  exact congrArg BoundedObject.val (s.individually_eq m (h.tame z)
    _ (hb.degree z) C _ (hb.coor z)
    C' (by rw [h.wt z z₀]) ha (b.guard _ z)).symm

lemma loss_const (h : Interpolable d S N X) (z z' : DiscPoints ι) :
    s.loss (X z) = s.loss (X z') := by
  obtain ⟨_,_,_,ha⟩ := h.act
  obtain ⟨_,_,_,hd⟩ := h.dorm
  unfold loss Profile.degreeSum
  rw [h.wt z z', ha.degree z, ha.degree z', hd.degree z, hd.degree z']

lemma combine_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.combine d (X z)).val) := by
  have hs : SubDisc (fun z => (s.combine d (X z)).val) :=
    (s.individually_sub active hr h).sup (s.individually_sub dormant hr h)
  refine hs.disc (a := score.length (s.combine d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_combine (h.tame _), s.length_combine (h.tame _),
    s.loss_const h z (still ι)]

lemma total_disc (hr : s.DiscMotion) (h : Interpolable d S N X) :
    Disc (fun z => (s.total d (X z)).val) := by
  have hc := s.combine_disc hr h
  have hs : SuperDisc (fun z => (s.total d (X z)).val) :=
    hc.superDisc.inf (hc.relabel (.addEquiv (fun _ => ComplexDigits.bar ..))).superDisc
  refine hs.disc (a := score.length (s.total d (X (still ι)))) (fun z => ?_)
  apply (sub_right_inj (a := score.length (s.B I))).mp
  rw [length_val, s.length_total (h.tame _), s.length_total (h.tame _),
    s.loss_const h z (still ι)]

end SplitFiltration

/-! ## From a signal to split scenes -/

/-- All scene properties needed for the cut and construction of
`Measurement`. -/
structure SplitFiltration.RegularSplit (s : SplitFiltration M S N) (η : ℝ) : Prop where
  zero : (s.p 0).val = FullRegister.marker M Unit
  resolved : Signs.Resolved s.foot.val (s.p 0).val
  ripple : s.DiscMotion
  inc : ∀ j < N, s.cost (j+1) - s.cost j ∈ Set.Icc η 1

variable {β' η : ℝ}

lemma ActiveFiltration.exists_regularSplit (l : ActiveFiltration M β' η) (h' : β' < 1) (N : ℕ) :
    ∃ bad : Set ℝ, bad.Countable ∧
      ∀ β, ∀ lo : 0 < β, β < β' → β ∉ bad →
        ∃ s : SplitFiltration M (M.K.pow β lo) N, s.RegularSplit η := by
  let p (j : ℕ) : BoundedObject M Unit := ⟨l.p j,l.band j⟩
  have anti : Antitone p := fun _ _ h => l.anti h
  have maxwell (j) : (p j).Maxwell := maxwell_iff.mpr (l.maxwell _)
  have degree (n : ℕ) : score.length (p 0) - score.length (p n) = n := by
    rw [← Finset.sum_range_sub' (fun i => score.length (p i))]
    exact (Finset.sum_congr rfl fun i _ => l.cost i).trans (by simp)
  have le := anti (Nat.zero_le N)
  obtain ⟨bad,hbad,hgen⟩ := generic_fitting (maxwell N) (maxwell 0) le
    (c := N) (by rw [score.gap le, degree, map_natCast])
  refine ⟨bad, hbad, fun β lo lt hβ => ?_⟩
  obtain ⟨i,j,hfit⟩ := hgen _ lo (lt.trans h') hβ
  let s : SplitFiltration M (M.K.pow β lo) N := {
    mid := IntermediateScale.pow _ lo (lt.trans h'), p, anti, degree, maxwell, tight := l.tight
    axis := fun | .active => i | .dormant => j
    transv n := BoundedObject.ext (l.transverse n), fitting ha := hfit _ ha }
  refine ⟨s,l.zero,l.resolved N,fun b => l.disc b,fun n hn => ⟨?_,s.inc_le hn⟩⟩
  obtain ⟨t,ht,ht'⟩ := LogScale.pow_shade_factor (K := M.K) lo h' lt 1 one_pos
  refine (algebraMap_le_algebraMap (β := RealGerm M.U)).1 (le_trans ?_ (s.inc_lower hn ht))
  rw [← ht', ← D_val]
  exact l.active (lo.trans lt) n

/-! ## Helpers toward the cut -/

open WeightCut

omit [StateSpace.Facts] in
lemma realEntries_dyadic {u : Ultrafilter ι} (K : LogScale u) (w : I → ℕ) (v : J → ℕ)
    (z : ι → Matrix J I ℤ) :
    RealEntries ((dial K).turn w v ((matrixGerm u z).map (glow u))) := by
  intro j i
  rw [turn_entry 0 K 0]
  let r (e : ℕ) (k : ι) := start 0 e (K.height k) 0
  refine ⟨fun k => (z k j i : ℝ) * (2 ^ r (w i) k / 2 ^ r (v j) k), ?_⟩
  push_cast
  rfl

namespace SplitFiltration

variable (s : SplitFiltration M S N) (d : WeightScale M.K)

lemma lamp :
    s.total d (paired (fun _ : I => 0) 1) = s.B I := by
  refine s.total_zero (paired_tame s.mid (fun _ => Nat.zero_le _) ?_) ?_
  · rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · rw [loss, paired_degreeSum]
    simp [paired]

lemma size_after (R : ℕ) {X : Profile M.U I} (h : X.ScaledTame d S N)
    (y : RealGerm M.U)
    (hgap :
      algebraMap ℝ _ (2 * ∑ i, ((R : ℝ) + (X.wt i : ℝ))) - y =
        score.length (s.B I) - score.length (s.total d X)) :
    y = algebraMap ℝ _ (2 * ((R : ℝ) * Fintype.card I + X.degreeSum s.cost)) := by
  rw [s.length_total h] at hgap
  rw [← sub_eq_of_eq_add (sub_eq_iff_eq_add'.mp hgap), ← map_sub, ← mul_sub, loss,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (R : ℝ), sub_sub_eq_add_sub, add_sub_right_comm,
    add_sub_cancel_right]

end SplitFiltration

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
