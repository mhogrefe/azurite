/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/BackwardExtension/Distance.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.TailBounds
public import Azurite.Theory.Schanuel.Schanuel.Growth.NormalRegister
public import Azurite.Theory.Schanuel.Schanuel.Register.ProductLaws
public import Azurite.Theory.Schanuel.Schanuel.Register.GradeLaws
public import Azurite.Theory.Schanuel.Schanuel.Return.Projection
public import Azurite.Theory.Schanuel.Schanuel.Growth.MetricSlope
public import Azurite.Theory.Schanuel.Schanuel.Signs.Basic

set_option linter.all false -- as in the upstream build

section

/-!
# Admissible states and pairs

We impose a tail estimate and normality relative to the maximal state. An admissible
pair also satisfies the return condition. These properties descend to the high bits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Return Growth.LimitState

variable {ι α β : Type} [StateSpace.Facts] [Finite α] [Finite β]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n m : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

structure AdmissibleState (x : Register M.toScaledFamily n α) : Prop where
  here : Here (anchor _ _ 1) x
  finance : UniformTail (anchor _ _ 1) x

structure AdmissiblePair (s : RotationTree ι GaussianGL → Prop) (x y : Register M.toScaledFamily n α) : Prop where
  left : AdmissibleState x
  right : AdmissibleState y
  fast : MetricFixed s (pair x y)

lemma admissibleState_iff : AdmissibleState x ↔ Here (anchor _ _ 1) x ∧ UniformTail (anchor _ _ 1) x :=
  ⟨fun h => ⟨h.here,h.finance⟩, fun h => ⟨h.1,h.2⟩⟩

lemma admissibleState_pair {y : Register M.toScaledFamily n β} : AdmissibleState (pair x y) ↔ AdmissibleState x ∧ AdmissibleState y := by
  rw [admissibleState_iff, admissibleState_iff, admissibleState_iff, ← pair_anchor, here_pair,
    Register.pair, Register.pair, finance_relabel_iff (.addEquiv _), finance_pack_iff, and_and_and_comm]

namespace AdmissibleState

lemma band (hx : AdmissibleState x) : x.Band 0 1 := hx.here.band

lemma above (hx : AdmissibleState x) (le : x ≤ y) (ht : y ≤ anchor _ _ 1) : AdmissibleState y :=
  ⟨⟨⟨zero_le_one,hx.band.lower.trans le,ht⟩,
    hx.here.normal.trans (hx.here.normal.symm.middle le ht)⟩,
    hx.finance.trans (hx.finance.symm.between_left le ht)⟩

lemma inf (hx : AdmissibleState x) (hy : AdmissibleState y) : AdmissibleState (x ⊓ y) :=
  ⟨⟨hx.band.inf hy.band, hx.here.normal.inf hy.here.normal⟩, by
      simpa only [inf_idem] using hx.finance.inf hy.finance⟩

lemma pair (hx : AdmissibleState x) {y : Register M.toScaledFamily n β} (hy : AdmissibleState y) : AdmissibleState (Register.pair x y) :=
  admissibleState_pair.mpr ⟨hx,hy⟩

lemma highBits (hx : AdmissibleState x) (h : m ≤ n) : AdmissibleState (Register.highBits m x) := by
  rw [admissibleState_iff, ← highBits_anchor h]
  refine ⟨⟨hx.band.highBits h, hx.here.normal.highBits h⟩, ?_⟩
  rw [highBits_grade h, highBits_grade h]
  exact hx.finance.gradeKernel (tile_bitsChart _)

end AdmissibleState

namespace AdmissiblePair

lemma admissibleState (h : AdmissiblePair s x y) : AdmissibleState (pair x y) := h.left.pair h.right

variable [Return.Facts]

lemma firm (h : AdmissiblePair s x y) : Firm s (pair x y) :=
  (projectionLaws M).firm_hot h.admissibleState.here h.fast

lemma inf (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : AdmissiblePair s (x ⊓ x') (y ⊓ y') :=
  ⟨h.left.inf h'.left,h.right.inf h'.right, by rw [pair_inf]; exact (h.firm.inf h'.firm).fast⟩

lemma highBits (h : AdmissiblePair s x y) (le : m ≤ n) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) :=
  ⟨h.left.highBits le,h.right.highBits le, by
    rw [← highBits_pair le]
    exact (h.firm.highBits le).fast⟩

lemma above {a b : Register M.toScaledFamily m α}
    (h : AdmissiblePair s a b) (le : m ≤ n)
    (hf : MetricFixed s (pair x y)) (hx : x.Band 0 1) (hy : y.Band 0 1)
    (ha : a ≤ Register.highBits m x) (hb : b ≤ Register.highBits m y) :
    AdmissiblePair s (Register.highBits m x) (Register.highBits m y) := by
  refine ⟨h.left.above ha (hx.highBits le).upper, h.right.above hb (hy.highBits le).upper, ?_⟩
  rw [← highBits_pair le]
  refine ((projectionLaws M).firm_highBits le hf h.fast h.admissibleState.here ?_ ?_).fast
  · exact band_pair.mpr ⟨hx,hy⟩
  · rw [highBits_pair le, pair_le_pair]
    exact ⟨ha,hb⟩

lemma pair (h : AdmissiblePair s x y) {a b : Register M.toScaledFamily n β} (k : AdmissiblePair s a b) :
    AdmissiblePair s (Register.pair x a) (Register.pair y b) :=
  ⟨h.left.pair k.left,h.right.pair k.right,(projectionLaws M).fast_pair h.fast k.fast⟩

end AdmissiblePair
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
end

end

/-!
# Directed distance under return

Recover the directed distance from the squared distance by the slope inequality and
simultaneous truncated shifts. Equality of these distances transfers resolution of
intervals.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace Growth.LimitState

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y a : LimitState B X}

/-- One-sided derivative comparison. The soft point gives the lower slope bound. -/
lemma Soft.comparison (h : Soft a x) (hx : x ≤ a) (hy : y ≤ a)
    (diff : ∀ t : ℝ, 0 < t →
      sq a x - sq a (a ⊓ shift x t) ≤ sq a y - sq a (a ⊓ shift y t)) :
    D a x ≤ D a y := by
  rw [← a.represents.D_eq x.represents, ← a.represents.D_eq y.represents]
  apply trim_gap
  intro ε hε
  change a.rep.D x.rep ≤ a.rep.D y.rep + _
  rw [a.represents.D_eq x.represents, a.represents.D_eq y.represents]
  obtain ⟨t,ht,p⟩ := h ε hε
  rw [fee_via_inf ht.le, inf_eq_right.mpr hx] at p
  exact (D_triangle ..).trans (add_le_add
    (le_of_mul_le_mul_left (((slope hx ht.le).1.trans (diff t ht)).trans
      (slope hy ht.le).2) (by positivity)) p)

end Growth.LimitState

namespace BackwardExtension

open Growth.LimitState Register Return

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}
variable {x y x' y' : Register M.toScaledFamily n α}

def Balance (M : DigitScale ι) [∀ i, (M.arena i).Buffered] (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ {n : ι → ℕ} {α : Type} [Finite α] {x y : Register M.toScaledFamily n α}, AdmissiblePair s x y →
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y

local notation "H" => anchor _ _ 1

lemma AdmissibleState.shift {t : ℝ} (hx : AdmissibleState x) (ht : 0 ≤ t) :
    AdmissibleState (H ⊓ LimitState.shift x t) :=
  hx.above (le_inf hx.band.upper (le_shift _ ht)) inf_le_left

variable [Return.Facts]

lemma AdmissiblePair.shift {t : ℝ} (h : AdmissiblePair s x y) (ht : 0 ≤ t) :
    AdmissiblePair s (H ⊓ LimitState.shift x t) (H ⊓ LimitState.shift y t) :=
  ⟨h.left.shift ht, h.right.shift ht, by
    rw [pair_inf,pair_anchor,← shift_pair]
    exact ((firm_anchor _ _).inf (h.firm.shift _)).fast⟩

variable (e : Balance M s)
include e

lemma Balance.hot (h : AdmissiblePair s x y) : D H x = D H y := by
  refine le_antisymm
    (h.left.here.normal.soft.comparison h.left.band.upper h.right.band.upper ?_)
    (h.right.here.normal.soft.comparison h.right.band.upper h.left.band.upper ?_) <;>
    exact fun _ ht => by rw [e h, e (h.shift ht.le)]

lemma Balance.length (h : AdmissiblePair s x y) : x.length = y.length := by
  have g := e.hot h
  rw [D_of_le h.left.band.upper,D_of_le h.right.band.upper] at g
  exact sub_right_injective g

lemma Balance.match_D (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') : D x x' = D y y' := by
  rw [D_via_inf,D_via_inf,e.length h,e.length (h.inf h')]

lemma Balance.le (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x ≤ x' ↔ y ≤ y' := by
  rw [LimitState.le_def, LimitState.le_def, e.match_D h h']

lemma Balance.eq (h : AdmissiblePair s x y) (h' : AdmissiblePair s x' y') :
    x = x' ↔ y = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, e.le h h', e.le h' h]

open Signs

lemma Balance.resolved {a b a' b' : FullRegister M α}
    (n0 : M.N ≤ n) (n1 : n ≤ M.width)
    (h : AdmissiblePair s (highBits n a) (highBits n b))
    (h' : AdmissiblePair s (highBits n a') (highBits n b'))
    (ha : a ≤ a') (hb : b ≤ b') :
    Resolved a a' ↔ Resolved b b' := by
  rw [resolved_iff_high ha,resolved_iff_high hb]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro c
  have w : M.width - cut M c ≤ n :=
    le_trans (fun i => Nat.sub_le_iff_le_add.mpr
      (Nat.add_le_add_left (N_le_cut M c i) (M.N i))) n0
  simpa only [highBits_highBits n1 w] using e.eq (h.highBits w) (h'.highBits w)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
