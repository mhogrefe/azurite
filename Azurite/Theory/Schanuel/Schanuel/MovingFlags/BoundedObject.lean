/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MovingFlags/BoundedObject.lean`),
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
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Products

set_option linter.all false -- as in the upstream build

section

/-!
# Fitting decomposition in a modular lattice

A `RankAdjunction` relates the rank defects of an image and a preimage. On an invariant
interval, equality of the images of an endomorphism and its square gives complementary image
and kernel. Invariant elements split along this pair.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-! ## Mixed joins -/

variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]

/-- Two axes `i, j` spanning an interval from base `p` to top `b`. -/
structure Axes (p b i j : X) : Prop where
  inf : i ⊓ j = p
  sup : i ⊔ j = b

namespace Axes

variable {p b i j x y : X}

lemma symm (a : Axes p b i j) : Axes p b j i :=
  ⟨(inf_comm ..).trans a.inf, (sup_comm ..).trans a.sup⟩

lemma low (a : Axes p b i j) : p ≤ i := a.inf ▸ inf_le_left

lemma high (a : Axes p b i j) : i ≤ b := a.sup ▸ le_sup_left

lemma cross (a : Axes p b i j) (hx : p ≤ x) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) : x ⊓ y = p :=
  (show x ⊓ y ≤ p from (inf_le_inf hxi hyj).trans_eq a.inf).antisymm (le_inf hx hy)

variable [IsModularLattice X] [IsModularLattice Y]

lemma weave (a : Axes p b i j) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) :
    (x ⊔ j) ⊓ (i ⊔ y) = x ⊔ y := by
  rw [sup_inf_assoc_of_le _ (hxi.trans le_sup_left),
      inf_comm, sup_comm i, sup_inf_assoc_of_le _ hyj,
      a.inf, sup_eq_left.mpr hy]

lemma map_sup_axis (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) :
    f (x ⊔ j) = f x ⊔ f j := by
  calc
    _ = (f j ⊔ f i) ⊓ f (x ⊔ j) := by
      rw [a'.symm.sup, inf_eq_right.mpr
        (mono (sup_le (hxi.trans a.high) a.symm.high))]
    _ = _ := by
      rw [sup_inf_assoc_of_le _ (mono le_sup_right), inf_comm,
          ← hf, sup_inf_assoc_of_le _ hxi, a.symm.inf, sup_eq_left.mpr hx, sup_comm]

lemma map_sup (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) (hy : p ≤ y) (hyj : y ≤ j) :
    f (x ⊔ y) = f x ⊔ f y := by
  rw [← a.weave hxi hy hyj, hf, a.map_sup_axis mono hf a' hx hxi,
      sup_comm i, a.symm.map_sup_axis mono hf a'.symm hy hyj, sup_comm (f y)]
  exact a'.weave (mono hxi) (mono hy) (mono hyj)

lemma map_inf (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hix : i ≤ x) (hx : x ≤ b) (hjy : j ≤ y) (hy : y ≤ b) :
    f (x ⊓ y) = f x ⊓ f y :=
  map_sup (X := Xᵒᵈ) (Y := Yᵒᵈ) (p := b) (b := p) (i := i) (j := j)
    ⟨a.sup,a.inf⟩ mono.dual hf ⟨a'.sup,a'.inf⟩ hx hix hy hjy

end Axes

/-! ## Length and defect -/

/-- Length score for an ordered lattice. Strict increase and valuation.
We don't build modularity into it. -/
structure Score (X H : Type*) [Lattice X] [AddCommGroup H] [PartialOrder H] where
  length : X → H
  strict : StrictMono length
  valn (x y : X) :
    length (x ⊔ y) + length (x ⊓ y) = length x + length y

variable {H : Type*} [AddCommGroup H] [PartialOrder H]

namespace Score

variable (s : Score X H) {x y : X}

def D (x y : X) : H := s.length (x ⊔ y) - s.length y

lemma join (x y : X) : s.D x y = s.length (x ⊔ y) - s.length y := rfl

lemma meet (x y : X) : s.D x y = s.length x - s.length (x ⊓ y) :=
  sub_eq_sub_iff_add_eq_add.mpr (s.valn _ _)

lemma mono : Monotone s.length := s.strict.monotone

lemma eq_of_le (h : x ≤ y) (h' : s.length y ≤ s.length x) : x = y :=
  by_contra fun hn => (s.strict (h.lt_of_ne hn)).not_ge h'

lemma zero : s.D x y = 0 ↔ x ≤ y := by
  rw [s.join, sub_eq_zero]
  exact ⟨fun h => sup_eq_right.mp (s.eq_of_le le_sup_right h.le).symm,
    fun h => congrArg _ (sup_eq_right.mpr h)⟩

lemma gap (h : y ≤ x) : s.D x y = s.length x - s.length y := by
  rw [s.join, sup_eq_left.mpr h]

lemma D_join (x y : X) : s.D (y ⊔ x) y = s.D x y := by
  rw [s.gap le_sup_left, sup_comm]; rfl

lemma D_meet (x y : X) : s.D x (x ⊓ y) = s.D x y := by
  rw [s.gap inf_le_left, s.meet]

variable [IsOrderedAddMonoid H]

lemma D_mono (h : x ≤ y) (z : X) : s.D x z ≤ s.D y z :=
  sub_le_sub_right (s.mono (sup_le_sup h le_rfl)) _

lemma D_anti (h : x ≤ y) (z : X) : s.D z y ≤ s.D z x := by
  rw [s.meet, s.meet]
  exact sub_le_sub_left (s.mono (inf_le_inf le_rfl h)) _

lemma eq_of_gap (h : x ≤ y) {p : X} (hp : p ≤ x)
    (h' : s.D y p ≤ s.D x p) : x = y := by
  rw [s.gap (hp.trans h), s.gap hp] at h'
  exact s.eq_of_le h ((sub_le_sub_iff_right _).mp h')

end Score

/-- Pair of adjoint arrows satisfying the rank identity. -/
structure RankAdjunction (s : Score X H) (t : Score Y H) where
  push : X → Y
  pull : Y → X
  rank (x : X) (y : Y) : t.D (push x) y = s.D x (pull y)

variable {s : Score X H} {t : Score Y H} {u : Score Z H}

namespace RankAdjunction

def one (s : Score X H) : RankAdjunction s s :=
  ⟨id,id, fun _ _ => rfl⟩

def comp (f : RankAdjunction t u) (g : RankAdjunction s t) : RankAdjunction s u :=
  ⟨fun x => f.push (g.push x), fun y => g.pull (f.pull y),
   fun _ _ => (f.rank ..).trans (g.rank ..)⟩

lemma one_push (x : X) : (one s).push x = x := rfl
lemma one_pull (x : X) : (one s).pull x = x := rfl
lemma comp_push (f : RankAdjunction t u) (g : RankAdjunction s t) (x : X) :
    (f.comp g).push x = f.push (g.push x) := rfl
lemma comp_pull (f : RankAdjunction t u) (g : RankAdjunction s t) (z : Z) :
    (f.comp g).pull z = g.pull (f.pull z) := rfl

variable (f : RankAdjunction s t)

lemma adj {x : X} {y : Y} : f.push x ≤ y ↔ x ≤ f.pull y := by
  rw [← t.zero, f.rank, s.zero]

lemma gc : GaloisConnection f.push f.pull := fun _ _ => f.adj

lemma unit (x : X) : x ≤ f.pull (f.push x) := f.adj.mp le_rfl

lemma counit (y : Y) : f.push (f.pull y) ≤ y := f.adj.mpr le_rfl

lemma ext {f g : RankAdjunction s t} (h : ∀ x, f.push x = g.push x) : f = g := by
  have k : f.pull = g.pull := funext (fun _ => f.gc.u_unique g.gc h)
  have := funext h
  cases f; cases g; cases this; cases k; rfl

lemma push_mono : Monotone f.push := f.gc.monotone_l

lemma pull_mono : Monotone f.pull := f.gc.monotone_u

lemma push_sup (x y : X) : f.push (x ⊔ y) = f.push x ⊔ f.push y :=
  f.gc.l_sup

lemma pull_inf (x y : Y) : f.pull (x ⊓ y) = f.pull x ⊓ f.pull y :=
  f.gc.u_inf

variable [IsOrderedAddMonoid H]

lemma push_le (x y : X) : t.D (f.push x) (f.push y) ≤ s.D x y :=
  (f.rank ..).trans_le (s.D_anti (f.unit y) x)

lemma push_proj (x : X) (y : Y) :
    f.push (x ⊓ f.pull y) = f.push x ⊓ y := by
  refine t.eq_of_le (le_inf (f.push_mono inf_le_left) (f.adj.mpr inf_le_right)) ?_
  have h := f.push_le x (x ⊓ f.pull y)
  rw [s.D_meet, ← f.rank, t.gap (f.push_mono inf_le_left), t.meet] at h
  exact (sub_le_sub_iff_left _).mp h

end RankAdjunction

/-- Sweep all the way across an interval, modulo its lower endpoint. -/
structure RankAdjunction.Reaches (f : RankAdjunction s s) (p i : X) : Prop where
  low : f.push p ≤ p
  sweeps : p ⊔ f.push i = i

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma le (h : f.Reaches p i) : p ≤ i := le_sup_left.trans_eq h.sweeps

lemma high (h : f.Reaches p i) : f.push i ≤ i := le_sup_right.trans_eq h.sweeps

lemma no_kernel (h : f.Reaches p i) : i ⊓ f.pull p = p := by
  have hp : p ≤ i ⊓ f.pull p := le_inf h.le (f.adj.mp h.low)
  have r := (s.D_join (f.push i) p).trans (f.rank i p)
  rw [h.sweeps, s.gap h.le, s.meet] at r
  exact (s.eq_of_le hp (sub_right_inj.mp r).ge).symm

lemma gap (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i) :
    s.D (p ⊔ f.push x) p = s.D x p := by
  have hx' : x ⊓ f.pull p = p :=
    ((inf_le_inf hxi le_rfl).trans_eq h.no_kernel).antisymm (le_inf hx (f.adj.mp h.low))
  rw [s.D_join, f.rank, s.meet, hx', s.gap hx]

variable [IsOrderedAddMonoid H]

lemma recover (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) : p ⊔ f.push x = x :=
  s.eq_of_gap (sup_le hx hs) le_sup_left (h.gap hx hxi).ge

lemma strip (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) {y : X} (hyi : y ≤ i)
    (hy : f.push y ≤ x) : y ≤ x := by
  have h1 : x ≤ i ⊓ f.pull x := le_inf hxi (f.adj.mp hs)
  refine (le_inf hyi (f.adj.mp hy)).trans_eq (Eq.symm (s.eq_of_gap h1 hx ?_))
  rw [← h.gap (hx.trans h1) inf_le_left]
  exact s.D_mono (sup_le hx (f.adj.mpr inf_le_right)) p

end RankAdjunction.Reaches

/-- Stable image hypotheses. `j` is the kernel and `i` the image, stable
after squaring; all relative to interval `[p,b]`. -/
structure RankAdjunction.Fitting (f : RankAdjunction s s) (p b i j : X) : Prop where
  le : p ≤ b
  low : f.push p ≤ p
  high : f.push b ≤ b
  image_eq : p ⊔ f.push b = i
  kernel_eq : b ⊓ f.pull p = j
  square : p ⊔ f.push (f.push b) = i

namespace RankAdjunction.Fitting

variable {p b i j x : X} {f : RankAdjunction s s}

lemma reach (h : f.Fitting p b i j) : f.Reaches p i := by
  refine ⟨h.low, ?_⟩
  calc
    _ = p ⊔ f.push (p ⊔ f.push b) := by rw [h.image_eq]
    _ = i := by rw [f.push_sup, ← sup_assoc, sup_eq_left.mpr h.low, h.square]

lemma kills (h : f.Fitting p b i j) : f.push j ≤ p :=
  f.adj.mpr (h.kernel_eq ▸ inf_le_right)

lemma i_le (h : f.Fitting p b i j) : i ≤ b := h.image_eq ▸ sup_le h.le h.high

lemma inf (h : f.Fitting p b i j) : i ⊓ j = p := by
  rw [← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr h.i_le]
  exact h.reach.no_kernel

variable [IsOrderedAddMonoid H]

lemma active (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    p ⊔ f.push x = x ⊓ i := by
  refine le_antisymm (le_inf (sup_le hp hs) ?_) ?_
  · exact (sup_le_sup le_rfl (f.push_mono hb)).trans_eq h.image_eq
  · calc
      _ = p ⊔ f.push (x ⊓ i) :=
        (h.reach.recover (le_inf hp h.reach.le) inf_le_right
          (le_inf ((f.push_mono inf_le_left).trans hs)
            ((f.push_mono inf_le_right).trans h.reach.high))).symm
      _ ≤ _ := sup_le_sup le_rfl (f.push_mono inf_le_left)

/-- Fitting splitting of every stable subobject. -/
lemma axes_of_self (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    Axes p x (x ⊓ i) (x ⊓ j) := by
  have hd : (x ⊓ i) ⊓ (x ⊓ j) = p := by
    rw [← inf_assoc, inf_eq_left.mpr inf_le_left, inf_assoc, h.inf, inf_eq_right.mpr hp]
  refine ⟨hd,s.eq_of_le (sup_le inf_le_left inf_le_left) ?_⟩
  have hr : s.D (x ⊓ i) p = s.D x j := by
    rw [← h.active hp hb hs, s.D_join, f.rank, s.meet, s.meet,
      ← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr hb]
  have hr' : s.D (x ⊓ i) (x ⊓ j) = s.D x j := by
    rw [← hr, s.meet, hd, s.gap (le_inf hp h.reach.le)]
  rw [s.join, s.meet] at hr'
  exact (sub_left_inj.mp hr').ge

lemma axes (h : f.Fitting p b i j) : Axes p b i j := by
  have hj : j ≤ b := h.kernel_eq ▸ inf_le_left
  simpa only [inf_eq_right.mpr h.i_le, inf_eq_right.mpr hj] using
    h.axes_of_self h.le le_rfl h.high

end RankAdjunction.Fitting

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma one (hle : p ≤ i) : (RankAdjunction.one s).Reaches p i :=
  ⟨le_rfl,sup_eq_right.mpr hle⟩

lemma of_comp_right (g : RankAdjunction s s)
    (hr : (f.comp g).Reaches p i)
    (h₀ : f.push p ≤ p) (h₁ : f.push i ≤ i) (h₂ : g.push i ≤ i) :
    f.Reaches p i :=
  ⟨h₀,(sup_le hr.le h₁).antisymm
    (hr.sweeps.ge.trans (sup_le_sup le_rfl (f.push_mono h₂)))⟩

end RankAdjunction.Reaches

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
end
end

end

/-!
# The lattice of bounded states

States bounded between levels zero and one form a modular lattice with a length valuation.
Matrix images and preimages define a rank adjunction. `MatrixLaws` records how these maps
interact with composition, conjugation and scalar multiplication.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}

structure BoundedObject (M : DigitScale ι) (I : Type) [Fintype I] [DecidableEq I] where
  val : FullRegister M I
  band : val.Band 0 1

variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace BoundedObject

lemma ext {x y : BoundedObject M I} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : LE (BoundedObject M I) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (BoundedObject M I) := ⟨fun x y => x.val < y.val⟩
instance : Max (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.sup y.band⟩⟩
instance : Min (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.inf y.band⟩⟩

instance : Lattice (BoundedObject M I) :=
  Function.Injective.lattice val (@ext _ _ _ _ _ _) Iff.rfl
    Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice (BoundedObject M I) where
  sup_inf_le_assoc_of_le {_} b {_} h := IsModularLattice.sup_inf_le_assoc_of_le b.val h

def score : Score (BoundedObject M I) (RealGerm M.U) where
  length x := x.val.length
  strict := fun _ _ h => LimitState.length_strictMono h
  valn x y := (add_comm ..).trans (LimitState.valuation x.val y.val)

lemma length_val (x : BoundedObject M I) : x.val.length = score.length x := rfl

lemma D_val (x y : BoundedObject M I) : x.val.D y.val = score.D x y :=
  LimitState.D_via_sup x.val y.val

class MatrixBounds (M : DigitScale ι) : Prop where
  q_quasi {I J : Type} [Finite I] [Finite J] (g : Matrix J I (UltraGerm M.U ℂ)) :
    M.toScale.QuasiAdditive (Register.q M.width g)
  lineup_band {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (Register.lineup (fun i => (x i).val)).Band 0 1

section Basic
variable [MatrixBounds M]

def lineup (x : I → BoundedObject M Unit) : BoundedObject M I :=
  ⟨_, MatrixBounds.lineup_band x⟩

def repeatAt (x : BoundedObject M Unit) (I : Type) [Fintype I] [DecidableEq I] : BoundedObject M I :=
  lineup (fun _ => x)

omit [MatrixBounds M] in
def bar (x : BoundedObject M I) : BoundedObject M I :=
  ⟨_, Register.band_conj x.band⟩

private lemma rank {B : ScaledFamily ι} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {f : ∀ i, Y i → X i} (hf : B.QuasiAdditive f) {x : LimitState B X} {y : LimitState B Y}
    (hx : x.Band 0 1) (hy : y.Band 0 1) :
    (LimitState.back f 0 x).D y = x.D (LimitState.forward f 1 y) :=
  le_antisymm
    ((LimitState.D_anti_right ((LimitState.map_forward hf 1 y).back_le hy.lower) _).trans (LimitState.D_back hf ..))
    ((LimitState.D_mono_left ((LimitState.map_back hf 0 x).le_forward hx.upper) _).trans (LimitState.D_forward hf ..))

def wire (M : DigitScale ι) [MatrixBounds M] (g : Matrix J I (UltraGerm M.U ℂ)) :
    RankAdjunction (score (M := M) (I := I)) (score (I := J) (M := M)) where
  push x := ⟨Register.push g x.val, x.band.back (MatrixBounds.q_quasi g)⟩
  pull y := ⟨Register.pull g y.val, y.band.forward (MatrixBounds.q_quasi g)⟩
  rank x y := by
    rw [← D_val, ← D_val]
    exact rank (MatrixBounds.q_quasi g) x.band y.band

def shaft (M : DigitScale ι) [MatrixBounds M] (I : Type) [Fintype I] [DecidableEq I] (z : UltraGerm M.U ℂ) :
    RankAdjunction (score (M := M) (I := I)) (score (I := I) (M := M)) :=
  wire M (z • 1)

/-- Maxwell axiom on a single panel. -/
def Maxwell (x : BoundedObject M I) : Prop :=
  ∀ z : UltraGerm M.U ℂ, M.K.log.Sub z → (shaft M I z).push x ≤ x

lemma wire_le {g : Matrix J I (UltraGerm M.U ℂ)} {x : BoundedObject M I} {y : BoundedObject M J} :
    (wire M g).push x ≤ y ↔ Register.Arrow g x.val y.val :=
  (LimitState.back_le (MatrixBounds.q_quasi g)).trans (and_iff_right y.band.lower)

lemma maxwell_iff {x : BoundedObject M I} : x.Maxwell ↔ Register.Maxwell M x.val :=
  by rw [Register.maxwell_iff]; exact forall₂_congr (fun _ _ => wire_le)

lemma wire_push_val (g : Matrix J I (UltraGerm M.U ℂ)) (x : BoundedObject M I) :
    ((wire M g).push x).val = Register.push g x.val := rfl

omit [MatrixBounds M] in
lemma bar_val (x : BoundedObject M I) : x.bar.val = Register.conj x.val := rfl

lemma lineup_val (x : I → BoundedObject M Unit) :
    (lineup x).val = Register.lineup fun i => (x i).val := rfl

end Basic

lemma bar_length (x : BoundedObject M I) : score.length x.bar = score.length x :=
  Register.length_conj x.val

lemma bar_mono {x y : BoundedObject M I} (h : x ≤ y) : x.bar ≤ y.bar :=
  Register.conj_mono (show x.val ≤ y.val from h)

lemma bar_le {x y : BoundedObject M I} : x.bar ≤ y ↔ x ≤ y.bar :=
  Register.conj_le_iff

/-- Real entries. -/
def RealEntries {I J : Type} {u : Ultrafilter ι} (g : Matrix J I (UltraGerm u ℂ)) : Prop :=
  ∀ j i, ∃ f : ι → ℝ, g j i = seqGerm u (fun k => (f k : ℂ))

class MatrixLaws (M : DigitScale ι) : Prop extends MatrixBounds M where
  wire_one {I : Type} [Fintype I] [DecidableEq I] : wire M (1 : Matrix I I _) = RankAdjunction.one _
  wire_mul {I J L : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {g : Matrix L J (UltraGerm M.U ℂ)} {h : Matrix J I (UltraGerm M.U ℂ)}
    (hg : M.Small g) (hh : M.Small h) :
    wire M (g*h) = (wire M g).comp (wire M h)
  wire_lineup {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} {x : I → BoundedObject M Unit} {y : J → BoundedObject M Unit}
    (h : ∀ i j, (shaft M Unit (g j i)).push (x i) ≤ y j) :
    (wire M g).push (lineup x) ≤ lineup y
  shaft_lineup {I : Type} [Fintype I] [DecidableEq I]
    (z : UltraGerm M.U ℂ) (x : I → BoundedObject M Unit) :
    (shaft M I z).push (lineup x) = lineup (fun i => (shaft M Unit z).push (x i))
  lineup_mono {I : Type} [Fintype I] [DecidableEq I] : Monotone (lineup (M := M) (I := I))
  lineup_length {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    score.length (lineup x) = ∑ i, score.length (x i)
  lineup_sup {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊔ lineup y = lineup fun i => x i ⊔ y i
  lineup_inf {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊓ lineup y = lineup fun i => x i ⊓ y i
  marker_lineup {I : Type} [Fintype I] [DecidableEq I] (x : BoundedObject M Unit)
    (hx : x.val = FullRegister.marker M Unit) :
    (repeatAt x I).val = FullRegister.marker M I
  bar_lineup {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (lineup x).bar = lineup (fun i => (x i).bar)
  maxwell_bar {I : Type} [Fintype I] [DecidableEq I] {x : BoundedObject M I} : x.Maxwell → x.bar.Maxwell
  bar_push {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} (hg : RealEntries g) (x : BoundedObject M I) :
    (wire M g).push x.bar = ((wire M g).push x).bar
  tight_kill {x y : BoundedObject M Unit} (hx : FullRegister.Tight x.val) (hy : FullRegister.Tight y.val)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) : (shaft M Unit z).push x ≤ y

omit [StateSpace.Facts] in
lemma shaft_small (I : Type) [DecidableEq I] {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    M.Small (z • (1 : Matrix I I (UltraGerm M.U ℂ))) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hz.mul (LogScale.All.sub_one i j)

open MatrixLaws

variable [MatrixLaws M]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma shaft_one : shaft M I 1 = RankAdjunction.one _ := by
  rw [shaft, one_smul, wire_one]

lemma shaft_mul {z t : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    shaft M I (z*t) = (shaft M I z).comp (shaft M I t) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) (shaft_small _ ht), Matrix.smul_mul, Matrix.one_mul,
    smul_smul]

lemma shaft_wire {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (hg : M.Small g) :
    (shaft M J z).comp (wire M g) = (wire M g).comp (shaft M I z) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) hg, ← wire_mul hg (shaft_small _ hz),
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

lemma pull_bar (hg : RealEntries g) (y : BoundedObject M J) :
    (wire M g).pull y.bar = ((wire M g).pull y).bar :=
  le_antisymm
    (bar_le.mp ((wire M g).adj.mp (by
      rw [bar_push hg, bar_le]
      exact (wire M g).counit _)))
    ((wire M g).adj.mp (by
      rw [bar_push hg]
      exact bar_mono ((wire M g).counit _)))

lemma repeat_mono {x y : BoundedObject M Unit} (h : x ≤ y) :
    x.repeatAt I ≤ y.repeatAt I :=
  lineup_mono (fun _ => h)

lemma repeat_bar (x : BoundedObject M Unit) :
    (x.repeatAt I).bar = x.bar.repeatAt I :=
  bar_lineup _

lemma axes_repeat {p b i j : BoundedObject M Unit} (a : Axes p b i j) :
    Axes (p.repeatAt I) (b.repeatAt I) (i.repeatAt I) (j.repeatAt I) :=
  ⟨by unfold repeatAt; rw [lineup_inf, ← a.inf],
   by unfold repeatAt; rw [lineup_sup, ← a.sup]⟩

lemma reaches_repeat {p i : BoundedObject M Unit} {z : UltraGerm M.U ℂ}
    (h : (shaft M Unit z).Reaches p i) :
    (shaft M I z).Reaches (p.repeatAt I) (i.repeatAt I) where
  low := by
    unfold repeatAt
    rw [shaft_lineup]
    exact lineup_mono (fun _ => h.low)
  sweeps := by
    unfold repeatAt
    rw [shaft_lineup, lineup_sup]
    simp_rw [h.sweeps]

namespace Maxwell

variable {x x' : BoundedObject M I} {y : BoundedObject M J}

lemma sup (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊔ x').Maxwell := by
  intro z hz
  rw [RankAdjunction.push_sup]
  exact sup_le_sup (hx z hz) (hx' z hz)

lemma inf (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊓ x').Maxwell := by
  intro z hz
  exact le_inf (((shaft M I z).push_mono inf_le_left).trans (hx z hz))
    (((shaft M I z).push_mono inf_le_right).trans (hx' z hz))

lemma push (hx : x.Maxwell) (hg : M.Small g) : ((wire M g).push x).Maxwell := by
  intro z hz
  rw [← RankAdjunction.comp_push, shaft_wire hz hg, RankAdjunction.comp_push]
  exact (wire M g).push_mono (hx z hz)

lemma pull (hy : y.Maxwell) (hg : M.Small g) : ((wire M g).pull y).Maxwell := by
  intro z hz
  rw [RankAdjunction.adj, ← RankAdjunction.comp_pull, ← shaft_wire hz hg, RankAdjunction.comp_pull]
  exact (wire M g).pull_mono ((shaft M J z).adj.mp (hy z hz))

lemma lineup {x : I → BoundedObject M Unit} (hx : ∀ i, (x i).Maxwell) : (lineup x).Maxwell := by
  intro z hz
  rw [shaft_lineup]
  exact lineup_mono (fun i => hx i z hz)

lemma monotone_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I (t*z)).push x ≤ (shaft M I z).push x := by
  rw [mul_comm, shaft_mul hz ht, RankAdjunction.comp_push]
  exact (shaft M I z).push_mono (hx t ht)

lemma anti_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I z).pull x ≤ (shaft M I (t*z)).pull x := by
  rw [shaft_mul ht hz, RankAdjunction.comp_pull]
  exact (shaft M I z).pull_mono ((shaft M I t).adj.mp (hx t ht))

variable {x : BoundedObject M Unit}

lemma repeat_push_le (hx : x.Maxwell) (hg : M.Small g) :
    (wire M g).push (x.repeatAt I) ≤ x.repeatAt J :=
  wire_lineup (fun i j => hx _ (hg j i))

end Maxwell

/-- Wire matrix with a small section. -/
structure Onto (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ g * f = 1

/-- Wire matrix with a small retraction. -/
structure Into (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ f * g = 1

lemma Onto.repeat_push (h : Onto g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).push (x.repeatAt I) = x.repeatAt J := by
  refine (hx.repeat_push_le h.small).antisymm ?_
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).push_mono (hx.repeat_push_le hf)
  rwa [← RankAdjunction.comp_push, ← wire_mul h.small hf, e, wire_one, RankAdjunction.one_push] at z

lemma Into.repeat_pull (h : Into g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).pull (x.repeatAt J) = x.repeatAt I := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.repeat_push_le h.small))
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).pull_mono ((wire M f).adj.mp (hx.repeat_push_le hf))
  rwa [← RankAdjunction.comp_pull, ← wire_mul hf h.small, e, wire_one, RankAdjunction.one_pull] at z

omit [MatrixLaws M] in
lemma realized_D {x y : BoundedObject M I} {c : ℝ} (h : score.D x y ≤ algebraMap ℝ _ c) :
    algebraMap ℝ _ (score.D x y).toReal = score.D x y := by
  have hn : algebraMap ℝ _ 0 ≤ score.D x y := by
    rw [map_zero, ← D_val]
    exact LimitState.D_nonneg ..
  rw [← D_val] at *
  unfold LimitState.D at *
  rw [← LimitState.defect_rep] at *
  exact (trim_bounded hn h).symm

end BoundedObject

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
