/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Shear/Switch.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Shear.Maximum
public import Azurite.Theory.Schanuel.PeriodRelations.Score.Volume
import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.all false -- as in the upstream build

section

/-!
# Inserting the shear, one site

`OffDiagonal` specifies the transition, `Tune` holds the fixed parameters
throughout a single-replication estimate together with the corresponding
layout and price scales. `quick` is our main cold-price bound for inserting
a two-temperature shear gate at one site, by contracting the cold wire
at its midpoint with a hot-score tap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

abbrev Bit := Fin 2
abbrev Quart := Bit × Bit
abbrev PairIndex := Quart × Bit

/-- Matrix unit at row (p,i), column (q,j). -/
structure OffDiagonal where
  p : Quart
  q : Quart
  i : Bit
  j : Bit
  apart : p ≠ q

theorem OffDiagonal.ne (r : OffDiagonal) : ((r.p, r.i) : PairIndex) ≠ (r.q, r.j) :=
  fun h => r.apart (congrArg Prod.fst h)

/-- Shear, parameter c. -/
def OffDiagonal.shear (r : OffDiagonal) (c : ℂ) : Matrix PairIndex PairIndex ℂ :=
  Matrix.transvection (r.p, r.i) (r.q, r.j) c

lemma OffDiagonal.shear_apply (r : OffDiagonal) (c : ℂ) (x y : PairIndex) :
    r.shear c x y = (if x = y then 1 else 0) +
      if x = (r.p,r.i) ∧ y = (r.q,r.j) then c else 0 := by
  simp only [shear, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply]
  simp only [eq_comm (a := (r.p,r.i)), eq_comm (a := (r.q,r.j))]

lemma OffDiagonal.shear_diag (r : OffDiagonal) (c : ℂ) (x : PairIndex) :
    r.shear c x x = 1 := by
  rw [shear_apply, ite_eq_left rfl, ite_eq_right (fun h => r.ne (h.1.symm.trans h.2)), add_zero]

lemma OffDiagonal.shear_ne (r : OffDiagonal) (c : ℂ) : r.shear c ≠ 0 := by
  intro e
  have h := r.shear_diag c default
  rw [e, Matrix.zero_apply] at h
  exact zero_ne_one h

lemma OffDiagonal.shear_zero (r : OffDiagonal) : r.shear 0 = 1 := by
  simp [shear, Matrix.transvection]

def pair (u v : Plane) (X Y : Type) : Layout Plane (X × Y) :=
  (Layout.atom u X).prod (.atom v Y)

lemma fee_pair {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    {v : Profile} (ht : v.Tight) (a b c d : Plane) :
    fee v ((pair a b X Y).prod (pair c d X Y)) (vec (1 : Matrix (X × Y) (X × Y) ℂ)) 0 =
      dist a c * Real.log (Fintype.card X) + dist b d * Real.log (Fintype.card Y) := by
  rw [← ht, ← ht, ← fee_one, ← fee_one,
    ← fee_mul _ (IsScore.zero _) (IsScore.zero _) (vec_ne one_ne_zero) (vec_ne one_ne_zero)]
  apply fee_equiv v (Equiv.prodProdProdComm X Y X Y)
  · exact fun _ _ _ e => ⟨⟨e.1.1,e.2.1⟩,⟨e.1.2,e.2.2⟩⟩
  · rintro ⟨⟨x,y⟩,z,w⟩
    simp [vec, Matrix.one_apply, tmul, ite_and]
    split_ifs <;> rfl
  · simp

structure Tune extends OffDiagonal where
  n : ℕ
  k : ℝ
  a : ℝ
  t : ℝ
  s : ℝ
  y : ℝ
  z : ℝ
  side : Side
  good : Good k a t n
  strike : 0 ≤ s
  gap : |y - z| ≤ 4*k*t

namespace Tune
variable (r : Tune)

def h := span r.k r.a
lemma h_pos : 0 < r.h := r.good.span_pos

def hot := loc (r.side.sign * r.h) r.y
def cold := loc (r.side.sign * r.h) r.z
def mid := loc (r.side.sign * r.h / 2) r.z

private lemma along_dist (z : ℝ) :
    dist (loc (r.side.sign * r.h) z) (wall z) = r.h := by
  simp [wall, dist_loc, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos r.h_pos]

lemma hot_dist : dist r.hot (wall r.y) = r.h := r.along_dist _
lemma cold_dist : dist r.cold (wall r.z) = r.h := r.along_dist _

lemma mid_right : dist r.mid (wall r.z) = r.h / 2 := by
  simp [mid, wall, dist_loc, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos r.h_pos]

lemma mid_left : dist r.cold r.mid = r.h / 2 := by
  simp [mid, cold, dist_loc, sub_half, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos r.h_pos]

def spot : Layout Plane (PairIndex × PairIndex) :=
  (pair r.hot r.cold _ _).prod (pair (wall r.y) (wall r.z) _ _)

def hit (x : Quart) : ℝ := if x = r.p then r.a*r.k*r.t/2 else 0

def feeze (z : PairIndex × PairIndex) : ℝ := -r.hit z.1.1 + r.hit z.2.1

lemma score : IsScore r.spot r.feeze := by
  unfold spot feeze
  refine IsScore.prod (s := fun x : PairIndex => -r.hit x.1) (t := fun x : PairIndex => r.hit x.1) ?_ ?_
  · exact IsScore.of_at (a := r.hot) fun _ _ e =>
      congrArg (fun x => -r.hit x) (e.1 rfl)
  · exact IsScore.of_at (a := wall r.y) fun _ _ e =>
      congrArg r.hit (e.1 rfl)

def base := r.h * Real.log 4 + r.h * Real.log 2
def bonus := midFee * (r.y - r.z)^2 / r.h * Real.exp (-(r.a/8)/midFee)

lemma gets : r.n * r.bonus ≤ r.h := r.good.gain r.gap

lemma card_quart : Fintype.card Quart = 4 := by simp [Quart,Bit]
lemma card_bit : Fintype.card Bit = 2 := by simp [Bit]

lemma dormant {v : Profile} (ht : v.Tight) :
    fee v r.spot (vec (r.shear 0)) r.feeze = r.base := by
  rw [r.shear_zero, fee_congr v r.score (IsScore.zero _)]
  · rw [spot, fee_pair ht, hot_dist, cold_dist, card_quart, card_bit]
    norm_num [base]
  · rintro ⟨x,y⟩ h
    simp [vec, Matrix.one_apply] at h
    subst y
    simp [feeze]

private def pen := (r.a/8)*|r.y-r.z|

private lemma tap_feeze (x y : PairIndex) (b : Bool) (h : tap r.q r.p (x.1,y.1,b) ≠ 0) :
    r.feeze (x,y) ≤ tapScore r.pen (x.1,y.1,b) := by
  cases b
  · simp [tap] at h
    simp [feeze, tapScore, h]
  · simp [tap] at h
    simp [feeze, tapScore, h.1, h.2, hit, r.apart.symm]
    unfold pen
    calc
      _ ≤ r.a/8 * (4 * r.k * r.t) :=
        mul_le_mul_of_nonneg_left r.gap (by have := r.good.a_nn; positivity)
      _ = _ := by ring

private def knob (c : ℂ) (b : Bool × Bit × Bit) : ℂ :=
  if b.1 then
    if b.2 = (r.i,r.j) then c else 0
  else
    if b.2.1 = b.2.2 then 1 else 0

private lemma mix (c : ℂ) (x y : PairIndex) :
    r.shear c x y = ∑ z : Bool × Bit × Bit,
      tap r.q r.p (x.1,y.1,z.1) * (if (x.2,y.2) = z.2 then 1 else 0) * r.knob c z := by
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fintype.sum_bool, add_comm, r.shear_apply]
  congr 1
  · simp [Prod.ext_iff, tap, knob, ite_and]
    split_ifs <;> rfl
  · simp only [Prod.ext_iff, tap, knob, ↓reduceIte, ite_mul, one_mul, zero_mul,
      ← ite_and]
    simp [and_assoc, and_left_comm, and_comm]

/-- Inserting a shear at arbitrary coupling. -/
lemma quick (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v) (c : ℂ) :
    fee v r.spot (vec (r.shear c)) r.feeze ≤ r.base + r.bonus := by
  let hot := tapLayout Quart r.side r.h r.y r.z
  let cold := (pair r.cold (wall r.z) Bit Bit).prod (pair r.mid r.mid Bit Bit)
  have hpen := isScore_tap Quart r.side r.h r.y r.z r.pen
  have hzip : (r.spot.prod (Layout.atom r.mid (Bool × Bit × Bit))).Local
      (hot.prod cold) (fun z => ((z.1.1.1, z.1.2.1, z.2.1),
        (z.1.1.2, z.1.2.2), z.2.2)) :=
    fun _ _ _ e =>
      ⟨⟨e.1.1.1, e.1.2.1, fun h => congrArg Prod.fst (e.2 h)⟩,
        ⟨e.1.1.2,e.1.2.2⟩,
        fun h => congrArg (fun x => x.2.1) (e.2 h),
        fun h => congrArg (fun x => x.2.2) (e.2 h)⟩
  calc
    _ ≤ fee v hot (tap r.q r.p) (tapScore r.pen) +
        fee v cold (vec (1 : Matrix (Bit × Bit) (Bit × Bit) ℂ)) 0 := by
      rw [← fee_mul v hpen (IsScore.zero cold) (tap_ne_zero _ _) (vec_ne one_ne_zero)]
      refine fee_of_rate_le (vec_ne (r.shear_ne c))
        (rate_pull_contract v (hpen.prod (IsScore.zero cold)) hzip
          (m := fun z => r.knob c z.2) ?_ ?_ ?_)
      · exact Layout.At.pure (s := r.mid) fun _ _ e => congrArg _ (e.2 rfl)
      · rintro ⟨x,y⟩
        simpa only [tmul, vec, Matrix.one_apply] using r.mix c x y
      · rintro ⟨x,y⟩ ⟨b,k⟩ h _
        simp only [Pi.zero_apply, add_zero]
        exact r.tap_feeze x y b (left_ne_zero_of_mul h)
    _ ≤ (r.h * Real.log 4 + r.bonus) +
        (dist r.cold r.mid * Real.log (Fintype.card Bit) +
        dist (wall r.z) r.mid * Real.log (Fintype.card Bit)) :=
      add_le_add
        (tap_estimate mp ht hc card_quart r.apart.symm r.side r.h r.y r.z (r.a/8)
          r.h_pos (div_nonneg r.good.a_nn (by norm_num)))
        (fee_pair ht ..).le
    _ = _ := by
      rw [mid_left, dist_comm, mid_right, card_bit, Nat.cast_ofNat, base]
      ring

end Tune

/-! ## Replication -/

abbrev QuartWord (n : ℕ) := Fin n → Quart
abbrev BinaryWord (n : ℕ) := Fin n → Bit
abbrev PairWord (n : ℕ) := QuartWord n × BinaryWord n

def wordEquiv (n : ℕ) : PairWord n ≃ (Fin n → PairIndex) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

lemma card_sun (n : ℕ) : Fintype.card (QuartWord n) = 4^n := by
  simp [QuartWord]

lemma card_moon (n : ℕ) : Fintype.card (BinaryWord n) = 2^n := by
  simp [BinaryWord]

lemma card_sea (n : ℕ) : Fintype.card (PairWord n) = 8^n := by
  rw [Fintype.card_prod, card_sun, card_moon, ← mul_pow]
  rfl

lemma sum_sea {R : Type} [CommSemiring R] {n : ℕ} (f : Fin n → PairIndex → R) :
    ∑ x, ∏ i, f i (wordEquiv n x i) = ∏ i, ∑ y, f i y := by
  rw [Fintype.prod_sum, ← Equiv.sum_comp (wordEquiv n)]

def tensorMatrix (n : ℕ) (A : Matrix PairIndex PairIndex ℂ) : Matrix (PairWord n) (PairWord n) ℂ :=
  Matrix.of fun x y => ∏ i, A (wordEquiv n x i) (wordEquiv n y i)

lemma tensorMatrix_mul (n : ℕ) (A B : Matrix PairIndex PairIndex ℂ) :
    tensorMatrix n (A * B) = tensorMatrix n A * tensorMatrix n B := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [← sum_sea]
  simp only [Finset.prod_mul_distrib]

lemma tensorMatrix_diag (n : ℕ) (d : PairIndex → ℂ) :
    tensorMatrix n (Matrix.diagonal d) = Matrix.diagonal fun x => ∏ i, d (wordEquiv n x i) := by
  ext x y
  simp only [tensorMatrix, Matrix.of_apply, Matrix.diagonal_apply, Finset.prod_ite_zero,
    Finset.mem_univ, forall_true_left]
  simp only [← funext_iff, Equiv.apply_eq_iff_eq]

lemma tensorMatrix_one (n : ℕ) : tensorMatrix n 1 = 1 := by
  simpa using tensorMatrix_diag n (fun _ => 1)

lemma tensorMatrix_conjTranspose (n : ℕ) (A : Matrix PairIndex PairIndex ℂ) :
    tensorMatrix n A.conjTranspose = (tensorMatrix n A).conjTranspose := by
  ext
  simp [tensorMatrix]

def OffDiagonal.wave (r : OffDiagonal) (n : ℕ) (c : ℂ) := tensorMatrix n (r.shear c)

lemma OffDiagonal.wave_zero (r : OffDiagonal) (n : ℕ) : r.wave n 0 = 1 := by
  rw [wave, shear_zero, tensorMatrix_one]

lemma OffDiagonal.wave_mul (r : OffDiagonal) (n : ℕ) (c d : ℂ) :
    r.wave n c * r.wave n d = r.wave n (c+d) := by
  rw [wave, wave, wave, ← tensorMatrix_mul, shear, shear, shear,
    Matrix.transvection_mul_transvection_same _ _ r.ne]

lemma OffDiagonal.wave_ne (r : OffDiagonal) (n : ℕ) (c : ℂ) : r.wave n c ≠ 0 := by
  intro e
  have h := r.wave_mul n c (-c)
  rw [e, zero_mul, add_neg_cancel, wave_zero] at h
  exact zero_ne_one h

namespace Tune

variable (r : Tune)

def mark (x : PairWord r.n) := ∑ i, r.hit (x.1 i)

def spray (z : PairWord r.n × PairWord r.n) := -r.mark z.1 + r.mark z.2

lemma spray_sum (x y : PairWord r.n) :
    r.spray (x,y) = ∑ i, r.feeze (wordEquiv r.n x i, wordEquiv r.n y i) := by
  unfold spray mark feeze
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rfl

def coast : Layout Plane (PairWord r.n) := pair (wall r.y) (wall r.z) _ _

def ocean : Layout Plane (PairWord r.n) := pair r.hot r.cold _ _

lemma mark_is {L : Layout Plane (PairWord r.n)} {p : Plane} (h : L.At p Prod.fst) :
    IsScore L r.mark :=
  IsScore.of_at (a := p) fun x y e =>
    congrArg (fun f : QuartWord r.n => ∑ i, r.hit (f i)) (h x y e)

lemma spray_score : IsScore (r.ocean.prod r.coast) r.spray := by
  exact (r.mark_is (L := r.ocean) (p := r.hot) (fun _ _ e => e.1 rfl)).neg.prod
    (r.mark_is (p := wall r.y) (fun _ _ e => e.1 rfl))

private def weave : PairWord r.n × PairWord r.n ≃ (Fin r.n → PairIndex × PairIndex) :=
  (Equiv.prodCongr (wordEquiv r.n) (wordEquiv r.n)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm

private lemma weave_local : (r.ocean.prod r.coast).Local (r.spot.pow r.n) r.weave := by
  intro _ _ _ e i
  exact ⟨⟨fun h => congrFun (e.1.1 h) i, fun h => congrFun (e.1.2 h) i⟩,
    fun h => congrFun (e.2.1 h) i, fun h => congrFun (e.2.2 h) i⟩

lemma fee_wave (v : Profile) (c : ℂ) :
    fee v (r.ocean.prod r.coast) (vec (r.wave r.n c)) r.spray =
      r.n * fee v r.spot (vec (r.shear c)) r.feeze := by
  rw [← fee_pow]
  exact fee_equiv v r.weave r.weave_local (fun _ => rfl) fun z => r.spray_sum z.1 z.2

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear
end

end

/-!
# Cold bound for the whole switch

Use one tag, at the hot input site. After the sharp sum estimate,
transport the hubs out horizontally. Their baseline prices subtract.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

open Filter Topology

section Packet
variable {X : Type}

def switch [DecidableEq X] (B : Matrix X X ℂ) : Matrix X (X × Bool) ℂ :=
  Matrix.of fun x z => if z.2 then B x z.1 else if x = z.1 then 1 else 0

lemma gram_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    switch B * (switch B).conjTranspose = 1 + B * B.conjTranspose := by
  ext x y
  simp only [switch, Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [Matrix.one_apply]

lemma surj_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    Surj (switch B) := by
  intro v
  refine ⟨fun z => if z.2 then 0 else v z.1, ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, switch]

@[implicit_reducible]
def packet [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) : Gen X where
  portLayout := {port := X × Bool, net := net.prod (.atom y Bool)}
  mat := switch B
  surj := surj_switch B

end Packet

/-- Width of a Minkowski sum of two pairs. -/
lemma width_quad (a b c d : Plane) :
    width {a+c,a+d,b+c,b+d} = dist a b + dist c d := by
  have H : Cap.support {a+c,a+d,b+c,b+d} =
      fun g => Cap.support {a,b} g + Cap.support {c,d} g := by
    funext g
    rw [Cap.ins (by simp), Cap.ins (by simp), Cap.ins (by simp),
      Cap.ins (by simp), Cap.ins (by simp)]
    simp only [Cap.support_one, inner_add_left]
    rw [max_add, add_max, add_max, max_assoc]
  rw [← Cap.width_pair, ← Cap.width_pair]
  rw [Cap.width_eq, Cap.width_eq, Cap.width_eq, H,
    MeasureTheory.integral_add (Cap.integrable _) (Cap.integrable _), mul_add]

namespace Tune

variable (r : Tune)

def net : Layout ℝ (PairWord r.n) := (Layout.atom r.y _).prod (.atom r.z _)
def shore := r.coast.prod (.atom (wall r.y) Bool)
def stage := r.ocean.prod r.shore

def corners : Finset Plane := {r.hot, r.cold, wall r.y, wall r.z}

lemma corners_width : width r.corners = r.h + |r.y-r.z| := by
  let p := r.side.hub r.h
  have e (y) : p + wall y = loc (r.side.sign * r.h) y := by
    ext i
    fin_cases i <;> simp [p]
  have hw := width_quad p 0 (wall r.y) (wall r.z)
  rw [e, e, zero_add, zero_add, dist_wall] at hw
  have hd : dist p 0 = r.h := by
    dsimp [p]
    rw [← r.side.hub_zero, r.side.dist_hub, sub_zero, abs_of_pos r.h_pos]
  rw [hd] at hw
  exact hw

lemma depth_corner {v : Profile} (ht : v.Tight) :
    v.overhead r.corners ∈ Set.Icc r.h (4*r.h) := by
  rw [ht.overhead, corners_width]
  constructor
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · have : 4 * r.k * r.t ≤ r.h :=
      calc
        _ ≤ 100 * r.k * r.t := by
          have := r.good.k_pos
          have := r.good.t_pos
          gcongr; norm_num
        _ ≤ _ := r.good.short
    linarith [r.gap, r.h_pos]

lemma stage_supp : r.stage.supp ⊆ r.corners := by
  unfold stage ocean shore coast pair
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)))
      ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]

def tag (z : Bool) : ℝ := if z then -r.s/2 else 0
def col (z : PairWord r.n × Bool) := r.mark z.1 + r.tag z.2
def row (x : PairWord r.n) := -r.mark x
def weightSum (z : PairWord r.n × PairWord r.n × Bool) := r.col z.2 + r.row z.1

lemma weightSum_apply (x y : PairWord r.n) (b : Bool) :
    r.weightSum (x,y,b) = r.spray (x,y) + r.tag b := by
  unfold weightSum row col spray
  abel

lemma weightSum_score : IsScore r.stage r.weightSum := by
  have hc : IsScore r.shore r.col :=
    (r.mark_is (L := r.coast) (p := wall r.y) fun _ _ e => e.1 rfl).prod
      (IsScore.atom _ _)
  exact ((r.mark_is (L := r.ocean) (p := r.hot) fun _ _ e => e.1 rfl).neg.prod hc).congr
    (fun _ => add_comm _ _)

/-- Cold packet, with shear coefficient c and arbitrary branch multiplier z. -/
@[implicit_reducible]
def shearPacket (c z : ℂ) := packet r.net r.y (z • r.wave r.n c)

lemma col_score (c z : ℂ) : IsScore (r.shearPacket c z).portLayout.net r.col := by
  have hm : IsScore r.net r.mark :=
    IsScore.of_at (a := r.y) fun _ _ e =>
      congrArg (fun f : QuartWord r.n => ∑ i, r.hit (f i)) (e.1 rfl)
  exact hm.prod (IsScore.atom _ _)

lemma shearPacket_bank (c z : ℂ) : (r.shearPacket c z).portLayout.bank = r.shore := by
  change (r.net.prod (Layout.atom r.y Bool)).map wall = r.shore
  rw [Layout.map_prod, net, Layout.map_prod, Layout.map_atom, Layout.map_atom,
    Layout.map_atom]
  rfl

lemma shearPacket_ne (c z : ℂ) : (r.shearPacket c z).mat ≠ 0 := by
  intro e
  let x : PairWord r.n := default
  have h : (r.shearPacket c z).mat x (x,false) = 0 := by rw [e]; rfl
  simp [shearPacket, packet, switch] at h

private def branch (b : Bool) (c z : ℂ) (x : PairWord r.n × PairWord r.n × Bool) : ℂ :=
  r.wave r.n c x.1 x.2.1 * if x.2.2 = b then z else 0

private lemma fee_branch (v : Profile) (b : Bool) (c z : ℂ)
    (hne : r.branch b c z ≠ 0) :
    fee v r.stage (r.branch b c z) r.weightSum ≤
      r.n * fee v r.spot (vec (r.shear c)) r.feeze + r.tag b := by
  rw [← fee_wave, ← fee_shift v _ (vec_ne (r.wave_ne _ _))]
  refine fee_of_rate_le hne
    (rate_pull_mul v (r.spray_score.add (IsScore.const _ _))
      (f := fun x => (x.1,x.2.1)) (fun _ _ _ e => ⟨e.1,e.2.1⟩)
      (m := fun x => if x.2.2 = b then z else 0) ?_ (fun _ => rfl) ?_)
  · exact Layout.At.pure (s := wall r.y) fun _ _ e =>
      congrArg (fun t => if t = b then z else 0) (e.2.2 rfl)
  · rintro ⟨x,y,t⟩ h
    have ht : t = b := by
      by_contra hn
      exact h (by simp [branch, hn])
    subst t
    exact (r.weightSum_apply ..).le

private def fork (c z : ℂ) (b : Bool) :=
  if b then r.branch true c z else r.branch false 0 1

private lemma sum_fork (c z : ℂ) : ∑ b, r.fork c z b = vec (r.shearPacket c z).mat := by
  funext ⟨x,y,b⟩
  cases b <;> simp [shearPacket, packet, switch, fork, branch, vec, OffDiagonal.wave_zero,
    Matrix.one_apply, mul_comm]

def tail := r.h * Real.exp (-r.s / (8*r.h))

lemma tail_pos : 0 < r.tail := mul_pos r.h_pos (Real.exp_pos _)

private lemma tail_bound (a : ℝ) {d : ℝ} (hd : d ∈ Set.Icc r.h (4*r.h)) :
    d * Real.log (Real.exp ((a + (r.h + -r.s/2))/d) + Real.exp (a/d)) ≤ a + 12*r.tail := by
  have hh := r.h_pos
  have dpos := hh.trans_le hd.1
  have hp : r.h / d ≤ 1 := (div_le_one dpos).mpr hd.1
  have hs : -r.s/2/d ≤ -r.s/(8*r.h) := by
    have := r.strike
    rw [div_div, neg_div, neg_div]
    gcongr -(r.s / ?_)
    linarith [hd.2]
  rw [add_div, Real.exp_add]
  rw [← mul_add_one, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    mul_add, mul_div_cancel₀ _ dpos.ne']
  apply add_le_add_right
  have hm : Real.log (Real.exp ((r.h + -r.s/2)/d) + 1) ≤ 3 * Real.exp (-r.s/(8*r.h)) := by
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_right, add_div, Real.exp_add]
    gcongr
    exact (Real.exp_le_exp.mpr hp).trans Real.exp_one_lt_three.le
  apply (mul_le_mul_of_nonneg_left hm dpos.le).trans
  apply (mul_le_mul_of_nonneg_right hd.2 (by positivity)).trans
  unfold tail; exact le_of_eq (by ring)

lemma stage_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum ≤ r.n*r.base + 12*r.tail := by
  rw [← sum_fork]
  let cap (b : Bool) := if b then r.n*r.base + (r.h + -r.s/2) else r.n*r.base
  have hd := r.depth_corner ht
  apply le_trans (fee_sum_sharp (b := cap) r.weightSum_score r.stage_supp
    (r.h_pos.trans_le hd.1) (by rw [sum_fork]; exact vec_ne (r.shearPacket_ne c z)) ?_)
  · rw [Fintype.sum_bool]
    exact r.tail_bound _ hd
  · intro b hb
    cases b
    · apply (r.fee_branch v false 0 1 hb).trans
      rw [r.dormant ht]
      simp [tag,cap]
    · apply (r.fee_branch v true c z hb).trans
      change _ ≤ r.n*r.base + (r.h + r.tag true)
      rw [← add_assoc]
      apply add_le_add_left
      apply (mul_le_mul_of_nonneg_left (r.quick mp ht hc c) (Nat.cast_nonneg _)).trans
      rw [mul_add]
      exact add_le_add_right r.gets _

private lemma atom_pair (p : Plane) :
    Layout.atom p (PairWord r.n) = pair p p (QuartWord r.n) (BinaryWord r.n) := by
  refine Layout.ext fun a x y => ?_
  exact ⟨fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩,
    fun h e => Prod.ext (h.1 e) (h.2 e)⟩

private def transfer (R : ℝ) : ℝ :=
  dist (r.side.hub R) r.hot * Real.log (Fintype.card (QuartWord r.n)) +
  dist (r.side.hub R) r.cold * Real.log (Fintype.card (BinaryWord r.n))

private lemma feeding {v : Profile} (ht : v.Tight) (c z : ℂ) (R : ℝ) :
    fee v ((r.shearPacket c z).portLayout.scene (r.side.hub R) (PairWord r.n))
      (vec (r.shearPacket c z).mat) r.weightSum ≤
    r.transfer R + fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum := by
  rw [PortLayout.scene, shearPacket_bank, atom_pair, transfer, ← fee_pair ht]
  conv_lhs => rw [← Matrix.one_mul (r.shearPacket c z).mat]
  apply fee_mat v (IsScore.zero _) r.weightSum_score
  · rw [Matrix.one_mul]
    exact r.shearPacket_ne c z
  · intro x y w h _
    simp [Matrix.one_apply] at h
    rw [h, Pi.zero_apply, zero_add]

private lemma transfer_lim :
    Tendsto (fun R => r.transfer R + r.n*r.base - R * Real.log (Fintype.card (PairWord r.n)))
      atTop (𝓝 0) := by
  have h := ((r.side.tends_hub_loc r.h r.y).mul_const (r.n * Real.log 4)).add
    ((r.side.tends_hub_loc r.h r.z).mul_const (r.n * Real.log 2))
  rw [zero_mul, zero_mul, add_zero] at h
  refine h.congr fun R => ?_
  rw [transfer, card_sun, card_moon, card_sea]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, base, hot, cold]
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Cold price bound. -/
lemma switch_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    (r.shearPacket c z).coldVolume v r.side r.col + (∑ x, r.row x) / Fintype.card (PairWord r.n) ≤
      12*r.tail := by
  have h := r.transfer_lim.add_const (12*r.tail)
  rw [zero_add] at h
  refine le_of_tendsto_of_tendsto'
    ((r.shearPacket c z).tendsto_coldVolume_hub ht (r.col_score c z) r.side r.row) h fun R => ?_
  apply (sub_le_sub_right (r.feeding ht c z R) _).trans
  linarith [r.stage_bound mp ht hc c z]

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear
