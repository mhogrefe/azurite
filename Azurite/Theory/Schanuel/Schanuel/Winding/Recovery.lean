/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Winding/Recovery.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Lattice
public import Azurite.Theory.Schanuel.OAI.Analysis.MatrixNorm.BlockDiagonal
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellPush
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellMaps
public import Azurite.Theory.Schanuel.Schanuel.Winding.Parameters
public import Azurite.Theory.Schanuel.Schanuel.Window.Scan
public import Azurite.Theory.Schanuel.Schanuel.Winding.Image
public import Azurite.Theory.Schanuel.Schanuel.Window.Frame
public import Azurite.Theory.Schanuel.Schanuel.Winding.Basic
public import Azurite.Theory.Schanuel.Schanuel.Window.Coordinates
public import Azurite.Theory.Schanuel.Schanuel.Winding.Center
public import Azurite.Theory.Schanuel.Schanuel.Disk.Maximum
public import Azurite.Theory.Schanuel.Schanuel.Winding.Support

set_option linter.all false -- as in the upstream build

section

/-!
# Two radii

Metric part of the center recovery estimate (Schanuel §K.4).
Assume two sets of window innovations (flag allocated to two inputs),
with small mean volume excess and (after an adjustment) small deficit
in volume of meet across the two sets. The second input is near a
reference. Show that the first innovations are close on average to
the same reference among windows, and even read off the middle window
of *any* close input having monotone innovations.

Also record error propagation for candidate terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open ShiftedLattice Window

section

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]
variable [MetricSpace Y]
variable {P : ℕ}

/-- Estimates at one radius.

`I`: window innovations flag.
`s`: reference at window level.
`x`: Fourier batch.
`z`: adjusted innovations.
-/
structure Spoke (I : Fin P → X → Y) (L ε : ℝ) (s : Y) (x : X) (z : Fin P → Y) :
    Prop where
  budget : vol x ≤ vol s + ε^2/L
  strip : ∀ p, Strip (z p) s (5*L)
  tax : ∀ p, vol (z p) ≤ vol (I p x) + ε^2/L
  change : ∀ p, |dist (z p) s - dist (I p x) s| ≤ ε

namespace Spoke

variable {I : Fin P → X → Y} {L ε : ℝ} {s : Y} {x x' : X} {z z' : Fin P → Y}

lemma excess (h : Spoke I L ε s x z) (hi : Flag I) :
    ∑ p, (vol (z p) - vol s) ≤ P * (2*(ε^2/L)) := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h.tax p)
  rw [Finset.sum_add_distrib, hi.vol_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at t
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_left h.budget (Nat.cast_nonneg (α := ℝ) P)
  linear_combination t + b

lemma loss (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z') (p : Fin P) :
    vol s - vol (z p ⊓ z' p) ≤ 5*L := by
  have d := vol_mono (le_inf (h.strip p).lower (k.strip p).lower)
  rw [vol_shift] at d
  linear_combination d

variable [Priced Y]
variable {ι : Type} {w : Presentation.ThermalScale ι} {m : ι → ℕ} {u v : ℝ}

lemma apart (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p)) :
    ∑ p, dist (z p) (z' p)^2 ≤ P * (60*ε^2) := by
  have e := wok.L_pos
  have loss := wok.deficit_sum _ (fun p => (h.loss k p).trans (by gcongr; norm_num))
    (fun p gp => sub_nonpos.mpr (pair p gp))
  have per p :
      dist (z p) (z' p)^2 ≤
        (10*L) * ((vol (z p) - vol s) + (vol (z' p) - vol s) +
          2*(vol s - vol (z p ⊓ z' p))) := by
    have t := ((h.strip p).trans (k.strip p).symm).dist_sq_le
    rw [gap_eq_inf, gap_eq_inf, inf_comm (z' p)] at t
    linear_combination t
  apply (Finset.sum_le_sum (fun p _ => per p)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h.excess hi) (k.excess hi))
      (mul_le_mul_of_nonneg_left loss (by norm_num))) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

/-- Use an adjustment that preserves calls and moves the window
reference by only ε²/L in Strip. -/
lemma of_calls (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (budget : vol x ≤ vol s + ε^2/L)
    {a : X} (ha : ∀ p, I p a = s)
    (near : Strip x a (4*L))
    {t : Y} (moved : Strip t s (ε^2/L))
    (calls : ∀ p, call (z p) t = call (I p x) s ∧ call t (z p) = call s (I p x)) :
    Spoke I L ε s x z where
  budget := budget
  strip p := by
    have j : Strip (z p) t (4*L) := by
      rw [strip_iff, (calls p).1, (calls p).2, ← strip_iff, ← ha p]
      exact hi.strip near p
    exact (j.trans (moved.mono (wok.fee_le.trans (wok.small.trans wok.one_L)))).mono
      (by linarith)
  tax p := by
    have ht := vol_mono moved.1
    rw [vol_shift] at ht
    have g := congrFun (calls p).1 0
    have d := congrFun (calls p).2 0
    simp only [call, shift_zero, gap] at g d
    rw [sup_comm t, sup_comm s] at g
    linear_combination ht + d - g
  change p := by
    have e : dist (z p) t = dist (I p x) s := by
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq,
        (calls p).1, (calls p).2]
    rw [← e, dist_comm (z p), dist_comm (z p)]
    exact (abs_dist_sub_le _ _ _).trans (moved.symm.dist_le.trans wok.fee_le)

private lemma sq_four {a b c d t : ℝ} (ht : 0 ≤ t) (g : t ≤ a + b + c + d) :
    t^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
  apply (pow_le_pow_left₀ ht g 2).trans
  linear_combination sq_nonneg (a+b-c-d) + 2*sq_nonneg (a-b) + 2*sq_nonneg (c-d)

variable [MetricSpace X] [Priced X]

/-- Read the middle innovation of an input `b` close to the first batch. -/
lemma recover (h : Spoke I L ε s x z) (k : Spoke I L ε s x' z')
    (hi : Flag I) (wok : WidthOK w P m u v L ε)
    (pair : ∀ p, Good L ε p → vol s ≤ vol (z p ⊓ z' p))
    {a b : X} (ha : ∀ p, I p a = s) (ea : dist x' a ≤ 4*ε)
    (hb : Monotone (fun p => I p b)) (eb : dist x b ≤ 20*ε)
    {p : Fin P} (hp : p.val = P/2) :
    dist (I p b) s ≤ 64*ε := by
  have pp : 0 < (P:ℝ) := by exact_mod_cast p.pos
  have bound q :
      dist (I q b) s ≤ dist (I q x) (I q b) + dist (z q) (z' q)
        + dist (I q x') (I q a) + 2*ε := by
    rw [ha, dist_comm (I q x)]
    linear_combination
      dist_triangle (I q b) (I q x) s + (abs_le.mp (h.change q)).1 +
      dist_triangle (z q) (z' q) s + (abs_le.mp (k.change q)).2
  have total : ∑ q, dist (I q b) s ^ 2 ≤ P * (1920 * ε^2) := by
    have A := (hi.dist_sum_le x' a).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ea 2) pp.le)
    have B := (hi.dist_sum_le x b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg eb 2) pp.le)
    apply (Finset.sum_le_sum (fun q _ => sq_four dist_nonneg (bound q))).trans
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination 4*A + 4*B + 4*h.apart k hi wok pair
  have := wok.pos
  refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 64*ε)).mp
    ((half_le_twice_avg (.inl hb) s p hp).trans ?_)
  have Q := (div_le_iff₀' pp).mpr total
  linear_combination 2*Q + 256*sq_nonneg ε

end Spoke
end

open Pairing

/-- Propagate small squared errors through candidate terms. -/
lemma reading_error {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X]
    {α : Type*} (T : Term α) {x y : α → X} {e : ℝ}
    (h : ∀ a ∈ T.support, dist (x a) (y a)^2 ≤ e) :
    dist (T.read x) (T.read y)^2 ≤ T.size * e := by
  induction T with
  | leaf a t => simpa [Term.read] using h a (by simp)
  | sup _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sup_inf_le ..)
  | inf _ _ l r =>
    rw [Term.size, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add (l fun _ i => h _ (by simp [i]))
      (r fun _ i => h _ (by simp [i])))
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sup_inf_le ..)

end OAI.NumberTheory.Transcendence.Schanuel.Winding
end

end

section

/-!
# Cost of modifying a seam

First, a general cell-level discrepancy estimate.

Suppose in registers X and Y of comparable dimension we have state pairs
(x,x') and (y,y'). A matrix p from X to Y sends x' to y'; a matrix t
from Y to X sends y to x; and 1 − tp sends x' to x. Then the cost of
growing x to include x' is bounded by the cost of growing y to include y',
with dimension factor. Indeed it is enough to grow x to contain y'
via t. This is the defect identity argument.

So if the situation holds with either ordering of the pair, we control
the full distance between x and x' by that between y and y'
(with square root of the dimension factor).

Apply to operators localized at a seam in a repeated array.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Presentation ShiftedLattice Matrix Filter Circuit
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound]

lemma gap_factor_lat {d : Bulk ι} {X Y : Frame ι}
    {x x' : Lat W d X} {y y' : Lat W d Y} {p : Mats Y X} {t : Mats X Y}
    (hp : x'.Arrow y' p) (ht : y.Arrow x t)
    (h : x'.Arrow x (fun i => 1 - t i * p i)) :
    gap x' x ≤ gap y' y := by
  have inj := Lat.merge_le.mp (le_refl (y'.merge x t))
  have inc : x' ≤ y'.merge x t :=
    ((h.post inj.2).add (inj.1.comp hp)).congr (.of_forall fun _ => sub_add_cancel ..)
  have fund : y' ⊓ y ≤ y'.guardAlong x t :=
    Lat.le_guardAlong.mpr ⟨inf_le_left, ht.pre inf_le_right⟩
  rw [gap, gap_eq_inf]
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact ((add_le_add (vol_mono (sup_le inc inj.2)) (vol_mono fund)).trans_eq
      (y'.defect x t))

section

variable {X Y : ThermalReg W.thermalScale}
    {x x' : Cell W X} {y y' : Cell W Y} {p : Mats Y.toFrame X} {t : Mats X.toFrame Y}

lemma call_factor (hp : Sends x' y' p) (ht : Sends y x t)
    (h : Sends x' x (fun i => 1 - t i * p i)) {s : ℝ} (hs : 0 ≤ s) :
    call x x' s ≤ call y y' s * W.ratio Y.bulk X.bulk := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ ht.peer.fits]
  rw [call, call, ← Cell.val_shift, ← Cell.plate_shift]
  have k := (h.mono le_rfl (le_shift x hs)).arrow
  rw [Lat.rescale_self] at k
  exact gap_factor_lat hp.arrow' (ht.shift s).arrow k

open MeasureTheory in
lemma dist_factor
    (ih : Sends x y p) (rh : Sends y x t)
    (ik : Sends x' y' p) (rk : Sends y' x' t)
    (h : Sends x x' (fun i => 1 - t i * p i))
    (k : Sends x' x (fun i => 1 - t i * p i)) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine setIntegral_mono_on ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) measurableSet_Ioi
    (fun s hs => ?_)
  have e := (Set.mem_Ioi.mp hs).le
  exact (add_le_add (call_factor ik rh k e) (call_factor ih rk h e)).trans_eq
    (add_mul ..).symm

/-- Compress displacement under a localized operation. -/
lemma dist_compress {M : Mats X.toFrame X}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hl : ∀ i, Localized (p i) (M i))
    (ih : Sends x y p) (rh : Sends y x (fun i => (p i)ᴴ))
    (h : Pushes x x' M)
    (k : Pushes y y' (fun i => compress (p i) (M i))) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  have b := (Sends.refl x).sub (ih.trans rh)
  refine dist_factor ih rh ?_ ?_ ?_ ?_
  · exact intertwines h k (fun i => ((hl i).drop (hp i)).symm) ih
  · exact intertwines k h (fun i => (hl i).includeMat (hp i)) rh
  · exact (b.trans h.sends).congr fun i => (hl i).2
  · exact h.out (b.congr fun i => (hl i).1.symm)

end

variable [HasCellAction] [HasInterchange] {A D X : ThermalReg W.thermalScale}

/-- Repeat-state arrow along a map of the repeat register. -/
lemma sends_repeat (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A} {b : ℝ}
    (f : Fare W.thermalScale p b) (x : Cell W X) :
    Sends (cellO W A ⊠ x) (shift (cellO W D ⊠ x) b) (fun i => p i ⊗ₖ 1) := by
  rw [← LatticeAction.shift_pack]
  exact (Sends.origin e f).pack_left x

lemma sends_repeat_zero (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A}
    (f : Fare W.thermalScale p 0) (x : Cell W X) :
    Sends (cellO W A ⊠ x) (cellO W D ⊠ x) (fun i => p i ⊗ₖ 1) :=
  shift_zero (cellO W D ⊠ x) ▸ sends_repeat e f x

lemma cost_local {p : Mats D.toFrame A} {M} {b r}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hr : 0 < r)
    (hd : Tendsto (fun i => D.dim i / A.dim i) W.U (nhds r))
    (hf : BoundedSurj W.thermalScale (A ◇ X).toReg (A ◇ X).toReg M b)
    (hl : ∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (M i))
    {x : Cell W X} {y} (h : Pushes (cellO W A ⊠ x) (y : Cell W (A ◇ X)) M) :
    dist (cellO W A ⊠ x) y ^ 2 ≤ (2 * dist x (cellO W X) + b)^2 * r := by
  let q : Mats (D ◇ X).toFrame (A ◇ X).toFrame := fun i => p i ⊗ₖ 1
  have hq i : q i * (q i)ᴴ = 1 := by
    dsimp only [q]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hp, conjTranspose_one,
      Matrix.mul_one, one_kronecker_one]
  have e : ComparableDims W.thermalScale D A := .of_tendsto hr hd
  have ih := sends_repeat_zero e.symm (.orth hp) x
  have rh : Sends (cellO W D ⊠ x) (cellO W A ⊠ x) (fun i => (q i)ᴴ) :=
    (sends_repeat_zero e (Fare.orth hp).conjTranspose x).congr fun i => by
      rw [show q i = p i ⊗ₖ 1 from rfl, conjTranspose_kronecker, conjTranspose_one]
  have f := boundedSurj_compress (Y := (D ◇ X).toReg) hq hl hf
  obtain ⟨z,k⟩ := f.exists_push (Y := D ◇ X) (cellO W D ⊠ x)
  have ratio : W.ratio (D ◇ X).bulk (A ◇ X).bulk = r := by
    apply tendsto_nhds_unique ih.peer.symm.limit
    refine hd.congr fun i => ?_
    rw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (X.dim_pos i).ne']
  apply (dist_compress hq hl ih rh h k).trans
  rw [ratio]
  have low := displacement k f
  rw [(HasCellAction.wired W).base_pair, dist_pack_left] at low
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg low 2) hr.le

variable {n : ι → ℕ} [∀ i, NeZero (n i)]
variable {r a B : ℝ}

open Pairing

lemma Valid.err_seam {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (thin : Thin W.thermalScale X g n a)
    (ha : 0 < a) (ha' : 2*a ≤ 1) (hn : Tendsto n W.U atTop)
    (x : Cell W X) (hx : dist x (cellO W X) ≤ B) :
    dist (orbit r n g x) (wound r n g x) ^ 2 ≤ 32*a*B^2 := by
  obtain ⟨D,p,hd,hp,hl⟩ := seam thin ha ha' hn r
  obtain ⟨z,k⟩ := (h.boundedSurj_relative n).exists_push (Y := modes W n ◇ X) (motif n x)
  have e := cost_local (D := D.post W) hp (by positivity : 0 < 2*a) hd
    (h.boundedSurj_relative n) hl k
  obtain ⟨y,hy⟩ := (h.boundedSurj_loop n).exists_push (Y := modes W n ◇ X) z
  have u : wound r n g x = y :=
    (h.pushes_wound n x).unique ((k.trans hy).congr fun i => loop_relative r (n i) (g i))
  rw [u, dist_square (h.pushes_orbit n x) hy]
  apply e.trans
  have B0 := dist_nonneg.trans hx
  rw [show 32*a*B^2 = (2*B+(B+B))^2 * (2*a) by ring]
  gcongr

lemma ModeSeries.Tuned.error {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : Tendsto n W.U atTop) :
    dist (S.cyclic n) (S.nil n) ≤ 2*ε := by
  have h1 := h.a_pos
  have ha' : 2*a ≤ 1 := by
    have s : 1 ≤ (S.term.size:ℝ) := by exact_mod_cast S.term.size_pos
    have sm : a ≤ a * S.term.size * B^2 :=
      (le_mul_of_one_le_right h1.le s).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one_B))
    linarith only [sm, h.budget, pow_le_pow_left₀ he.le he' 2]
  apply le_of_sq_le_sq _ (by positivity)
  have t : dist (S.cyclic n) (S.nil n) ^ 2 ≤ S.term.size * (32*a*B^2) :=
    reading_error S.term fun i hi =>
      (h.valid i hi).err_seam (h.thin i hi) h1 ha' hn _ (h.bounded i hi)
  linear_combination t + 32*h.budget + 2*sq_nonneg ε

/-! ## Reading the middle -/

open Window
open scoped Matrix.Norms.L2Operator

omit [Sound] [HasCellAction] [HasInterchange] in
lemma norm_slide_le (P m : ℕ) : ‖slide P m‖ ≤ 1 := by
  let h := Nat.le_add_right (P*m) m
  let e : Fin (P*m) → Fin (P*m+m) := fun j => ⟨j.val+m, Nat.add_lt_add_right j.isLt m⟩
  have inj : Function.Injective e :=
    fun _ _ he => Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
  have eq : slide P m = (1 : Matrix _ _ ℂ).submatrix (Fin.castLE h) e := by
    ext i j
    simp [slide, e, Matrix.one_apply, Fin.ext_iff]
  rw [eq]
  exact (l2_opNorm_submatrix_le (Fin.castLE_injective _) inj _).trans l2_opNorm_one_le

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

lemma Valid.slide {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Cell W X) :
    Sends (wound r (length P m) g x) (wound r (length P m) g x)
      (fun i => slide P (m i) ⊗ₖ 1) := by
  have s := h.pushes_wound (length P m) x
  have fare : Fare W.thermalScale (fun i => Window.slide P (m i)) 0 :=
    .of_bdd (.of_forall fun i => norm_slide_le P (m i))
  have t := sends_repeat_zero (A := modes W (length P m)) (.refl _) fare x
  apply intertwines s s _ t
  intro i
  exact (slide_mul_wind r (length P m i) (m i) (Window.slide P (m i))
    (fun _ _ => rfl) (g i).val).symm

lemma ModeSeries.Tuned.monotone {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) :
    Monotone (fun p : Fin P => scan p (S.nil (length P m))) :=
  scan_monotone _ (sends_read _ fun i hi => (h.valid i hi).slide (S.x i))

lemma scan_adjoin {Y : ThermalReg W.thermalScale} (b : Cell W Y)
    (z : Cell W (modes W (length P m) ◇ X)) (p : Fin P) :
    scan p (adjoin z b) = adjoin (scan p z) b :=
  scan_pack p z b

lemma ModeSeries.Tuned.monotone_adjoin {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Monotone (fun p : Fin P => scan p (adjoin (S.nil (length P m)) b)) := by
  intro p q e
  beta_reduce
  rw [scan_adjoin, scan_adjoin, adjoin, adjoin, LatticeAction.le_run, LatticeAction.le_pack_right]
  exact h.monotone e

/-! ## Cyclic reading has the expected phase grid -/

lemma Valid.orbit_grid {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Cell W X) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Grid n (fun j => Winding.turn r (phases n j) g x ⊠ b) (adjoin (orbit r n g x) b) := by
  let M i (j : Fin (n i)) := (Pairing.eval (r * (sample j : ℂ)) (g i)).val
  have h0 := Grid.constant n (x ⊠ b)
  rw [← adjoin_motif] at h0
  refine h0.pushes (fun i j => M i j ⊗ₖ 1)
    (fun j => (h.pushes_turn (phases n j) x).pack_left b) ?_
  exact adjoin_spin M ((h.pushes_orbit n x).pack_left b)

lemma ModeSeries.Tuned.grid {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Grid n (fun j => S.point (phases n j) ⊠ b) (adjoin (S.cyclic n) b) :=
  Grid.spectator S.term b fun i hi => (h.valid i hi).orbit_grid (S.x i) b

end OAI.NumberTheory.Transcendence.Schanuel.Winding
end

end

/-!
# Finishing the center recovery estimate

We give three applications of the maximum principle:

1. Find a point attaining at least central volume for a feed.
2. Keep wrapped tail below a fixed thermal bound.
3. Lower-bound volume by center volume for a lower-bounded landing of the
   triangular part at one. This applies in particular to meets of such landings.

Then the two-radius comparison follows by dropping the wrap in sufficiently
protected windows to construct the landings.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding
open Presentation Batch Circuit Disk Window ShiftedLattice Filter Metric Matrix
open scoped Kronecker

section

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] {X Y : ThermalReg W.thermalScale}
variable {n : ι → ℕ} [∀ i, NeZero (n i)] {S : Pad W X}
variable {z : ι → ℂ} {t : ℝ}

/-- High volume possible facing the positive axis. -/
lemma obtain_peak (S : Pad W X) (ht : 0 < t)
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop) :
    ∃ z, Peak n S t z := by
  obtain ⟨z,hz,v⟩ := (feed n S).vol_max
    (fun _ => Real.exp_pos _) (fun _ => (radius_lt ht).le)
  exact Peak.of_radius ht hc hn hz (v 0 (fun _ => by simp [Real.exp_nonneg]))

section
omit [Sound] [HasCellAction]

/-- On circle. -/
def Rim (z : ι → ℂ) : Prop := ∀ i, ‖z i‖ = 1

lemma Rim.live (h : Rim z) : Live z := fun i => (h i).le

lemma Rim.ne (h : Rim z) (i) : z i ≠ 0 :=
  norm_ne_zero_iff.mp ((h i).trans_ne one_ne_zero)

lemma Rim.inv (h : Rim z) : Rim z⁻¹ := by
  intro i
  rw [Pi.inv_apply, norm_inv, h, inv_one]

lemma twist_unitary {c : ℂ} (h : ‖c‖ = 1) (q : ℕ) :
    twist q c * (twist q c)ᴴ = 1 := by
  rw [twist, diagonal_conjTranspose, diagonal_mul_diagonal]
  simp [← mul_pow, Complex.mul_conj', h]

lemma Live.twist_fare (h : Live z) (n : ι → ℕ) (w : ThermalScale ι) :
    Fare w (fun i => twist (n i) (z i)) 0 :=
  .of_bdd (.of_forall fun i => norm_twist_le_one (h i))

end

/-! ### A volume maximum principle with floor -/

omit [HasCellAction] in
/-- Analytic matrices, pushing `x` to `y` at center; suppose at each
circle point the image fits in a cell also containing a fixed floor
and of volume ≤ v. Then center has volume ≤ v. -/
lemma vol_max_floor
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    {x : Cell W X} {y : Cell W Y} {v : ℝ}
    (center : Pushes x y (fun i => M i 0))
    (a : Cell W Y)
    (bd : ∀ z : ι → ℂ, Rim z →
      ∃ b, Sends x b (fun i => M i (z i)) ∧ a ≤ b ∧ vol b ≤ v) :
    vol y ≤ v := by
  obtain ⟨z,hz,k⟩ := max_merge (fun _ => one_pos) (x.val.rescale center.peer.fits) a.val hd
  obtain ⟨b,s,ab,hb⟩ := bd z hz
  apply le_trans _ hb
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_vol, Cell.liftH_vol]
  have R := k 0 live_zero
  refine le_trans ?_ (R.trans (vol_mono (Lat.merge_le.mpr ⟨s.arrow, ab⟩)))
  rw [← center.push]
  exact vol_mono (Lat.push_le.mpr (Lat.merge_le.mp le_rfl).1)

variable [HasInterchange]

lemma motif_shift {m : ι → ℕ} [∀ i, NeZero (m i)]
    (p : ComparableDims W.thermalScale (rack n) (rack m))
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℂ}
    {r : ℝ} (f : Fare W M r) (x : Cell W X) :
    Sends (motif n x) (shift (motif m x) r) (fun i => M i ⊗ₖ 1) :=
  sends_repeat (A := modes W n) (D := modes W m) p f x

variable (n)

lemma Live.twist_sends (h : Live z) (x : Cell W X) :
    Sends (motif n x) (motif n x) (fun i => twist (n i) (z i) ⊗ₖ 1) := by
  simpa using motif_shift (.refl _) (h.twist_fare n W) x

variable {n}

/-! ### Upper control on wrap -/

variable {F : Cell W X} {L : ℝ}

lemma core_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => core (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => core_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  change Rim w at hw
  have a := (feed_pushes n S hw.live).sends.post (h.feed hc hw.live).1
  have b := (hw.live.twist_sends n S.x).trans a
  exact (b.trans ((hw.inv.live.twist_sends n F).shift _)).congr
    (fun i => (core_eq _ _ (hw.ne i)).symm)

lemma spill_sends (h : Box S F L) (hc : Cheap W.toPace (rack n)) (hz : Live z) :
    Sends (motif n S.x) (shift (motif n F) (2*L)) (fun i => spill (S.mat i) (n i) (z i)) := by
  refine max_sends (fun _ => one_pos) (fun i => spill_hol _ (S.diff_entry i)) ?_ hz
  intro w hw
  have a := (core_sends h hc (Rim.live hw)).sub (core_sends h hc live_zero)
  have b : Toll W (fun i => ‖(w i ^ n i)⁻¹‖) 0 := by
    simp only [norm_inv, norm_pow, hw, one_pow, inv_one]
    exact Toll.const 1
  exact (a.smul_zero b).congr fun i => by
    rw [Pi.zero_apply, core_zero, core, add_sub_cancel_left,
      inv_smul_smul₀ (pow_ne_zero _ (Rim.ne hw i))]

/-! ### Landing the triangle -/

/-- Triangular part at 1 sends into this cell. -/
def Lands (S : Pad W X) (y : Cell W (modes W n ◇ X)) : Prop :=
  Sends (motif n S.x) y (fun i => triangle (S.mat i) (n i) 1)

namespace Lands

variable {y y' : Cell W (modes W n ◇ X)}

omit [HasInterchange] in
lemma inf (h : Lands S y) (k : Lands S y') : Lands S (y ⊓ y') :=
  sends_inf.mpr ⟨h,k⟩

omit [HasInterchange] in
lemma boundary (h : Lands S y) (hz : Rim z)
    {a : Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    ∃ b, Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)) ∧
      shift (motif n a) r ≤ b ∧ vol b ≤ vol y := by
  let d := MatrixIso.unitary (modes W n) _ (fun i => twist_unitary (hz i) (n i))
  have hd (A : ThermalReg W.thermalScale) (x : Cell W A) :
      run (d ⨷ idG) (motif n x) = motif n x := by
    rw [motif, run_par, run_id, ← Cell.base_eq]
    unfold d
    rw [MatrixIso.run_unitary_base]
  refine ⟨run (d ⨷ idG) y, ?_, ?_, (LatticeAction.vol_run ..).le⟩
  · have p := Cell.pushes_run (d ⨷ idG) (motif n S.x)
    rw [hd] at p
    apply p.out
    exact (Sends.trans h (Cell.pushes_run (d ⨷ idG) y).sends).congr
      fun i => (triangle_twist (S.mat i) (z i)).symm
  · have e := (LatticeAction.le_run (d ⨷ idG) ..).mpr low
    rwa [LatticeAction.run_shift, hd] at e

lemma volume (h : Lands S y) {a : Cell W X} {r : ℝ} (low : shift (motif n a) r ≤ y) :
    vol (motif n (S 0)) ≤ vol y := by
  refine vol_max_floor (fun i => triangle_hol (S.mat i)) ?_ _
    (fun _ hz => h.boundary hz low)
  simp_rw [triangle_zero]
  exact (S.pushes 0 live_zero).pack_right _

end Lands

lemma lands_of_twist {y b : Cell W (modes W n ◇ X)}
    (hz : Live z) (hne : ∀ i, z i ≠ 0)
    (h : Sends (motif n S.x) b (fun i => triangle (S.mat i) (n i) (z i)))
    (k : Sends b y (fun i => twist (n i) (z i)⁻¹ ⊗ₖ 1)) :
    Lands S y :=
  (((hz.twist_sends n S.x).trans h).trans k).congr fun i => by
    rw [triangle_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul,
      inv_mul_cancel₀ (hne i), twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

/-! ### Discarding wrap on good windows -/

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
variable {p : Fin P} {u v ε : ℝ}
local notation "N" => length P m

omit [HasInterchange] in
lemma curl_guard (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (peak : Peak N S t z) (ut : u ≤ t) :
    Fare W (fun i => curl (N i) (z i) * into p (m i)) (-(4*L)) := by
  apply Fare.of_bound
  filter_upwards [wk.guard gp ut] with i hi
  apply (norm_curl_into p _ (peak.norm i) peak.pos.le).trans
  exact Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr
    (by rw [mul_neg]; exact neg_le_neg hi))

/-- On a good window, the uncertain tail is negligible: the triangle
really sends into the window innovation. -/
lemma scan_triangle (wk : WidthOK W.thermalScale P m u v L ε) (gp : Good L ε p)
    (h : Box S F L) (hc : Cheap W.toPace (rack N)) (peak : Peak N S t z) (ut : u ≤ t) :
    Sends (motif m S.x) (scan p (feed N S z)) (fun i => triangle (S.mat i) (m i) (z i)) := by
  have peer : ComparableDims W.thermalScale (rack m) (rack N) := (belt_peer ..).symm
  have little := motif_shift peer (curl_guard wk gp peak ut) S.x
  have tail := (spill_sends h hc peak.live).shift (-(4*L))
  rw [shift_shift, show 2*L + -(4*L) = -(2*L) by ring] at tail
  have error := ((little.trans tail).trans ((peak.live.twist_sends N F).shift _)).post
    (h.feed hc peak.live).lower
  have inc := motif_shift peer (.of_bdd (.of_forall fun i => norm_into p (m i))) S.x
  rw [shift_zero] at inc
  have main := inc.trans (feed_pushes N S peak.live).sends
  have k := (main.sub error).congr fun i => (triangle_into_eq ..).symm
  exact (scan_sends p _ k (fun _ => triangle_into_prior _ _ _ _)).congr fun _ => triangle_into ..

/-! ### Two-radius estimate -/

variable (wk : WidthOK W.thermalScale P m u v L ε)
include wk

omit [HasInterchange] in
lemma float_twist (peak : Peak N S t z) (tv : t ≤ v) :
    BoundedSurj W (rack m) (rack m) (fun i => twist (m i) (z i)⁻¹) (ε^2/L) := by
  have e i : twist (m i) (z i)⁻¹ * twist (m i) (z i) = 1 := by
    rw [twist_mul, inv_mul_cancel₀ (peak.ne_zero i), twist_one]
  refine (boundedSurj_iff e).mpr ⟨Fare.of_bound ?_, (peak.live.twist_fare m W).mono wk.fee_pos.le⟩
  filter_upwards [wk.short] with i hi
  apply (norm_twist_le_exp (by rw [norm_inv, peak.norm, radius, Real.exp_neg, inv_inv])
    peak.pos.le).trans
  refine Real.exp_le_exp.mpr ((le_div_iff₀' (W.thermalScale.temp_pos i)).mpr ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left tv
    (mul_nonneg (W.thermalScale.temp_pos i).le (Nat.cast_nonneg _))).trans hi

/-- For a peak in our radii range with low excess volume, the window
adjustment gives a metric spoke; moreover the triangular part lands
inside each adjusted good innovation. -/
lemma make_spoke (h : Box S F L) (hc : Cheap W.toPace (rack N)) (peak : Peak N S t z)
    (ut : u ≤ t) (tv : t ≤ v)
    (budget : vol (feed N S z) ≤ vol (S 0) + ε^2/L) :
    ∃ I : Fin P → Cell W (modes W m ◇ X),
      Spoke (fun p => scan (m := m) (X := X) p) L ε (motif m (S 0)) (feed N S z) I ∧
      ∀ p, Good L ε p → Lands S (I p) := by
  have f := float_twist wk peak tv
  have a := (BoundedSurj.pushes (Y := modes W m) f (cellO W (modes W m))).pack_left (S 0)
  have d (p : Fin P) :=
    BoundedSurj.exists_push (Y := modes W m ◇ X) (f.kron_one X) (scan p (feed N S z))
  choose I g using d
  refine ⟨I, Spoke.of_calls scan_flag wk ?_ (fun _ => scan_repeat ..)
    (h.feed_center hc peak.live) ?_
    (fun p => ⟨call_square (g p) a, call_square a (g p)⟩), fun p gp => ?_⟩
  · rwa [vol_motif]
  · exact (LatticeAction.strip_pack_right ..).mpr f.strip_origin
  · exact lands_of_twist peak.live peak.ne_zero (scan_triangle wk gp h hc peak ut)
      (g p).sends

/-- Center recovery estimate. -/
theorem recovery_estimate [Stabilize.{1,1}] [HasSystem] [AtHeat W]
    {G : ℂ → Stable (Cell W) X} {T : ModeSeries W X} {B a : ℝ}
    (tuned : T.Tuned N ε B a)
    (tracks : Tracks G T u v L ε)
    (hp : p.val = P/2) :
    dist (Stable.pure (cellO W (modes W m)) ⊠ G 0)
      (Stable.pure (scan p (T.nil N))) ≤ 1000*ε := by
  have hc : Cheap W.toPace (rack N) := wk.mild_belt (AtHeat.temp_eq (W := W))
  have hn := wk.length_tendsto
  obtain ⟨A,b,R,D,box,lines⟩ := tracks.obtain_pad wk.one_L wk.pos
  obtain ⟨z₁,k₁⟩ := obtain_peak R wk.u_pos hc hn
  obtain ⟨z₂,k₂⟩ := obtain_peak R wk.v_pos hc hn
  obtain ⟨outer,v₁⟩ := lines.outer tracks hc hn k₁ (tuned.grid b)
  obtain ⟨inner,v₂⟩ := lines.inner tracks hc hn k₂
  obtain ⟨I,s,i⟩ := make_spoke wk box hc k₁ le_rfl wk.uv v₁
  obtain ⟨J,t,j⟩ := make_spoke wk box hc k₂ wk.uv le_rfl v₂
  have pair (q) (gq : Good L ε q) :=
    ((i q gq).inf (j q gq)).volume (le_inf (s.strip q).lower (t.strip q).lower)
  have middle : dist (scan p (adjoin (T.nil N) b)) (motif m (R 0)) ≤ 64*ε := by
    apply s.recover t scan_flag wk pair (fun _ => scan_repeat ..) inner
      (tuned.monotone_adjoin b) _ hp
    apply (dist_triangle _ (adjoin (T.cyclic N) b) _).trans
    rw [dist_adjoin]
    exact (add_le_add outer (tuned.error wk.pos wk.small hn)).trans (by linarith only [wk.pos])
  apply (lines.export_dist _).trans
  rw [← scan_adjoin]
  exact (add_le_add le_rfl middle).trans (by linarith only [wk.pos])

end

universe v

theorem Recovery.of_estimates : HasInterchange → Recovery.{v} := by
  intro k
  exact ⟨fun wk tuned tracks _ hp => recovery_estimate wk tuned tracks hp⟩

end OAI.NumberTheory.Transcendence.Schanuel.Winding
