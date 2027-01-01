/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/SumTransfer.lean`),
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
import Mathlib.Analysis.SumIntegralComparisons
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorSolution

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Direct sums of presentation representatives

A register-indexed family (possibly asymptotically unbounded length) of
states has a candidate "batch" or direct sum, which we also want to manipulate
as one state, with the lattice, tensor and arrow calculus intact. Here we work
at the level of representatives. We provide a **predicate**, the candidate being
an explicit argument. Thus e.g. the batch after applying a family of gates can
be inferred by pushing the batch by the blocked matrix, rather than needing
a general direct-sum operator defined on arbitrary families.

The predicate essentially requires **literal** arrows along
component inclusions and projections. We can operate on such arrows uniformly,
while a volume-based defect allowed in each arrow would not work so well.
This file covers lattice/arrow operations on batch representatives, the
raw volume estimate of the tagged batch and scalar transfer.
The general transfers of volume and metric will come later.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Matrix Filter
open scoped Kronecker

/-! ### Component inclusions and projections -/

section
variable {J : Type*} [DecidableEq J]
variable (X : Type*) [DecidableEq X]

/-- Projection onto component j. -/
def eye (j : J) : Matrix X (J × X) ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix (Prod.mk j) id

/-- Inclusion from component j. -/
def pin (j : J) : Matrix (J × X) X ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix id (Prod.mk j)

lemma eye_apply (j : J) (x y) : eye X j x y = if (j,x) = y then 1 else 0 :=
  Matrix.one_apply
lemma pin_apply (j : J) (x y) : pin X j x y = if x = (j,y) then 1 else 0 :=
  Matrix.one_apply

variable [Fintype X]

lemma pin_mulVec (j : J) (x : X → ℂ) (k y) :
    (pin X j *ᵥ x) (k,y) = if k = j then x y else 0 := by
  simp [mulVec, dotProduct, pin_apply, ite_and]

variable [Fintype J]

lemma eye_mulVec (j : J) (x : J × X → ℂ) (y) :
    (eye X j *ᵥ x) y = x (j,y) := by
  simp [mulVec, dotProduct, eye_apply]

lemma pin_eye (J) [Fintype J] [DecidableEq J] : ∑ j : J, pin X j * eye X j = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, eye_apply, pin_apply, ite_and, Matrix.one_apply]

variable {X} {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma eye_block (M : J → Matrix Y X ℂ) (j : J) :
    eye Y j * rowBlockDiagonal M = M j * eye X j := by
  ext y ⟨k,x⟩
  simp only [Matrix.mul_apply, eye_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ,
    ite_true]
  simp [rowBlockDiagonal_apply, ite_and]

lemma block_pin (M : J → Matrix Y X ℂ) (j : J) :
    rowBlockDiagonal M * pin X j = pin Y j * M j := by
  ext ⟨k,y⟩ x
  simp [Matrix.mul_apply, pin_apply, rowBlockDiagonal_apply, ite_and]
  split <;> simp_all

end

variable {ι : Type} {W : Env ι}

abbrev Index (J : Reg ι) := ∀ i, J i
/-- Representative at register dimension scale. -/
abbrev Sample (W : Env ι) (X : Reg ι) := Rep W X.bulk X

lemma dim_one_le (J : Reg ι) (i) : 1 ≤ J.dim i :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma fits (W : Env ι) (J X : Reg ι) : W.Fits X.bulk (J.prod X).bulk :=
  Pace.fits_of_le fun i => by
    rw [Reg.bulk_prod, Bulk.mul_apply]
    exact le_mul_of_one_le_left (X.bulk.pos i).le (dim_one_le J i)

lemma fits_more (J : Reg ι) {X Y : Reg ι} (h : W.Fits X.bulk Y.bulk) :
    W.Fits (J.prod X).bulk (J.prod Y).bulk := by
  rw [Reg.bulk_prod, Reg.bulk_prod]
  exact (W.fits_refl _).mul h

/-- A family of representatives p laced to a batch q. -/
structure Laced (J X : Reg ι) (p : Index J → Sample W X) (q : Sample W (J.prod X)) : Prop where
  curtain : ∃ f : ∀ i, J i → PP (X i), ∀ j i, (p j).pp i = f i (j i)
  fromEye (j) : q.Lit ((p j).rescale (fits W J X)) (fun i => eye _ (j i))
  viaPin (j) : ((p j).rescale (fits W J X)).Lit q (fun i => pin _ (j i))

section
variable {d : Bulk ι} {X Y : Frame ι} [Kit]
  {p p' : Rep W d X} {q q' : Rep W d Y} {M : Mats Y X}

lemma lit_join (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.merge p' 1).Lit (q.merge q' 1) M := by
  apply Rep.merge_lit.mpr
  simp only [Pi.one_apply, Matrix.mul_one]
  exact ⟨h.post (Rep.lit_merge_left ..), k.post (Rep.lit_merge_right ..)⟩

lemma lit_meet (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.guardAlong p' 1).Lit (q.guardAlong q' 1) M := by
  apply Rep.lit_guardAlong.mpr
  simp only [Pi.one_apply, Matrix.one_mul]
  exact ⟨h.pre (Rep.guardAlong_lit_left ..), k.pre (Rep.guardAlong_lit_right ..)⟩

lemma lit_shift (h : p.Lit q M) (s : ℝ) :
    (p.shift s).Lit (q.shift s) M := by
  rw [Rep.shift, Rep.shift, Rep.push_lit]
  simp_rw [← dilation_mul]
  exact (Rep.lit_push ..).comp h

end

section
variable {c d e : Bulk ι} {X Y : Frame ι}

lemma rescale_merge (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.merge q M).rescale h = (p.rescale h).merge (q.rescale h) M := by
  ext; simp

lemma rescale_guard (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.guardAlong q M).rescale h = (p.rescale h).guardAlong (q.rescale h) M := by
  ext; simp

lemma rescale_shift (p : Rep W d X) (s : ℝ) (h : W.Fits d e) :
    (p.shift s).rescale h = (p.rescale h).shift s := by
  ext; simp

lemma rescale_push (p : Rep W d X) (M : Mats Y X) (hs : ∀ i, Surj (M i)) (h : W.Fits d e) :
    (p.push Y M hs).rescale h = (p.rescale h).push Y M hs := by
  ext; simp

lemma rescale_rescale (p : Rep W c X) (h : W.Fits c d) (k : W.Fits d e) :
    (p.rescale h).rescale k = p.rescale (h.trans k) := rfl

end

namespace Laced

variable [Kit] {J X Y : Reg ι} {p p' : Index J → Sample W X}
  {q q' : Sample W (J.prod X)}

lemma join (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).merge (p' j) 1) (q.merge q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).merge (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_merge]; exact lit_join (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_merge]; exact lit_join (h.viaPin j) (k.viaPin j)

lemma meet (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).guardAlong (p' j) 1) (q.guardAlong q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).guardAlong (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_guard]; exact lit_meet (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_guard]; exact lit_meet (h.viaPin j) (k.viaPin j)

lemma shift (h : Laced J X p q) (s : ℝ) :
    Laced J X (fun j => (p j).shift s) (q.shift s) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).shift (W.t i) s, fun j i => by simp [hf]⟩
  fromEye j := by rw [rescale_shift]; exact lit_shift (h.fromEye j) _
  viaPin j := by rw [rescale_shift]; exact lit_shift (h.viaPin j) _

lemma push (h : Laced J X p q) (e : W.Fits X.bulk Y.bulk)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i))) :
    Laced J Y (fun j => ((p j).rescale e).push Y _ (fun i => hs i (j i)))
      ((q.rescale (fits_more J e)).push (J.prod Y) _ hs') where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).push _ (hs i t), fun j i => by simp [hf]⟩
  fromEye j := by
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    simp_rw [eye_block]
    have H := (h.fromEye j).rescale (fits_more J e)
    rw [rescale_rescale] at H
    exact ((Rep.lit_push _ Y _ (fun i => hs i (j i))).comp H :)
  viaPin j := by
    have H := (Rep.lit_push _ (J.prod Y) _ hs').comp ((h.viaPin j).rescale (fits_more J e))
    simp only [block_pin] at H
    rw [rescale_rescale] at H
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    exact H

end Laced

/-! ## Tagged sum as candidate -/

def Cheap (W : Pace ι) (J : Reg ι) : Prop :=
  W.Mild (fun i => Real.log (J.dim i))

section
variable {I X : Type} [Fintype I] [Nonempty I]

/-- Reindexed tagged sum. -/
@[implicit_reducible]
def sack (f : I → PP X) : PP (I × X) :=
  (PP.sigma f).reindex (Equiv.sigmaEquivProd I X)

lemma sack_size [Fintype X] (f : I → PP X) :
    (sack f).size = ∑ t, (f t).size := by
  rw [sack, PP.size_reindex, PP.size_sigma]

lemma sack_rad (f : I → PP X) {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    (sack f).portLayout.rad ≤ r :=
  PortLayout.rad_sigma_le _ h

lemma sack_vol [Fintype X] [Totals] (f : I → PP X) (b : VolumeData)
    {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    |(sack f).vol b - (∑ t, (f t).vol b) / Fintype.card I| ≤
      ((sack f).size / Fintype.card (I × X)) * r * Real.log (Fintype.card I) := by
  rw [sack_size]
  unfold sack PP.vol
  rw [Totals.reindex, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card X : ℝ), ← sub_div, abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ Fintype.card I * Fintype.card X by positivity),
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Totals.sigma b f h) (by positivity)

end

variable {J X : Reg ι}

lemma choose_worst (J : Reg ι) (f : ∀ i, J i → ℝ) : ∃ j : Index J, ∀ i t, f i t ≤ f i (j i) :=
  Classical.skolem.mp fun i => Finite.exists_max (f i)

variable {p : Index J → Sample W X} {f : ∀ i, J i → PP (X i)}

/-- Lacing by tagged sum. First construct the representative. -/
@[implicit_reducible]
def parcel (hf : ∀ j i, (p j).pp i = f i (j i)) : Sample W (J.prod X) where
  pp i := sack (f i)
  size := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).size)
    apply (p j).size.of_le
    intro i
    rw [hf, sack_size, Reg.bulk_prod, Bulk.mul_apply]
    simp only [Reg.bulk_apply]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (X.dim_pos i).le
    rw [div_le_iff₀' (J.dim_pos i)]
    exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])
  rad := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
    apply (p j).rad.of_le
    intro i
    rw [hf]
    exact div_le_div_of_nonneg_right (sack_rad _ (hj i)) (W.eps_pos i).le

open Topology

lemma parcel_vol [Totals] (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    (parcel hf).vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
  let s i := (sack (f i)).size / (J.prod X).dim i
  have hm : W.Mild s := (parcel hf).size
  have h := (hm.mul (p j).rad (fun i => div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)).mul hc
    (fun i => Real.log_nonneg (dim_one_le J i))
  simp only [hf] at h
  have t := h.tendsto (fun i => mul_nonneg (mul_nonneg
    (div_nonneg (PP.size_nonneg _) ((J.prod X).dim_pos i).le)
    (div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)) (Real.log_nonneg (dim_one_le J i)))
  rw [Rep.vol, trim_eq_iff]
  apply squeeze_zero_norm _ t
  intro i
  rw [Real.norm_eq_abs, ← mul_assoc, mul_left_comm (W.eps i), mul_comm (W.eps i),
    div_mul_cancel₀ _ (W.eps_pos i).ne']
  exact sack_vol (f i) (W.bell i) (hj i)

/-! ## Scalar array transfer -/

/-- Averages on batch indices. -/
def Mean (U : Filter ι) (J : Reg ι) (x : Index J → ℝ) (a : ℝ) : Prop :=
  ∃ r : ∀ i, J i → ℝ, (∀ j, Tendsto (fun i => r i (j i)) U (𝓝 (x j))) ∧
    Tendsto (fun i => (∑ t, r i t) / J.dim i) U (𝓝 a)

namespace Mean

variable {U : Filter ι} {x y : Index J → ℝ} {a b : ℝ}

lemma const (c : ℝ) : Mean U J (fun _ => c) c := by
  refine ⟨(fun _ _ => c), fun _ => tendsto_const_nhds,
    tendsto_const_nhds.congr fun i => ?_⟩
  simp [Frame.dim]

lemma add (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j + y j) (a+b) := by
  obtain ⟨r, hr, hr'⟩ := h
  obtain ⟨s, hs, hs'⟩ := k
  refine ⟨(fun i t => r i t + s i t), fun j => (hr j).add (hs j), ?_⟩
  simpa only [Finset.sum_add_distrib, add_div] using hr'.add hs'

lemma mul (h : Mean U J x a) (c : ℝ) :
    Mean U J (fun j => c * x j) (c*a) := by
  obtain ⟨r, hr, hr'⟩ := h
  refine ⟨(fun i t => c * r i t), fun j => (hr j).const_mul c, ?_⟩
  simpa only [← Finset.mul_sum, mul_div_assoc] using hr'.const_mul c

lemma sub (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j - y j) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma sum {K : Type*} (s : Finset K) (x : K → Index J → ℝ) (a : K → ℝ)
    (h : ∀ k, Mean U J (x k) (a k)) :
    Mean U J (fun j => ∑ k ∈ s, x k j) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (U := U) (J := J) 0
  | insert w s hw ih =>
    simp only [Finset.sum_insert hw]
    exact (h w).add ih

variable [U.NeBot]

lemma le_some (h : Mean U J x a) : ∃ j, a ≤ x j := by
  obtain ⟨r, hr, k⟩ := h
  obtain ⟨j, hj⟩ := choose_worst J r
  refine ⟨j, le_of_tendsto_of_tendsto' k (hr j) (fun i => ?_)⟩
  rw [div_le_iff₀' (J.dim_pos i)]
  exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])

lemma le (h : Mean U J x a) (k : Mean U J y b) (g : ∀ j, x j ≤ y j) : a ≤ b := by
  obtain ⟨j, hj⟩ := (h.sub k).le_some
  exact sub_nonpos.mp (hj.trans (sub_nonpos.mpr (g j)))

lemma unique (h : Mean U J x a) (k : Mean U J x b) : a = b :=
  le_antisymm (h.le k fun _ => le_rfl) (k.le h fun _ => le_rfl)

open MeasureTheory

/-- Integrate an antitone family; the one-sided limit inequality suffices,
so no uniform tail control needed. -/
lemma integral_le
    {F : Index J → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, Mean U J (fun j => F j t) (g t))
    (hmono : ∀ j, Antitone (F j)) (hnn : ∀ j t, 0 ≤ F j t)
    (hi : ∀ j, IntegrableOn (F j) (Set.Ioi 0) volume)
    (hg : IntegrableOn g (Set.Ioi 0) volume)
    (hx : Mean U J x a) (hf : ∀ j, (∫ t in Set.Ioi 0, F j t) ≤ x j) :
    (∫ t in Set.Ioi 0, g t) ≤ a := by
  suffices ∀ δ : ℝ, 0 < δ → (∫ t in Set.Ioi 0, g t) ≤ δ * g 0 + a by
    have hc : Tendsto (fun δ => δ * g 0 + a) (𝓝[>] 0) (𝓝 a) := by
      have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.mul_const (g 0)).add_const a
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono this)
  intro δ hδ
  have hma : AntitoneOn (fun t => g (δ*t)) (Set.Ici 0) :=
    fun _ _ _ _ e => (h _).le (h _) (fun j => hmono j (mul_le_mul_of_nonneg_left e hδ.le))
  have nn (t) : 0 ≤ g (δ*t) := (const 0).le (h _) fun j => hnn j _
  have hs := hma.summable_of_integrableOn_Ioi_zero
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa)) (fun t _ => nn t)
  have hit := hma.integral_le_tsum hs (fun t _ => nn t)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, hs.tsum_eq_zero_add,
    Nat.cast_zero, mul_zero] at hit
  rw [inv_mul_le_iff₀ hδ, mul_add] at hit
  apply hit.trans
  apply add_le_add le_rfl
  apply le_of_tendsto' (((summable_nat_add_iff 1).mpr hs).hasSum.tendsto_sum_nat.const_mul δ)
  intro n
  apply ((sum _ (fun i j => F j (δ * ↑(i+1 : ℕ))) _ (fun i => h _)).mul δ).le hx
  intro j
  have anti : Antitone (fun t => F j (δ*t)) :=
    fun _ _ e => hmono j (mul_le_mul_of_nonneg_left e hδ.le)
  have e := (anti.antitoneOn (Set.Icc 0 (n : ℝ))).sum_range_le_integral
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa using hi j)) (fun t _ => hnn j _)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, le_inv_mul_iff₀ hδ] at e
  exact e.trans (hf j)

end Mean

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch
end

end

/-!
# Volume transfer for laced batches

If we have two laced batches of the same representatives, and the batch
index type isn't too big, we can get literal arrows between the batches in
both directions: just sum the arrows through the components.

For this comparison we can **uniformize** expense bounds: among finitely
many upper rays (possible budgets), choose an inclusion-minimum. Then use
the TP sum rule. Comparing with tagged direct sum yields transfer of
volume; volume of any batch can now be read as a limit of averages.

The arrow comparison here is for the same representatives on components!
Transfer of relations *modulo* representative equivalence uses a different
argument via volume comparisons, below. We also give another basic batch:
repeating a representative arbitrarily many times (by tensoring).

`Tabulates J x y` is the Cell-level predicate. We deduce transfer of
metric estimates by integrating call transfers. For compatibility
with pushes, see `Tabulates.push`. Compatibility with repeat
will use the representative result here and the representative
description of tensor.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Tensor Matrix Filter
open scoped Kronecker

variable {ι : Type} {W : Env ι} {J : Reg ι}

section

variable {d : Bulk ι} {X Y : Frame ι}
  (p : Rep W d X) (q : Rep W d Y)
  (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)

/-- Summing literal arrows indexed by a cheap set. -/
lemma lit_sum (hc : Cheap W.toPace J)
    (h : ∀ j : Index J, p.Lit q (fun i => M i (j i))) :
    p.Lit q (fun i => ∑ t, M i t) := by
  let budgets (i) (t : J i) : UpperSet ℝ :=
    ⟨{a | ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E a ∧
        (p.pp i).Action (q.pp i) (M i t) E}, by
      rintro _ _ hab ⟨E, ha, hE⟩
      exact ⟨E, ha.mono (W.t_pos i) hab, hE⟩⟩
  choose j hj using fun i => Finite.exists_max (budgets i)
  obtain ⟨a, ha, k⟩ := h j
  have b : W.Mild (fun i => bits (J i)) := by
    simpa only [bits, Nat.card_eq_fintype_card, Real.logb, div_eq_inv_mul, Frame.dim] using
      Pace.Mild.const_mul hc (show 0 ≤ (Real.log 2)⁻¹ by positivity)
  let r i := 2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i
  have rM : W.Mild (fun i => r i / W.eps i) := by
    -- Same accounting as in Cost's kit argument.
    simp only [r, add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact ((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t
  refine ⟨fun i => a i + r i * bits (J i), ?_, ?_⟩
  · simpa only [add_div, div_mul_eq_mul_div] using ha.add (rM.mul b (fun i => bits_nonneg _))
  · filter_upwards [k] with i hi
    have all (t) : ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
        (p.pp i).Action (q.pp i) (M i t) E :=
      hj i t hi
    choose E he he' using all
    exact ⟨_, Cost.sum (W.t_pos i) he, PP.action_sum _ (fun t _ => he' t)⟩

end

section
variable {X : Reg ι} {p : Index J → Sample W X} {q q' : Sample W (J.prod X)}

lemma Laced.lit [Kit] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.Lit q' 1 :=
  (lit_sum (J := J) q q' (fun i t => pin (X i) t * eye (X i) t) hc
    (fun j => (k.viaPin j).comp (h.fromEye j))).congr
    (.of_forall fun i => pin_eye (X i) (J i))

lemma Laced.unique [Sound] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.lat = q'.lat :=
  le_antisymm (h.lit k hc).lat_le (k.lit h hc).lat_le

end

/-! ### Lacing the tagged sum -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (f : I → PP X) (j : I)

lemma sack_eye :
    (sack f).Action (f j) (eye X j) (PortLayout.tagOut (fun t => (f t).portLayout) j) := by
  intro v x hx
  have hy := (PP.sol_reindex ..).mp hx
  have hz := PP.sigma_out f j hy
  rw [probe_mulVec] at hz
  rw [show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact hz

lemma sack_pin :
    (f j).Action (sack f) (pin X j) (PortLayout.tagIn (fun t => (f t).portLayout) j) := by
  intro v x hx
  apply (PP.sol_reindex (PP.sigma f) (Equiv.sigmaEquivProd I X) ..).mpr
  have hy := PP.sigma_in f j hx
  have e : ((pin X j *ᵥ x) ∘ Equiv.sigmaEquivProd I X) = (probe (Sigma.mk j))ᵀ *ᵥ x := by
    ext ⟨k,y⟩
    change (pin X j *ᵥ x) (k,y) = _
    rw [pin_mulVec]
    by_cases h : k = j
    · subst k
      simp [mulVec, dotProduct, probe_apply]
    · simp [mulVec, dotProduct, probe_apply, h, Ne.symm h]
  rwa [e]

end

section
variable {X : Reg ι} {p : Index J → Sample W X}

lemma laced_parcel {f : ∀ i, J i → PP (X i)}
    (hf : ∀ j i, (p j).pp i = f i (j i)) :
    Laced J X p (parcel hf) where
  curtain := ⟨_, hf⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagOut (W.t i) (fun t => (f i t).portLayout) (j i), sack_eye (f i) (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagIn (W.t i) (fun t => (f i t).portLayout) (j i), sack_pin (f i) (j i)⟩


lemma Laced.vol [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    {f : ∀ i, J i → PP (X i)} (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    q.vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  rw [← Rep.vol_lat, h.unique (laced_parcel hf) hc, Rep.vol_lat, parcel_vol hf hc]

lemma Laced.mean [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    (hc : Cheap W.toPace J) {x : Index J → ℝ} {a : ℝ}
    (hp : ∀ j, ShiftedLattice.vol (p j).lat = algebraMap ℝ _ (x j))
    (hq : ShiftedLattice.vol q.lat = algebraMap ℝ _ a) :
    Mean W.U J x a := by
  obtain ⟨f,hf⟩ := h.curtain
  refine ⟨fun i t => (f i t).vol (W.bell i), fun j => ?_, ?_⟩
  · have k := hp j
    simpa only [vol_floor_lat, hf, trim_tendsto_iff] using k
  · rwa [← trim_tendsto_iff, ← h.vol hf hc, ← Rep.vol_lat]

end

/-! ### Lacing a repeat -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X]

omit [DecidableEq I] [DecidableEq X] in
lemma sol_repeat (p : PP X) (s : ℝ) (v : I × p.portLayout.port → ℂ) (x : I × X → ℂ) :
    ((PP.wire s I).prod p).Sol v x ↔ ∀ j : I, p.Sol (fun a => v (j,a)) (fun i => x (j,i)) :=
  (PP.sol_prod_swap ..).trans (p.sol_prod_wire_right s (v ∘ Prod.swap) (x ∘ Prod.swap))

lemma repeat_eye (p : PP X) (s : ℝ) (j : I) :
    ((PP.wire s I).prod p).Action p (eye _ j) (probe (Prod.mk j)) := by
  intro v x hx
  rw [probe_mulVec, show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact (sol_repeat p s v x).mp hx j

lemma repeat_pin (p : PP X) (s : ℝ) (j : I) :
    p.Action ((PP.wire s I).prod p) (pin _ j) (probe (Prod.mk j))ᵀ := by
  intro v x hx
  rw [probe_transpose_mulVec (Prod.mk_right_injective j)]
  apply (sol_repeat p s _ _).mpr
  intro k
  by_cases h : k = j
  · subst k
    simpa only [(Prod.mk_right_injective j).extend_apply, pin_mulVec, ↓reduceIte] using hx
  · have e : (fun a => Function.extend (Prod.mk j) v (0 : I × p.portLayout.port → ℂ) (k,a)) = 0 :=
      funext fun a => Function.extend_apply' _ _ _ (by simp [Ne.symm h])
    rw [e]
    simp only [pin_mulVec, ite_eq_right h]
    exact p.sol_zero

omit [DecidableEq I] in
lemma repeat_cost (t s : ℝ) (m : PortLayout) (j : I) :
    Cost t ((PortLayout.atom s I).prod m) m (probe (Prod.mk j)) 0 :=
  Cost.probe t (Prod.mk_right_injective j) (fun z _ _ h => ⟨(PortLayout.atom s I).net.refl z j, h⟩)

end

lemma laced_repeat (J X : Reg ι) (p : Sample W X) (q : Sample W (J.prod X))
    (e : ∀ i, q.pp i = (PP.wire 0 (J i)).prod (p.pp i)) :
    Laced J X (fun _ => p) q where
  curtain := ⟨fun i _ => p.pp i, fun _ _ => rfl⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, repeat_cost _ _ (p.pp i).portLayout (j i), repeat_eye (p.pp i) _ (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, (repeat_cost _ _ (p.pp i).portLayout (j i)).transpose, repeat_pin (p.pp i) _ (j i)⟩

/-! ## Cell-level batches -/

open ShiftedLattice

variable [Sound] {X Y : ThermalReg W.thermalScale}

/-- Candidate direct sum across the index register. -/
def Tabulates (J : Reg ι) (x : Index J → Cell W X)
    (y : Cell W ((J.post W).prod X)) : Prop :=
  ∃ p q, Laced J X p q ∧ (∀ j, (p j).lat = (x j).val) ∧ q.lat = y.val

namespace Tabulates

variable {x x' : Index J → Cell W X} {y y' : Cell W ((J.post W).prod X)}

lemma sup (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.join k, fun j => ?_, ?_⟩
  · rw [Rep.merge_lat, hp, hr, Lat.merge_one, Cell.val_sup]
  · rw [Rep.merge_lat, hq, hs, Lat.merge_one, Cell.val_sup]

lemma inf (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.meet k, fun j => ?_, ?_⟩
  · rw [Rep.guardAlong_lat, hp, hr, Lat.guardAlong_one, Cell.val_inf]
  · rw [Rep.guardAlong_lat, hq, hs, Lat.guardAlong_one, Cell.val_inf]

lemma shift (h : Tabulates J x y) (s : ℝ) :
    Tabulates J (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.shift s, fun j => ?_, ?_⟩
  · rw [Rep.shift_lat, hp, Cell.val_shift]
  · rw [Rep.shift_lat, hq, Cell.val_shift]

lemma push (h : Tabulates J x y) (e : W.Fits X.bulk Y.bulk)
    {z : Index J → Cell W Y} {w : Cell W ((J.post W).prod Y)}
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i)))
    (hz : ∀ j, ((x j).val.rescale e).push Y.toFrame _ (fun i => hs i (j i)) = (z j).val)
    (hw : (y.val.rescale (fits_more J e)).push (J.prod Y) _ hs' = w.val) :
    Tabulates J z w := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.push e M hs hs', fun j => ?_, ?_⟩
  · rw [Rep.push_lat, Rep.rescale_lat, hp, hz]
  · rw [Rep.push_lat, Rep.rescale_lat, hq, hw]

lemma volume (h : Tabulates J x y) (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => vol (x j)) (vol y) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  apply h.mean hc
  · intro j
    rw [hp, ← Cell.liftH_vol, liftH_ht]
  · rw [hq, ← Cell.liftH_vol, liftH_ht]

lemma gap (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => ShiftedLattice.gap (x j) (x' j)) (ShiftedLattice.gap y y') :=
  ((h.sup k).volume hc).sub (k.volume hc)

lemma le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (g : ∀ j, x j ≤ x' j) : y ≤ y' :=
  gap_le_zero.mp ((h.gap k hc).le (.const 0) fun j => gap_le_zero.mpr (g j))

lemma strip (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r :=
  ⟨h.le (k.shift r) hc fun j => (g j).1,
   k.le (h.shift r) hc fun j => (g j).2⟩

lemma calls (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (s : ℝ) : Mean W.U J (fun j => call (x j) (x' j) s) (call y y' s) :=
  k.gap (h.shift s) hc

/-- Transfer of metric estimates with a constraint on the mean.
No uniform bound or tail control on the family is required. -/
lemma dist_sq_le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {a : Index J → ℝ} {b : ℝ} (hm : Mean W.U J a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) :
    dist y y' ^ 2 ≤ b := by
  rw [Priced.dist_sq, ← le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Mean.integral_le (F := fun j t => call (x j) (x' j) t + call (x' j) (x j) t)
    (hx := hm.mul 2⁻¹)
  · exact fun t => (h.calls k hc t).add (k.calls h hc t)
  · exact fun _ => (call_anti ..).add (call_anti ..)
  · exact fun _ _ => add_nonneg (call_nonneg ..) (call_nonneg ..)
  · exact fun _ => (integrable_call ..).add (integrable_call ..)
  · exact (integrable_call ..).add (integrable_call ..)
  · intro j
    rw [le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2), ← Priced.dist_sq]
    exact g j

end Tabulates

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch
