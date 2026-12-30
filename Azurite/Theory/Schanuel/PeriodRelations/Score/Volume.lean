/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/Score/Volume.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.PeriodRelations.Score.Bounds
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Volume
public import Azurite.Theory.Schanuel.PeriodRelations.Score.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Vec

set_option linter.all false -- as in the upstream build

/-!
# Cold scored generator volume

Sending the hub height to infinity as for thermal volumes; this time
the coefficients still live over the trivially valued field.

* `Gen.coldVolume`, `Gen.coldTotal` volume (per row), total volume
* `tendsto_coldVolume` limit
* `tendsto_coldVolume_hub` same limit allowing a hub score

Here one needs the price to be tight (it values wires at cost)
but not e.g. its full suite of convexity properties.
-/

/-!
## Matrix rules and hub inequality for scores

The tensor cost of a matrix product is at most the sum of the costs
of the factors, provided scores are compatible. Invertible changes at
a single site are accordingly free. Also a precise scored-wire estimate,
useful for moving a site whilst shifting scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

open Schanuel.ThermalPrice
open Matrix hiding vec

variable {Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
variable {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}

lemma rate_mat (v : Profile)
    {s : X × Y → ℝ} {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (hs : IsScore (L.prod M) s) (ht : IsScore (M.prod N) t)
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ s (x,y) + t (y,z)) :
    rate v (L.prod N) (vec (A * B)) u ≤
      rate v (L.prod M) (vec A) s * rate v (M.prod N) (vec B) t := by
  rw [← rate_mul v _ _ hs ht]
  have hf : ((L.prod N).prod M).Local ((L.prod M).prod (M.prod N))
      (fun z => ((z.1.1,z.2), (z.2,z.1.2))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.2,e.1.2⟩⟩
  refine rate_pull_contract v (hs.prod ht) hf (Layout.pure_const _ 1) ?_ ?_
  · simp [vec, Matrix.mul_apply]
  · exact fun _ _ he _ => h _ _ _ (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma vec_ne {A : Matrix X Y ℂ} (h : A ≠ 0) : vec A ≠ 0 :=
  fun he => h (Matrix.ext fun x y => congrFun he (x,y))

lemma fee_mat (v : Profile)
    {s : X × Y → ℝ} {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (hs : IsScore (L.prod M) s) (ht : IsScore (M.prod N) t)
    {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} (hne : A * B ≠ 0)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ s (x,y) + t (y,z)) :
    fee v (L.prod N) (vec (A * B)) u ≤
      fee v (L.prod M) (vec A) s + fee v (M.prod N) (vec B) t := by
  have hA : A ≠ 0 := by rintro rfl; simp at hne
  have hB : B ≠ 0 := by rintro rfl; simp at hne
  rw [← Real.exp_le_exp, Real.exp_add,
    exp_fee _ _ _ (vec_ne hne), exp_fee _ _ _ (vec_ne hA), exp_fee _ _ _ (vec_ne hB)]
  exact rate_mat v hs ht _ _ h

/-- Row operation at a site. -/
lemma rate_rows (v : Profile) (a : Plane)
    {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (ht : IsScore ((Layout.atom a Y).prod N) t)
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ t (y,z)) :
    rate v ((Layout.atom a X).prod N) (vec (A * B)) u ≤
      rate v ((Layout.atom a Y).prod N) (vec B) t := by
  have ha : ((Layout.atom a X).prod (Layout.atom a Y)).At a (vec A) :=
    fun _ _ e => congrArg _ (Prod.ext (e.1 rfl) (e.2 rfl))
  refine (rate_mat v (IsScore.zero _) ht A B (by simpa using h)).trans ?_
  rw [rate_plain]
  refine mul_le_of_le_one_left (rate_nonneg ..) (v.le_one ha.pure)

lemma rate_rows_unit (v : Profile) (a : Plane) [DecidableEq X]
    {s : Z → ℝ} (hs : IsScore N s)
    {A : Matrix X X ℂ} (ha : IsUnit A) (B : Matrix X Z ℂ) :
    rate v ((Layout.atom a X).prod N) (vec (A * B)) (fun z => s z.2) =
      rate v ((Layout.atom a X).prod N) (vec B) (fun z => s z.2) := by
  have ht := hs.pull ((Layout.atom a X).local_snd N)
  apply le_antisymm (rate_rows (u := fun z => s z.2) v a ht A B (fun _ _ _ _ _ => le_rfl))
  obtain ⟨A,rfl⟩ := ha
  apply le_trans _ (rate_rows (u := fun z => s z.2) v a ht (A⁻¹).val (A.val * B) (fun _ _ _ _ _ => le_rfl))
  rw [← Matrix.mul_assoc, A.inv_mul, Matrix.one_mul]

/-! ### Wires -/

lemma fee_one (v : Profile) (a b : Plane) [DecidableEq X] :
    fee v (Layout.wire a b X) (vec (1 : Matrix X X ℂ)) 0 =
      v.overhead {a,b} * Real.log (Fintype.card X) := by
  have he : vec (1 : Matrix X X ℂ) = wire X ℂ := by
    funext p
    simp [vec, wire, Matrix.one_apply]
  rw [he, fee_plain, v.wire_eq, Real.log_rpow (by norm_num),
    bits, mul_assoc, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    Nat.card_eq_fintype_card]

lemma fee_delta (v : Profile) {s : X → ℝ} (hs : IsScore L s) [DecidableEq X] (z : X) :
    fee v L (fun x => if x = z then 1 else 0) s = s z := by
  let T : X → ℂ := fun x => if x = z then 1 else 0
  have hz : T ≠ 0 := fun e => by simpa [T] using congrFun e z
  have hp : L.Pure T := Layout.pure_eq L.local_id (L.local_const L z)
  rw [fee_congr v hs (IsScore.const L (s z)) (by simp), fee_const v L hz,
    le_antisymm (v.le_one hp) (v.one_le _ hz), Real.log_one, zero_add]

lemma fee_one_score (v : Profile) {a b : Plane} {s : X × X → ℝ}
    (hs : IsScore (Layout.wire a b X) s)
    {d : ℝ} (hd : v.overhead {a,b} = d) (hd0 : 0 < d)
    [DecidableEq X] :
    fee v (Layout.wire a b X) (vec (1 : Matrix X X ℂ)) s =
      d * Real.log (∑ x, Real.exp (s (x,x) / d)) := by
  subst d
  let T (x : X) (p : X × X) : ℂ := if p = (x,x) then 1 else 0
  have hL : (Layout.wire a b X).supp ⊆ (↑({a,b} : Finset Plane) : Set Plane) := by
    intro i hi
    rcases Layout.supp_prod _ _ hi with h | h
    · have : i = a := Layout.supp_atom _ _ h
      simp [this]
    · have : i = b := Layout.supp_atom _ _ h
      simp [this]
  have hb : Profile.Block {a,b} (Layout.wire a b X) T := by
    intro i hi x y p q e hp hq
    simp [T] at hp hq
    subst p; subst q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · exact e.1 h
    · exact e.2 h
  have he : vec (1 : Matrix X X ℂ) = ∑ x, T x := by
    ext ⟨p,q⟩
    simp [vec, Matrix.one_apply, T, ite_and, eq_comm]
  have hz : ∀ x, T x ≠ 0 := fun x e => by simpa [T] using congrFun e (x,x)
  rw [he, fee_direct hs hL hd0 hb hz]
  simp only [T, fee_delta v hs]

open Filter Topology

lemma log_sum_exp_centered (s : X → ℝ) :
    Tendsto
      (fun d : ℝ => d * Real.log (∑ x, Real.exp (s x / d)) -
        d * Real.log (Fintype.card X))
      atTop (𝓝 ((∑ x, s x) / (Fintype.card X : ℝ))) := by
  have hd : HasDerivAt (fun t => ∑ x, Real.exp (s x * t)) (∑ x, s x) 0 := by
    exact HasDerivAt.fun_sum (fun x _ =>
      by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (s x)).exp)
  have hi : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _)
  simpa [Function.comp_def, div_eq_mul_inv, mul_sub] using
    (hd.log (by positivity)).tendsto_slope_zero.comp hi

/-! ### Hub rays

Carry the row index out on a ray. Even simultaneously scoring the columns,
an extra row score in this limit simply adds its **average**. Reason:
to append it, pay for transporting the row index the extra distance,
using the identity matrix as a scored wire. This gives a softmax; it
costs the average in the limit (after subtracting baseline). With
the same argument for undoing the shift we get equality.
-/

/-- Centered ray cost. -/
def ray (v : Profile) (p : ℝ → Plane) (M : Layout Plane Y)
    (A : Matrix X Y ℂ) (s : X × Y → ℝ) (h : ℝ) : ℝ :=
  fee v ((Layout.atom (p h) X).prod M) (vec A) s -
    h * Real.log (Fintype.card X)

/-- Cold volume along a ray. -/
def rayVol (v : Profile) (p : ℝ → Plane) (M : Layout Plane Y)
    (A : Matrix X Y ℂ) (s : X × Y → ℝ) : ℝ :=
  ⨅ h, ray v p M A s h

variable {v : Profile} {p : ℝ → Plane} {A : Matrix X Y ℂ}
variable {s : X × Y → ℝ}

lemma ray_move (hv : v.Tight) (hp : Isometry p) (hA : A ≠ 0)
    {h : ℝ} (hs : IsScore ((Layout.atom (p h) X).prod M) s)
    (w : X → ℝ) {d : ℝ} (hd : 0 < d) :
    ray v p M A (fun z => s z + w z.1) (h+d) ≤ ray v p M A s h +
      (d * Real.log (∑ x, Real.exp (w x / d)) - d * Real.log (Fintype.card X)) := by
  have hw := (IsScore.atom (p (h+d)) w).pull
    ((Layout.atom (p (h+d)) X).local_fst (Layout.atom (p h) X))
  have hd' : v.overhead {p (h+d), p h} = d := by
    rw [hv, hp.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
  have H := fee_mat (u := fun z => s z + w z.1) v hw hs
    (show (1 : Matrix X X ℂ) * A ≠ 0 by simpa)
    (fun x y z e _ => by simp [add_comm, show x = y by simpa [Matrix.one_apply] using e])
  rw [Matrix.one_mul, fee_one_score v hw hd' hd] at H
  unfold ray
  linear_combination H

lemma ray_anti (hv : v.Tight) (hp : Isometry p) (hA : A ≠ 0)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    Antitone (ray v p M A s) := by
  intro h k hk
  rcases hk.eq_or_lt with rfl|hk
  · exact le_rfl
  simpa using ray_move hv hp hA (hs h) 0 (sub_pos.mpr hk)

variable [DecidableEq X]

lemma ray_bdd (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    BddBelow (Set.range (ray v p M A s)) := by
  obtain ⟨B,hB⟩ := hA
  obtain ⟨z,hz⟩ := Finite.exists_min s
  -- Build a wire from A and a fixed matrix, at cost bounded independently of h
  let t : Y × X → ℝ := fun _ => -s z
  have ht : IsScore (M.prod (Layout.atom (p 0) X)) t := IsScore.const _ _
  refine ⟨-fee v (M.prod (Layout.atom (p 0) X)) (vec B) t, ?_⟩
  rintro _ ⟨h,rfl⟩
  have H := fee_mat (u := 0) v (hs h) ht
    (show A * B ≠ 0 from hB.symm ▸ one_ne_zero)
    (fun _ _ _ _ _ => sub_nonneg.mpr (hz _))
  rw [hB, fee_one, hv, hp.dist_eq, Real.dist_eq, sub_zero] at H
  unfold ray
  have hh := mul_le_mul_of_nonneg_right (le_abs_self h)
    (Real.log_nonneg (show (1:ℝ) ≤ Fintype.card X by exact_mod_cast Fintype.card_pos))
  linarith

omit [Nonempty Y] in
private lemma nz (hA : ∃ B : Matrix Y X ℂ, A * B = 1) : A ≠ 0 := by
  intro h
  simp [h] at hA

lemma ray_limit (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    Tendsto (ray v p M A s) atTop (𝓝 (rayVol v p M A s)) :=
  tendsto_atTop_ciInf (ray_anti hv hp (nz hA) hs) (ray_bdd hv hp hA hs)

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq X] in
private lemma hub_score (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s)
    (w : X → ℝ) (h) :
    IsScore ((Layout.atom (p h) X).prod M) (fun z => s z + w z.1) :=
  (hs h).add ((IsScore.atom (p h) w).pull (Layout.local_fst _ _))

private lemma ray_add_hub_le (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) (w : X → ℝ) :
    rayVol v p M A (fun z => s z + w z.1) ≤
      rayVol v p M A s + (∑ x, w x) / (Fintype.card X : ℝ) := by
  apply ge_of_tendsto ((ray_limit hv hp hA hs).add (log_sum_exp_centered w))
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (ciInf_le (ray_bdd hv hp hA (hub_score hs w)) (h+h)).trans
    (ray_move hv hp (nz hA) (hs h) w hh)

lemma ray_add_hub (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) (w : X → ℝ) :
    rayVol v p M A (fun z => s z + w z.1) =
      rayVol v p M A s + (∑ x, w x) / (Fintype.card X : ℝ) := by
  refine le_antisymm (ray_add_hub_le hv hp hA hs w) ?_
  rw [← le_sub_iff_add_le]
  simpa [neg_div, sub_eq_add_neg] using
    ray_add_hub_le hv hp hA (hub_score hs w) (-w)

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

/-! ## Generator API -/

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Flat ThermalPrice Score Filter Topology
open scoped Classical

lemma PortLayout.score_bank (m : PortLayout) {s : m.port → ℝ} (hs : IsScore m.net s) :
    IsScore m.bank s :=
  hs.map wall

lemma PortLayout.score_scene (m : PortLayout) {s : m.port → ℝ} (hs : IsScore m.net s)
    (p : Plane) (X : Type) :
    IsScore (m.scene p X) (fun z => s z.2) :=
  (m.score_bank hs).pull (Layout.local_snd _ _)

private lemma hub (side : Side) : Isometry side.hub :=
  isometry_iff_dist_eq.mpr fun _ _ => side.dist_hub ..

namespace Gen

variable {X : Type} [Fintype X]

/-- Cold (intensive) volume of a generator with port scores. -/
def coldVolume (g : Gen X) (v : Profile) (side : Side) (s : g.portLayout.port → ℝ) : ℝ :=
  if Nonempty X then
    rayVol v side.hub g.portLayout.bank g.mat (fun z => s z.2)
  else 0

/-- Total cold volume. -/
def coldTotal (g : Gen X) (v : Profile) (side : Side) (s : g.portLayout.port → ℝ) : ℝ :=
  Fintype.card X * g.coldVolume v side s

lemma coldVolume_empty [IsEmpty X] (g : Gen X) (v : Profile) (side : Side) (s) :
    g.coldVolume v side s = 0 := ite_eq_right (not_nonempty_iff.mpr ‹_›)

lemma coldTotal_empty [IsEmpty X] (g : Gen X) (v : Profile) (side : Side) (s) :
    g.coldTotal v side s = 0 := by simp [coldTotal]

private lemma surj' (g : Gen X) : ∃ B : Matrix g.portLayout.port X ℂ, g.mat * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp g.surj

variable (g : Gen X) {v : Profile} {s : g.portLayout.port → ℝ}

lemma tendsto_coldVolume [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) :
    Tendsto
      (fun h => Score.fee v (g.portLayout.scene (side.hub h) X)
        (vec g.mat) (fun z => s z.2) - h * Real.log (Fintype.card X))
      atTop (𝓝 (g.coldVolume v side s)) := by
  rw [coldVolume, ite_eq_left ‹_›]
  exact ray_limit hv (hub side) (surj' g) (fun _ => g.portLayout.score_scene hs _ X)

lemma tendsto_coldVolume_hub [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) (w : X → ℝ) :
    Tendsto
      (fun h => Score.fee v (g.portLayout.scene (side.hub h) X)
        (vec g.mat) (fun z => s z.2 + w z.1) - h * Real.log (Fintype.card X))
      atTop (𝓝 (g.coldVolume v side s + (∑ x, w x) / Fintype.card X)) := by
  rw [coldVolume, ite_eq_left ‹_›, ← ray_add_hub hv (hub side) (surj' g)
    (fun _ => g.portLayout.score_scene hs _ X) w]
  exact ray_limit hv (hub side) (surj' g) (fun _ =>
    (g.portLayout.score_scene hs _ X).add ((IsScore.atom _ w).pull (Layout.local_fst _ _)))

lemma coldVolume_push (v : Profile) (hs : IsScore g.portLayout.net s)
    (side : Side) (A : Matrix X X ℂ) (h : Surj A) :
    (g.push A h).coldVolume v side s = g.coldVolume v side s := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [coldVolume_empty, coldVolume_empty]
  rw [coldVolume, coldVolume, ite_eq_left hX, ite_eq_left hX]
  unfold rayVol ray
  refine iInf_congr fun _ => congrArg (· - _) (congrArg Real.log ?_)
  exact rate_rows_unit v _ (g.portLayout.score_bank hs)
    (Matrix.mulVec_surjective_iff_isUnit.mp h) g.mat

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
