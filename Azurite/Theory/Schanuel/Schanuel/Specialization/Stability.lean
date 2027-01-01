/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Specialization/Stability.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Specialization.Profiles
public import Azurite.Theory.Schanuel.Shared.Matrix.BlockDiagonal
import Azurite.Theory.Schanuel.Shared.Matrix.ShiftMore
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Disc

set_option linter.all false -- as in the upstream build

section

/-!
# Block inclusions and projections for framed filtrations

The block matrices for a direct sum commute with transport. The frame conditions on each
summand give the corresponding maps of profiles along inclusions and projections.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices

open Matrix MovingFlags

variable {I D : Type} [DecidableEq I] [DecidableEq D]
variable {R S : Type*} [CommRing R] [CommRing S]

def inject (I : Type) [DecidableEq I] (d : D) : Matrix (I × D) I R :=
  of fun x i => if x = (i, d) then 1 else 0

def project (I : Type) [DecidableEq I] (d : D) : Matrix I (I × D) R :=
  (inject I d)ᵀ

lemma map_inject (f : R →+* S) (d : D) :
    (inject I d).map f = inject I d := by
  ext x i
  simp [inject, apply_ite f]

lemma map_project (f : R →+* S) (d : D) :
    (project I d).map f = project I d :=
  congrArg transpose (map_inject f d)

lemma cast_inject (d : D) :
    (inject I d).map (Int.cast (R := R)) = inject I d := map_inject (Int.castRingHom R) d

lemma cast_project (d : D) :
    (project I d).map (Int.cast (R := R)) = project I d := map_project (Int.castRingHom R) d

variable [Fintype I] [Fintype D]

lemma total :
    ∑ d : D, inject I d * project I d = (1 : Matrix (I × D) _ R) := by
  ext ⟨i, d⟩ ⟨j, e⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, project, inject, ite_and]

lemma with_inject (A : D → Matrix I I R) (d) :
    blockDiagonal A * inject I d = inject I d * A d := by
  ext ⟨i, e⟩ j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [inject, blockDiagonal_apply, ite_and]
  by_cases h : e = d <;> simp only [h, ↓reduceIte]

lemma with_project (A : D → Matrix I I R) (d) :
    A d * project I d = project I d * blockDiagonal A := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, project, transpose_transpose, blockDiagonal_transpose]
  exact (with_inject (fun i => (A i)ᵀ) d).symm

lemma tx_inject (A : D → GL I R) (d) :
    (glBlockDiagonal A).val * (inject I d).map Int.cast =
      (inject I d).map Int.cast * (A d).val := by
  rw [cast_inject]
  exact with_inject (fun i => (A i).val) d

lemma tx_project (A : D → GL I R) (d) :
    (A d).val * (project I d).map Int.cast =
      (project I d).map Int.cast * (glBlockDiagonal A).val := by
  rw [cast_project]
  exact with_project (fun i => (A i).val) d

section frame

/-- The frame `H` slices into frames `F d`. -/
structure Pieces (H : Frame (I × D) R) (F : D → Frame I R) : Prop where
  degree (i d) : H.degree (i, d) = (F d).degree i
  mat : H.mat = blockDiagonal fun d => (F d).mat

variable {H : Frame (I × D) R} {F : D → Frame I R}

lemma Pieces.inject_arrow (h : Pieces H F) (d : D) :
    (F d).Arrow H (inject I d) := by
  have he : H.mat * inject I d = inject I d * (F d).mat :=
    h.mat.symm ▸ with_inject (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro x i hxi
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hxi
  omega

lemma Pieces.project_arrow (h : Pieces H F) (d : D) :
    H.Arrow (F d) (project I d) := by
  have he : (F d).mat * project I d = project I d * H.mat :=
    h.mat.symm ▸ with_project (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro i x hix
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hix
  omega

end frame

variable {ι : Type} {u : Ultrafilter ι} {K T : LogScale u}
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

open Variation

private lemma alongArc_arrow {J : Type} [Fintype J] [DecidableEq J]
    {F : Frame I ℂ} {G : Frame J ℂ} {A : Arc I} {B : Arc J} {M : Matrix J I ℤ}
    {z : ι → ℂ}
    (hw : PreservesWeights F.degree G.degree M)
    (hd : F.Arrow G (M.map Int.cast))
    (ha : ∀ v, (A.atPt v).Arrow (B.atPt v) (M.map Int.cast)) :
    (alongArc u F A z).Arrow K T (alongArc u G B z) (M.map (constGerm u)) := by
  have he : (M.map (constGerm u)).map (glow u) =
      (M.map Int.cast).map (constGerm u) :=
    Matrix.ext fun i j => germMap_constGerm u _ (M i j)
  refine Profile.Arrow.strict (LogScale.All.constGerm _) (hw.map _) ?_ ?_
  · rw [he]
    exact arrow_trail A B z (fun _ => M.map Int.cast) (.of_forall fun i => ha _)
  · simp only [he, alongArc, ofFrames, Frame.Arrow, ← Frame.map_twist]
    exact hd.map _

lemma inject_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u (F d) (A d) z).Arrow K T (alongArc u H B z)
      ((inject (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_inject]
    exact h.inject_arrow d
  · intro v
    rw [cast_inject]
    exact (g v).inject_arrow d

lemma project_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u H B z).Arrow K T (alongArc u (F d) (A d) z)
      ((project (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_project]
    exact h.project_arrow d
  · intro v
    rw [cast_project]
    exact (g v).project_arrow d

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices
end
end

end

/-!
# Stability of profiles near the center

At rapidly decaying parameters, identity maps in both directions identify the varying profile
with its central value. If both frames come from one holomorphic family preserving weights,
the dormant frame may be fixed at the center on discs of radius `exp (-c * S)` for `c > 0`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation

open Filter Topology MovingFlags Matrix
open scoped Matrix.Norms.Operator

variable {ι I D : Type} [Fintype I] [DecidableEq I]
variable {N : ℕ} {u : Ultrafilter ι} {K S : LogScale u}

/-- Ready for still. -/
structure SetUp (N : ℕ) (G F : Frame I ℂ) : Prop where
  weighs : G.SplitsWeights
  boundG : ∀ i, G.degree i ≤ N
  boundF : ∀ i, F.degree i ≤ N

/-- Ready for alongArc. -/
structure Ready (N : ℕ) (G : Frame I ℂ) (A : Arc I) : Prop
    extends SetUp N G (A.atPt 0) where
  hol : A.Hol

variable {G F : Frame I ℂ} {A : Arc I}

omit [DecidableEq I] in
private lemma bounds (f : I → ℕ) : ∀ᶠ N in atTop, ∀ i, f i ≤ N :=
  eventually_all.mpr fun _ => eventually_ge_atTop _

lemma eventually_setUp (F : Frame I ℂ) (h : G.SplitsWeights) :
    ∀ᶠ N in atTop, SetUp N G F :=
  ((bounds G.degree).and (bounds F.degree)).mono fun _ h' => ⟨h, h'.1, h'.2⟩

lemma eventually_ready (hg : G.SplitsWeights) (ha : A.Hol) :
    ∀ᶠ N in atTop, Ready N G A :=
  (eventually_setUp (A.atPt 0) hg).mono fun _ hs => ⟨hs, ha⟩

lemma SetUp.tame (h : SetUp N G F) :
    (still u G F).Tame K S N :=
  tame_still h.weighs h.boundG h.boundF

variable {z : ι → ℂ}

lemma Ready.tame (h : Ready N G A) (hz : Tendsto z u (𝓝 0)) :
    (alongArc u G A z).Tame K S N :=
  tame_alongArc h.weighs h.hol h.boundG h.boundF hz

section Stability

structure Stable (K S : LogScale u) (N : ℕ) (X Y : Profile u I) : Prop where
  tame : X.Tame K S N
  tame' : Y.Tame K S N
  arrow : X.Arrow K S Y 1
  arrow' : Y.Arrow K S X 1

private lemma stable_near {X Y : Profile u I} (hs : IntermediateScale K S)
    (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (hw : X.wt = Y.wt) (ha : X.act.degree = Y.act.degree) (hd : X.dorm.degree = Y.dorm.degree)
    (ha' : K.All .tiny (X.act.mat - Y.act.mat))
    (hd' : S.All .low (X.dorm.mat - Y.dorm.mat)) :
    Stable K S N X Y where
  tame := hX
  tame' := hY
  arrow := .of_near hs hY hw ha hd ha' hd'
  arrow' := .of_near hs hX hw.symm ha.symm hd.symm
    (by simpa only [neg_sub] using ha'.neg)
    (by simpa only [neg_sub] using hd'.neg)

lemma Ready.still (h : Ready N G A) (hs : IntermediateScale K S)
    (hz : Tendsto z u (𝓝 0)) (ht : K.Tiny (seqGerm u z)) :
    Stable K S N (alongArc u G A z) (Variation.still u G (A.atPt 0)) := by
  refine stable_near hs (h.tame hz) h.toSetUp.tame rfl rfl rfl (trail_near h.hol hz ht) ?_
  erw [sub_self]
  exact LogScale.All.zero

lemma Ready.freeze (h : Ready N (A.atPt 0) A) (hw : ∀ x, (A.atPt x).SplitsWeights)
    (hs : IntermediateScale K S) (hz : Tendsto z u (𝓝 0)) (ht : S.Low (seqGerm u z)) :
    Stable K S N (paired A.degree (trail u A z).basis) (alongArc u (A.atPt 0) A z) := by
  have hz' := h.tame (K := K) (S := S) hz
  refine stable_near hs ?_ hz' rfl rfl rfl ?_ (trail_near h.hol hz ht)
  · refine ⟨h.boundF, h.boundF, h.boundF, hz'.act_mat, hz'.act_coor,
      sub_matrixGerm_of_tendsto (h.hol.continuousAt.tendsto.comp hz),
      sub_matrixGerm_of_tendsto (h.hol.coor.continuousAt.tendsto.comp hz), ?_⟩
    intro i j hij
    exact Germ.coe_eq.mpr (.of_forall fun _ => hw _ hij)
  · erw [sub_self]
    exact LogScale.All.zero

end Stability

section Slice

open Slices

variable [Fintype D] [DecidableEq D]
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

lemma Ready.slice (h : Ready N H B)
    (hg : Pieces H F) (ha : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z)) (d : D) :
    Ready N (F d) (A d) where
  weighs := by
    intro i j hij
    have hz : H.mat (i, d) (j, d) = 0 :=
      h.weighs (by beta_reduce; rwa [hg.degree, hg.degree])
    simpa only [hg.mat, blockDiagonal_apply_eq] using hz
  boundG i := hg.degree i d ▸ h.boundG (i, d)
  boundF i := (ha 0).degree i d ▸ h.boundF (i, d)
  hol := by
    let L : Matrix (I × D) (I × D) ℂ →ₗ[ℂ] Matrix I I ℂ :=
      { toFun := fun M => of fun i j => M (i, d) (j, d), map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he : (A d).mat = L ∘ B.mat := by
      ext x i j
      change _ = (B.atPt x).mat _ _
      rw [(ha x).mat, blockDiagonal_apply_eq]
    unfold Arc.Hol
    rw [he]
    exact (L.toContinuousLinearMap.analyticAt _).comp h.hol

end Slice

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Variation
