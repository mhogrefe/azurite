/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/MatrixIso.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Register
public import Mathlib.Algebra.BigOperators.Expect
public import Azurite.Theory.Schanuel.OAI.Analysis.TensorNorm
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Basic
public import Azurite.Theory.Schanuel.OAI.Analysis.PermutationMatrix

set_option linter.all false -- as in the upstream build

section

/-!
# Allowed register changes

For matrix sequences to define gates we use an inductive predicate
(`MatrixIso.OK`) rather than a single condition involving singular values of
composites and tensors; the predicate records that the gate is generated
by inexpensive invertible operations and scored diagonals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

namespace MatrixIso

/-- Logarithmic op-norm cost is at most zero in the limit. -/
def Tight (u : Filter ι) (l : ι → ℝ) {X Y : Frame ι} (M : Mats Y X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ‖M i‖ ≤ Real.exp (ε / l i)

structure Admissible (u : Filter ι) (X : Frame ι) (s : ∀ i, X i → ℝ) : Prop where
  center : Tendsto (fun i => 𝔼 j, s i j) u (𝓝 0)
  bdd : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C

/-- Positive diagonal matrix sequence with prescribed scores. -/
def expDiag (l : ι → ℝ) (X : Frame ι) (s : ∀ i, X i → ℝ) : Mats X X :=
  fun i => diagonal (fun j => (Real.exp (s i j / l i) : ℂ))

inductive OK (u : Filter ι) (l : ι → ℝ) :
    (X Y : Reg ι) → Mats Y.toFrame X → Mats X.toFrame Y → Prop where
  | tight {X Y : Reg ι} {M : Mats Y.toFrame X.toFrame} {N : Mats X.toFrame Y.toFrame}
    (f : ∀ i, M i * N i = 1) (b : ∀ i, N i * M i = 1)
    (m : Tight u l M) (n : Tight u l N) : OK u l X Y M N
  | diag {X : Reg ι} {s} (h : Admissible u X s) :
      OK u l X X (expDiag l X s) (expDiag l X (-s))
  | seq {X Y Z M N P Q} (a : OK u l X Y M N) (b : OK u l Y Z P Q) :
      OK u l X Z (fun i => P i * M i) (fun i => N i * Q i)

variable {u : Filter ι} {l : ι → ℝ} {X Y Z : Reg ι}

lemma Admissible.neg {X : Frame ι} {s} (h : Admissible u X s) :
    Admissible u X (-s) where
  center := by simpa [Finset.expect_neg_distrib] using h.center.neg
  bdd := by simpa using h.bdd

lemma OK.forward {M N} (h : OK u l X Y M N) (i : ι) : M i * N i = 1 := by
  induction h with
  | tight f => exact f i
  | diag =>
    simp only [expDiag, diagonal_mul_diagonal, Pi.neg_apply, neg_div,
      ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  | @seq X Y Z M N P Q _ _ h g =>
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), h, Matrix.one_mul, g]

lemma OK.inv {M N} (h : OK u l X Y M N) : OK u l Y X N M := by
  induction h with
  | tight f b m n => exact .tight b f n m
  | diag a => simpa using OK.diag (l := l) a.neg
  | seq _ _ h g => exact g.seq h

lemma OK.backward {M N} (h : OK u l X Y M N) (i : ι) : N i * M i = 1 :=
  h.inv.forward i

lemma Tight.of_norm_le {A B : Frame ι} {M : Mats A B} (hl : ∀ i, 0 ≤ l i)
    (h : ∀ᶠ i in u, ‖M i‖ ≤ 1) : Tight u l M := fun _ he =>
  h.mono fun i hi => hi.trans (Real.one_le_exp (div_nonneg he.le (hl i)))

lemma Tight.par {A B C D : Frame ι} {M : Mats A B} {N : Mats C D}
    (h : Tight u l M) (g : Tight u l N) :
    Tight u l (X := B.prod D) (Y := A.prod C) (fun i => M i ⊗ₖ N i) := by
  intro ε he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hi hj
  exact (l2_opNorm_kronecker_le ..).trans ((mul_le_mul hi hj (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, ← add_div, add_halves]))

lemma OK.one (hl : ∀ i, 0 ≤ l i) (X : Reg ι) :
    OK u l X X (fun _ => 1) (fun _ => 1) :=
  let t : Tight u l (X := X) (Y := X) (fun _ => 1) :=
    Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
  .tight (fun _ => Matrix.mul_one _) (fun _ => Matrix.mul_one _) t t

lemma Admissible.fst {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (X.prod Z) (fun i a => s i a.1) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.par_one {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ (1 : Matrix (Z i) _ ℂ))
      (fun i => N i ⊗ₖ (1 : Matrix (Z i) _ ℂ)) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (m.par t) (n.par t)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.fst Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma Admissible.snd {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (Z.prod X) (fun i a => s i a.2) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.one_par {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (Z.prod X) (Z.prod Y) (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ M i)
      (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ N i) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (t.par m) (t.par n)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.snd Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma OK.par {V : Reg ι} {M N P Q} (h : OK u l X Y M N) (g : OK u l Z V P Q)
    (hl : ∀ i, 0 ≤ l i) :
    OK u l (X.prod Z) (Y.prod V) (fun i => M i ⊗ₖ P i) (fun i => N i ⊗ₖ Q i) := by
  simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    using (h.par_one hl Z).seq (g.one_par hl Y)

end MatrixIso
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

end

/-!
# Matrix isomorphisms under composition and tensor product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

open Circuit

/-- Thermal parameters needed to say what the gates are. -/
structure ThermalScale (ι : Type) where
  U : Ultrafilter ι
  temp : ι → ℝ
  eps : ι → ℝ
  eps_pos : ∀ i, 0 < eps i
  eps_lim : Tendsto eps U (𝓝 0)
  temp_le : ∀ i, temp i ≤ eps i
  temp_pos : ∀ i, 0 < temp i

variable {ι : Type}

structure ThermalReg (w : ThermalScale ι) extends Reg ι

abbrev Reg.post (X : Reg ι) (w : ThermalScale ι) : ThermalReg w := ⟨X⟩

variable {w : ThermalScale ι}

instance : CoeFun (ThermalReg w) (fun _ => ι → Type) := ⟨fun X => X.idx⟩
instance : CoeOut (ThermalReg w) (Reg ι) := ⟨ThermalReg.toReg⟩

abbrev ThermalReg.mkOf (w : ThermalScale ι) (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : ThermalReg w :=
  (Reg.mkOf X).post w

abbrev ThermalReg.const (w : ThermalScale ι) (X : Type)
    [Fintype X] [DecidableEq X] [Nonempty X] : ThermalReg w :=
  (Reg.const _ X).post w

abbrev ThermalReg.prod (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.prod Y).post w

structure MatrixIso (X Y : ThermalReg w) where
  mat : Mats Y.toFrame X
  back : Mats X.toFrame Y
  ok : MatrixIso.OK w.U w.temp X Y mat back

namespace MatrixIso

variable {X Y Z V : ThermalReg w}

abbrev ident (X : ThermalReg w) : MatrixIso X X :=
  ⟨fun _ => 1, fun _ => 1, .one (fun i => (w.temp_pos i).le) _⟩

abbrev inv (d : MatrixIso X Y) : MatrixIso Y X :=
  ⟨d.back, d.mat, d.ok.inv⟩

abbrev seq (d : MatrixIso X Y) (e : MatrixIso Y Z) : MatrixIso X Z :=
  ⟨fun i => e.mat i * d.mat i, fun i => d.back i * e.back i, d.ok.seq e.ok⟩

abbrev par (d : MatrixIso X Y) (e : MatrixIso Z V) : MatrixIso (X.prod Z) (Y.prod V) :=
  ⟨fun i => d.mat i ⊗ₖ e.mat i, fun i => d.back i ⊗ₖ e.back i,
   d.ok.par e.ok (fun i => (w.temp_pos i).le)⟩

/-- Gate transporting column vectors along a family of bijections. -/
abbrev perm (e : ∀ i, X i ≃ Y i) : MatrixIso X Y :=
  ⟨fun i => (e i).pmat ℂ, fun i => (e i).symm.pmat ℂ,
   .tight (fun _ => Equiv.pmat_mul_symm _) (fun _ => Equiv.pmat_symm_mul _)
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))⟩

@[reducible] instance : GateSystem (ThermalReg w) where
  pair := ThermalReg.prod
  Gate := MatrixIso
  idG := MatrixIso.ident _
  invG := inv
  seq := seq
  par := par
  unitR := .const _ Unit
  leftG := perm fun _ => .punitProd _
  rightG := perm fun _ => .prodPUnit _
  assocG := perm fun _ => .prodAssoc _ _ _
  swapG := perm fun _ => .prodComm _ _

@[simp] lemma forward (d : MatrixIso X Y) (i) : d.mat i * d.back i = 1 := d.ok.forward i
@[simp] lemma backward (d : MatrixIso X Y) (i) : d.back i * d.mat i = 1 := d.ok.backward i

@[ext] lemma ext {d e : MatrixIso X Y} (h : d.mat = e.mat) : d = e := by
  have k : d.back = e.back := by
    funext i
    rw [← Matrix.mul_one (d.back i), ← e.forward i, ← Matrix.mul_assoc,
      ← h, backward, Matrix.one_mul]
  cases d; cases e; congr

@[simp] lemma mat_perm (e : ∀ i, X i ≃ Y i) (i) :
    (perm (X := X) (Y := Y) e).mat i = (e i).pmat ℂ := rfl
@[simp] lemma mat_idG (X : ThermalReg w) (i) : (idG : X ⇝ X).mat i = 1 := rfl
@[simp] lemma mat_seq (d : X ⇝ Y) (e : Y ⇝ Z) (i) :
    (d ⨟ e).mat i = e.mat i * d.mat i := rfl
@[simp] lemma mat_par (d : X ⇝ Y) (e : Z ⇝ V) (i) :
    (d ⨷ e).mat i = d.mat i ⊗ₖ e.mat i := rfl

lemma mat_invG (d : X ⇝ Y) : (invG d).mat = d.back := rfl

@[simp] lemma mat_leftG (X : ThermalReg w) (i) :
    (leftG : _ ⇝ X).mat i = (Equiv.punitProd _).pmat ℂ := rfl

@[simp] lemma mat_rightG (X : ThermalReg w) (i) :
    (rightG : _ ⇝ X).mat i = (Equiv.prodPUnit _).pmat ℂ := rfl

@[simp] lemma mat_swapG (X Y : ThermalReg w) (i) :
    (swapG : X ◇ Y ⇝ _).mat i = (Equiv.prodComm _ _).pmat ℂ := rfl

@[simp] lemma mat_assocG (X Y Z : ThermalReg w) (i) :
    (assocG : (X ◇ Y) ◇ Z ⇝ _).mat i = (Equiv.prodAssoc _ _ _).pmat ℂ := rfl

section Coherence
open OAI.NumberTheory.Transcendence.Groups

instance : Coherent (ThermalReg w) where
  ext {X Y d e} hall := by
    apply ext
    funext i
    let : Wires (fun X : ThermalReg w => X i → ℂ) := {
      run := fun g => (g.mat i).mulVec
      pack := fun x y => vecTensor x y
      vac := 1
      run_id := by intros; simp
      run_inv := by intros; rw [mulVec_mulVec, mat_invG, backward, one_mulVec]
      run_inv' := by intros; rw [mulVec_mulVec, mat_invG, forward, one_mulVec]
      run_seq := by intros; rw [mulVec_mulVec, mat_seq]
      run_par := by intros; rw [mat_par, kronecker_mulVec_vecTensor]
      run_swap := by
        intros; rw [mat_swapG, Equiv.pmat_mulVec]
        ext; exact mul_comm _ _
      run_assoc := by
        intros; rw [mat_assocG, Equiv.pmat_mulVec]
        ext; exact mul_assoc _ _ _
      run_left := by
        intros; rw [mat_leftG, Equiv.pmat_mulVec]
        ext; exact one_mul _
      run_right := by
        intros; rw [mat_rightG, Equiv.pmat_mulVec]
        ext; exact mul_one _
    }
    apply Matrix.ext_of_mulVec_single
    intro j
    refine hall (fun X => X i → ℂ) ?_ (Pi.single j _)

    exact {
      ctx := IsLinearMap ℂ
      self := fun _ => (LinearMap.id).isLinear
      run_ctx := fun g _ h => ((g.mat i).mulVecLin.comp (IsLinearMap.mk' _ h)).isLinear
      pack_left := fun y h => ((vecTensor.flip y).comp (IsLinearMap.mk' _ h)).isLinear
      pack_right := fun y h => ((vecTensor y).comp (IsLinearMap.mk' _ h)).isLinear
      by_pair := by
        intro _ _ _ _ _ hf hg h x
        induction x using vecTensor_induction with
        | tmul x y => exact h x y
        | add u v iu iv => rw [hf.map_add, hg.map_add, iu, iv]
      by_vac := by
        intro A f g hf hg h x
        change f 1 = g 1 at h
        have : x = x () • 1 := by ext ⟨⟩; exact (mul_one _).symm
        rw [this, hf.map_smul, hg.map_smul, h]
    }

end Coherence

/-- Diagonal gate scaling basis states. -/
def dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) : MatrixIso X X :=
  ⟨_, _, OK.diag h⟩

@[simp] lemma mat_dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) :
    (dial X h).mat = expDiag w.temp X s := rfl
