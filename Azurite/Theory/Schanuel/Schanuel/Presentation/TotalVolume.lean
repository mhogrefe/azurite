/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/TotalVolume.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Lattice
import Azurite.Theory.Schanuel.Schanuel.Presentation.Holomorphic
import Azurite.Theory.Schanuel.Schanuel.Presentation.Sector
public import Azurite.Theory.Schanuel.Schanuel.PolynomialGap.Gap

set_option linter.all false -- as in the upstream build

section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {X Y : Type}

namespace Sail

variable (p q : PP X)

/-- Conditioning rows on the original column index. -/
abbrev condRows : Matrix p.K p.portLayout.port ℂ := p.cond.mat

/-- Output block. -/
def out : Matrix X p.portLayout.port ℂ := p.gen.mat.submatrix Sum.inr id

lemma blocks : p.gen.mat = fromRows (condRows p) (out p) := by
  ext (_|_) <;> rfl

lemma sol_iff (v : p.portLayout.port → ℂ) (x : X → ℂ) :
    p.Sol v x ↔ condRows p *ᵥ v = 0 ∧ out p *ᵥ v = x := by
  rw [PP.Sol, blocks, fromRows_mulVec]
  exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun h => by rw [h.1,h.2]; rfl⟩

/-- Output signal of p embedded in rows of q. -/
def carry : Matrix (q.K ⊕ X) p.portLayout.port ℂ := fromRows 0 (out p)

/-- The correction term: the difference of the two matrices vanishes
on the kernel of the conditioning rows, so factors through them. -/
lemma correction [Fintype X] [DecidableEq X] {E} (h : p.Action q 1 E) :
    ∃ C : Matrix (q.K ⊕ X) p.K ℂ,
      q.gen.mat * E = carry p q + C * condRows p := by
  let T := q.gen.mat * E - carry p q
  have zero (v) (hv : condRows p *ᵥ v = 0) : T *ᵥ v = 0 := by
    have hs := h ((sol_iff ..).mpr ⟨hv,rfl⟩)
    rw [one_mulVec, PP.Sol] at hs
    dsimp only [T]
    rw [sub_mulVec, sub_eq_zero, ← mulVec_mulVec, hs,
      carry, fromRows_mulVec, zero_mulVec, PP.pad]
  obtain ⟨R,hR⟩ := (condRows p).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.cond.surj)
  suffices T = (T * LinearMap.toMatrix' R) * condRows p from
    ⟨_,sub_eq_iff_eq_add'.mp this⟩
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  apply zero
  rw [mulVec_sub,sub_eq_zero]
  exact (LinearMap.congr_fun hR _).symm

abbrev legs (b : Bool) : PortLayout := Bool.rec (motive := fun _ => PortLayout) p.portLayout q.portLayout b

/-- Port layout and rows for our disk family. -/
abbrev portLayout := PortLayout.sigma (legs p q)
abbrev Rows := p.K ⊕ q.K ⊕ X

lemma rad_le :
    (portLayout p q).rad ≤ p.portLayout.rad + q.portLayout.rad := by
  apply PortLayout.rad_sigma_le
  rintro (_|_)
  · exact le_add_of_nonneg_right q.portLayout.rad_nonneg
  · exact le_add_of_nonneg_left p.portLayout.rad_nonneg

abbrev L : Matrix p.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) false
abbrev R : Matrix q.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) true

/-- Our disk family. -/
def matrix (z : ℂ) : Matrix (Rows p q) (portLayout p q).port ℂ :=
  fromRows (condRows p * L p q)
    (fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)))

lemma diff_matrix (i j) :
    Differentiable ℂ (fun z => matrix p q z i j) := by
  rcases i with i|(i|i)
  · exact differentiable_const _
  · exact differentiable_const _
  · change Differentiable ℂ (fun z : ℂ => (out p * L p q) i j + z • ((out q * R p q) i j))
    fun_prop

private lemma can_tag (vl : p.portLayout.port → ℂ) (vr : q.portLayout.port → ℂ) :
    ∃ v, L p q *ᵥ v = vl ∧ R p q *ᵥ v = vr := by
  refine ⟨PortLayout.tagIn (legs p q) false *ᵥ vl + PortLayout.tagIn (legs p q) true *ᵥ vr, ?_, ?_⟩
  · rw [L, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, add_zero]
  · rw [R, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, zero_add]

private lemma can_emit (a : p.K → ℂ) (x : X → ℂ) :
    ∃ v, condRows p *ᵥ v = a ∧ out p *ᵥ v = x := by
  obtain ⟨v,hv⟩ := p.gen.surj (Sum.elim a x)
  rw [blocks,fromRows_mulVec] at hv
  exact ⟨v,funext fun i => congrFun hv (.inl i),funext fun i => congrFun hv (.inr i)⟩

lemma surj_matrix (z : ℂ) : Surj (matrix p q z) := fun y => by
  obtain ⟨vl,hpl,hx⟩ := can_emit p (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr)
  obtain ⟨vr,hqr,hzero⟩ := can_emit q (y ∘ Sum.inr ∘ Sum.inl) 0
  obtain ⟨v,hl,hr⟩ := can_tag p q vl vr
  refine ⟨v,?_⟩
  simp only [matrix, fromRows_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hl, hr,
    hpl, hqr, hx, hzero, smul_zero, add_zero]
  ext (_|(_|_)) <;> rfl

@[implicit_reducible]
def family (z : ℂ) : Gen (Rows p q) where
  portLayout := portLayout p q
  mat := matrix p q z
  surj := surj_matrix p q z

end Sail

namespace Gen

variable (g : Gen X) (h : Gen Y)

abbrev duetLegs (b : Bool) : PortLayout :=
  Bool.rec (motive := fun _ => PortLayout) g.portLayout h.portLayout b

@[implicit_reducible]
def duetPart (b : Bool) : Gen (bif b then Y else X) where
  portLayout := duetLegs g h b
  mat := Bool.rec (motive := fun b =>
    Matrix (bif b then Y else X) (duetLegs g h b).port ℂ) g.mat h.mat b
  surj := by cases b; exact g.surj; exact h.surj

/-- Tagged sum of generators, with port layout determined (definitionally)
by just the two port layouts. -/
@[implicit_reducible]
def duet : Gen (X ⊕ Y) :=
  (sigma (duetPart g h)).rows _ (Equiv.sumEquivSigmaBool X Y).injective

lemma duet_mat :
    (g.duet h).mat =
      fromRows (g.mat * PortLayout.tagOut (duetLegs g h) false)
        (h.mat * PortLayout.tagOut (duetLegs g h) true) := by
  apply ext_of_mulVec_single
  intro v
  rw [fromRows_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    PortLayout.tagOut_mulVec, PortLayout.tagOut_mulVec]
  ext (x|y)
  · exact sigmaMat_mulVec (duetPart g h) _ false x
  · exact sigmaMat_mulVec (duetPart g h) _ true y

end Gen

namespace Sail

variable (p q : PP X)

def zeroReorder : Rows p q ≃ (p.K ⊕ X) ⊕ q.K :=
  ((Equiv.refl _).sumCongr (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm

lemma family_zero :
    family p q 0 =
      (p.gen.duet q.cond).rows _ (zeroReorder p q).injective := by
  unfold family Gen.rows
  congr 1
  rw [Gen.duet_mat, matrix, zero_smul, add_zero]
  ext (_|(_|_)) <;> rfl

/-- The other tagged sum. -/
@[implicit_reducible]
def tip : Gen (Rows p q) :=
  p.cond.duet q.gen

abbrev tipMatrix : Matrix (Rows p q) (portLayout p q).port ℂ := (tip p q).mat

lemma tip_mat :
    tipMatrix p q = fromRows (condRows p * L p q) (q.gen.mat * R p q) :=
  Gen.duet_mat ..

/-! On the boundary, the family (up to unimodular row operations) is
also obtainable by column operations from the tip. -/

def spin (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    Matrix (portLayout p q).port (portLayout p q).port ℂ :=
  1 + z⁻¹ • (PortLayout.tagIn (legs p q) true * E * L p q)

lemma spin_left (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    L p q * spin p q E z = L p q := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, L, PortLayout.tagOut_tagIn_zero]

lemma spin_right (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    R p q * spin p q E z = R p q + z⁻¹ • (E * L p q) := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, R]

lemma cost_spin {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) {z : ℂ} (hz : ‖z‖ = 1) :
    Cost t (portLayout p q) (portLayout p q) (spin p q E z)
      (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) := by
  have h := (Cost.one t (portLayout p q)).add
    ((((Cost.tagIn t (legs p q) true).mul hc).mul (Cost.tagOut t (legs p q) false)).smul
      (show ‖z⁻¹‖ ≤ 1 by simp [hz])) ht
  rw [zero_add, add_zero, max_eq_right hc.nonneg, max_self] at h
  exact h.mono ht (by gcongr; exact rad_le p q)

variable [DecidableEq X]

def phase (z : ℂ) : Matrix (q.K ⊕ X) (q.K ⊕ X) ℂ :=
  fromBlocks 1 0 0 (z • (1 : Matrix X X ℂ))

def turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    Matrix (Rows p q) (Rows p q) ℂ :=
  fromBlocks 1 0 (z⁻¹ • C) (phase q z⁻¹)

variable [Fintype X]

lemma det_turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    (turn p q C z).det = z⁻¹ ^ Fintype.card X := by
  simp [turn, phase]

private lemma phase_mul {z : ℂ} (hz : z ≠ 0) :
    phase q z⁻¹ *
        fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)) =
      q.gen.mat * R p q + z⁻¹ • (carry p q * L p q) := by
  rw [phase, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
    smul_mul, Matrix.one_mul, add_zero, zero_add, smul_add, inv_smul_smul₀ hz, carry,
    blocks q, fromRows_mul, fromRows_mul, Matrix.zero_mul]
  ext (_|_) <;> simp [add_comm]

lemma spin_eq {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    {C : Matrix (q.K ⊕ X) p.K ℂ} (hc : q.gen.mat * E = carry p q + C * condRows p)
    {z : ℂ} (hz : z ≠ 0) :
    tipMatrix p q * spin p q E z = turn p q C z * matrix p q z := by
  rw [tip_mat, fromRows_mul, Matrix.mul_assoc, spin_left, Matrix.mul_assoc, spin_right,
    Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc _ E, hc, Matrix.add_mul, smul_add,
    turn, matrix, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    phase_mul p q hz, smul_mul, Matrix.mul_assoc]
  congr 1
  abel

lemma boundary {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) (h : p.Action q 1 E)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ turn : Matrix (Rows p q) (Rows p q) ℂ,
      Surj turn ∧ ‖turn.det‖ = 1 ∧
      ∃ spin, Cost t (portLayout p q) (portLayout p q) spin
        (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) ∧
        tipMatrix p q * spin = turn * matrix p q z := by
  obtain ⟨C,hC⟩ := correction p q h
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine ⟨turn p q C z, ?_, by simp [det_turn,hz], spin p q E z,
    cost_spin p q ht hc hz, spin_eq p q hC hz'⟩
  rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_turn]
  exact (isUnit_iff_ne_zero.mpr hz').inv.pow _

end Sail

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

end

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Gen

lemma total_duet_bounds (g : Gen X) (h : Gen Y) (b : VolumeData)
    {r : ℝ} (hg : g.portLayout.rad ≤ r) (hh : h.portLayout.rad ≤ r) :
    (g.duet h).total b ∈ Set.Icc (g.total b + h.total b)
      (g.total b + h.total b + Fintype.card (X ⊕ Y) * r * Real.log 2) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h₁ := total_sigma_ge (g.duetPart h) b
  have h₂ := total_sigma_le (g.duetPart h) b (r := r) (by rintro (_|_); exact hg; exact hh)
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h₁ h₂
  rw [duet, total_reindex, add_comm (g.total b), Fintype.card_sum,
    add_comm (Fintype.card X), Nat.cast_add]
  exact ⟨h₁,h₂⟩

lemma total_le_cost (b : VolumeData) {g g' : Gen X} {M} {a : ℝ}
    (hc : Cost b.t g.portLayout g'.portLayout M a)
    (eq : g.mat = g'.mat * M) :
    g.total b ≤ g'.total b + Fintype.card X * (2 * a) := by
  refine (total_le b eq hc.tpBank hc.op).trans ?_
  gcongr
  rw [mul_div_cancel₀ _ b.tpos.ne', two_mul]
  gcongr
  exact mul_le_of_le_one_right hc.nonneg Arith.Dioph.log2_le

end Gen

namespace PP

omit [Fintype Y] in
lemma push_cond (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  unfold cond push Gen.rows Gen.push
  dsimp
  congr 1
  ext x c
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

variable (b : VolumeData)

private lemma proof_pp (g : Gen X) : g.pp.total b = g.total b := by
  have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
  rw [total, Gen.total_empty (g.pp.cond), sub_zero]
  exact g.total_reindex b (Equiv.emptySum Empty X)

private lemma proof_empty [IsEmpty X] (p : PP X) : p.total b = 0 :=
  sub_eq_zero.mpr (p.gen.total_reindex b (Equiv.sumEmpty _ X).symm).symm

private lemma proof_wire (y : ℝ) [Nonempty X] : (PP.wire y X).total b = 0 := by
  rw [wire, proof_pp, Gen.total_wire]

private lemma proof_reindex (p : PP X) (e : X ≃ Y) :
    (p.reindex e).total b = p.total b :=
  congrArg (· - p.cond.total b)
    (p.gen.total_reindex b ((Equiv.refl _).sumCongr e.symm))

private lemma proof_gl [DecidableEq X] (p : PP X)
    (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).total b = p.total b + b.t * Real.log ‖M.det‖ := by
  simp only [total, push_cond]
  simp [push, Gen.total_push]
  abel

private lemma proof_shift [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shift b.t s).total b = p.total b + s * Fintype.card X := by
  rw [shift, proof_gl b, dilation, det_smul, det_one, mul_one, norm_pow, Real.log_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp,
    mul_comm _ (s / b.t), ← mul_assoc, mul_div_cancel₀ _ b.tpos.ne']

private lemma flag_gen [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).gen = p.fiber.cond := by
  unfold push Gen.push cond fiber Gen.rows
  dsimp
  congr 1
  ext (k|x) c <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma proof_fiber [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).total b + p.fiber.total b = p.total b := by
  have e : p.fiber.gen.total b = p.gen.total b := p.gen.total_reindex b (Equiv.sumAssoc ..)
  rw [total, total, total, push_cond, flag_gen, e]
  abel

private lemma proof_sigma {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(sigma p).total b - ∑ i, (p i).total b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I) := by
  have e : (sigma p).gen.total b = (Gen.sigma fun i => (p i).gen).total b :=
    Gen.total_reindex _ b (Equiv.sigmaSumDistrib _ _).symm
  simp only [total, e, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (sub_nonneg.mpr
      (Gen.total_sigma_ge (fun i => (p i).cond) b))).trans
        (sub_le_iff_le_add'.mpr (Gen.total_sigma_le _ b hr))
  · refine ((sub_le_self _ (sub_nonneg.mpr (Gen.total_sigma_ge _ b))).trans
      (sub_le_iff_le_add'.mpr (Gen.total_sigma_le (fun i => (p i).cond) b hr))).trans ?_
    have hr0 : 0 ≤ r := (PortLayout.rad_nonneg _).trans (hr Classical.ofNonempty)
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := I)))
    gcongr
    rw [size_eq]
    simp

open Sail

/-- The disk estimate. -/
private lemma disk_est [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    (p.gen.duet q.cond).total b ≤ (p.cond.duet q.gen).total b +
      Fintype.card (Rows p q) * (2 * (a + (2 * (p.portLayout.rad + q.portLayout.rad) + b.t))) := by
  rw [← Gen.total_reindex _ _ (zeroReorder p q), ← family_zero]
  have hdiff := diff_matrix p q
  have hf := Gen.dsh_total b (Sail.portLayout p q) (s := Metric.closedBall 0 1) (surj_matrix p q)
    (fun i j => (hdiff i j).continuous.continuousOn) (fun i j => (hdiff i j).differentiableOn)
  refine hf.le_const_closedBall zero_lt_one ?_ 0 (by simp)
  intro z hz'
  have hz : ‖z‖ = 1 := by simpa using hz'
  obtain ⟨T,hT,hd,S,hs,eq⟩ := boundary p q b.tpos hc h hz
  have k : ((family p q z).push T hT).total b ≤ (tip p q).total b + _ :=
    Gen.total_le_cost b hs eq.symm
  rw [Gen.total_push, hd, Real.log_one, mul_zero, add_zero] at k
  exact k

private lemma overhead {m n r t a : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    m * r * Real.log 2 + m * (2 * (a + (2*r + t))) ≤ n * (100 * (r + t + a)) := by
  rw [mul_assoc, ← mul_add]
  apply (mul_le_mul_of_nonneg_left _ hm).trans
    (mul_le_mul_of_nonneg_right hmn (by positivity))
  linarith [mul_le_of_le_one_right hr Arith.Dioph.log2_le]

private lemma proof_mono [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.total b ≤ q.total b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a)) := by
  have hp := le_add_of_nonneg_right (a := p.portLayout.rad) q.portLayout.rad_nonneg
  have hq := le_add_of_nonneg_left (a := q.portLayout.rad) p.portLayout.rad_nonneg
  rw [total, total, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
    sub_le_iff_le_add', ← add_assoc]
  calc
    _ ≤ _ := (Gen.total_duet_bounds p.gen q.cond b hp hq).1
    _ ≤ _ := disk_est b hc h
    _ ≤ _ := add_le_add (Gen.total_duet_bounds p.cond q.gen b hp hq).2 le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      refine overhead (Nat.cast_nonneg _) ?_
        (p.portLayout.rad_nonneg.trans hp) b.tpos.le hc.nonneg
      simp [size]

end PP

theorem Totals.of_estimates : Totals where
  pp b := PP.proof_pp b
  empty b := PP.proof_empty b
  wire b y _ := PP.proof_wire b y
  reindex b := PP.proof_reindex b
  gl b := PP.proof_gl b
  shift b := PP.proof_shift b
  fiber b := PP.proof_fiber b
  sigma b := PP.proof_sigma b
  mono b := PP.proof_mono b

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
