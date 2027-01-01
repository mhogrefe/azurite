/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Interchange.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.TensorBound
public import Azurite.Theory.Schanuel.Schanuel.Presentation.RowBlocks
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Lattice
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Complement
import Azurite.Theory.Schanuel.Schanuel.Presentation.Sector
import Azurite.Theory.Schanuel.Schanuel.Presentation.SmallSpan
import Azurite.Theory.Schanuel.Schanuel.Presentation.ColumnCost
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Dimension

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section

/-!
# Algebra of interchange
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

variable (p : PP X) (q : PP Y)

lemma defect_formula :
    defect b p q =
      Fintype.card q.K * p.gen.total b + Fintype.card p.K * q.gen.total b -
      (p.prod q).cond.total b +
      Fintype.card Y * p.cond.total b + Fintype.card X * q.cond.total b := by
  have e : (p.prod q).gen.total b = (p.gen.prod q.gen).total b :=
    Gen.total_reindex _ _ (PP.zip ..)
  rw [defect,net,e,Gen.total_prod,net,net]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

lemma photo_gen_total :
    (photo p.gen q.gen).gen.total b = (p.prod q).cond.total b := by
  rw [gen_photo,Gen.total_reindex]

lemma defect_views :
    defect b p q = (negative p.gen q.gen).total b - (photo p.gen q.gen).total b := by
  have e : (negative p.gen q.gen).gen.total b = (p.cond.prod q.gen).total b :=
    Gen.total_reindex _ _ (Equiv.prodSumDistrib ..).symm
  rw [defect_formula,PP.total,PP.total,e,photo_gen_total,cond_photo,cond_negative,
    show front p.gen = p.cond from rfl, show front q.gen = q.cond from rfl,
    Gen.total_prod,Gen.total_prod,Gen.total_prod]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

/-- When there is nothing to condition in p both views have no output. -/
lemma defect_zero [Totals] [IsEmpty p.K] : defect b p q = 0 := by
  rw [defect_views,Totals.empty,Totals.empty,sub_self]

lemma cond_swap : (p.prod q).cond.total b = (q.prod p).cond.total b := by
  let f : ((p.K ⊕ X) × q.K ⊕ p.K × Y) ≃ (q.prod p).K :=
    Equiv.sumCongr (Equiv.prodComm ..) (Equiv.prodComm ..)
  rw [← photo_gen_total, ← Gen.total_reindex (q.prod p).cond b f]
  symm
  apply Gen.Injection.total
  refine ⟨Equiv.prodComm ..,fun _ _ _ r => ⟨r.2,r.1⟩,(Equiv.prodComm ..).injective,?_,
    fun _ i h => (h ((Equiv.prodComm ..).surjective i)).elim⟩
  rintro (⟨_,_⟩|⟨_,_⟩) i <;> exact mul_comm ..

lemma defect_symm : defect b p q = defect b q p := by
  rw [defect_formula,defect_formula,cond_swap]
  ring

/-- The conjugate output resource. -/
abbrev foil := Cross.trail p.gen.shadow

lemma foil_prod : foil (p.prod q) = (foil p).prod (foil q) := by
  change Cross.trail (((p.gen.prod q.gen).shadow).rows _ (PP.zip ..).injective) = _
  rw [Gen.shadow_prod]
  rfl

lemma foil_near {a M : ℝ} (t : p.gen.Thread a) (hM : a + p.portLayout.rad + b.t ≤ M) :
    |net b p + (foil p).total b.flip| ≤ p.size * (8 * M) := by
  calc
    _ = |p.gen.total b - (p.cond.total b - (foil p).total b.flip)| := by unfold net; ring_nf
    _ ≤ _ := by
      apply (abs_sub ..).trans
      apply (add_le_add (t.total_near b) (t.complements b)).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ p.size_nonneg
      linarith

lemma tight_estimate {s t M : ℝ} (tp : p.gen.Thread s) (tq : q.gen.Thread t)
    (hh : b.t + p.portLayout.rad + q.portLayout.rad + s + t ≤ M) :
    defect b p q ≤ 24 * M * (p.size * q.size) := by
  have hp := tp.nonneg
  have hq := tq.nonneg
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have hM : 0 ≤ M := by linarith [b.tpos]
  have tu : (p.prod q).gen.Thread (s+t) := (tp.prod tq).row_equiv (PP.zip ..)
  have r : (p.prod q).portLayout.rad ≤ p.portLayout.rad + q.portLayout.rad :=
    (PortLayout.rad_prod_le ..).trans (max_le (by linarith) (by linarith))

  have A := (abs_le.mp (foil_near b _ tp (M := M) (by linarith))).1
  have B := (abs_le.mp (foil_near b _ tq (M := M) (by linarith))).1
  have C := (abs_le.mp (foil_near b _ tu (M := M) (by linarith))).2
  rw [foil_prod,Gen.total_prod,PP.size_prod] at C
  rw [defect]
  linarith only [C, mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (Fintype.card Y)),
    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (Fintype.card X)),
    mul_le_mul_of_nonneg_right q.dim_le_size (mul_nonneg p.size_nonneg hM),
    mul_le_mul_of_nonneg_right p.dim_le_size (mul_nonneg q.size_nonneg hM)]
end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end

end

/-!
# Interchange beyond tight bases
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

/-- Fit both size and support bounds. -/
def Fits (b : VolumeData) (d u : ℝ) (p : PP X) : Prop :=
  p.size ≤ d ∧ b.t + p.portLayout.rad ≤ u

lemma Fits.push {d u : ℝ} {p : PP X} (h : Fits b d u p)
    (M : Matrix Y X ℂ) (e : Surj M) : Fits b d u (p.push M e) :=
  ⟨(p.size_push_le ..).trans h.1,h.2⟩

lemma Fits.mono [Totals] {d u : ℝ} {p q : PP X}
    (hp : Fits b d u p) (hq : Fits b d u q)
    {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    (c : Cost b.t p.portLayout q.portLayout E 0) [DecidableEq X]
    (h : p.Action q 1 E) :
    p.total b ≤ q.total b + 400 * u * d := by
  apply (Totals.mono b c h).trans
  rw [show 400 * u * d = (d+d) * (100 * (u+u)) by ring]
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have := b.tpos
  exact add_le_add le_rfl (mul_le_mul (add_le_add hp.1 hq.1) (by linarith [hp.2,hq.2])
    (by positivity) (add_nonneg (p.size_nonneg.trans hp.1) (q.size_nonneg.trans hq.1)))

lemma views_fit {u d e : ℝ} (p : PP X) (q : PP Y)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :

    Fits b (d*e) u (photo p.gen q.gen) ∧ Fits b (d*e) u (negative p.gen q.gen) := by
  have r : b.t + (p.portLayout.prod q.portLayout).rad ≤ u := by
    have := PortLayout.rad_prod_le p.portLayout q.portLayout
    rcases le_total p.portLayout.rad q.portLayout.rad with h|h
    · rw [max_eq_right h] at this
      linarith [p.portLayout.rad_nonneg]
    · rw [max_eq_left h] at this
      linarith [q.portLayout.rad_nonneg]
  have k := mul_le_mul hp hq q.size_nonneg (p.size_nonneg.trans hp)
  refine ⟨⟨le_trans ?_ k,r⟩,⟨le_trans ?_ k,r⟩⟩
  · simp [photo,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * Fintype.card Y by positivity]
  · simp [negative,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * (Fintype.card q.K + (Fintype.card Y:ℝ)) by positivity]

variable [Totals]

lemma defect_lower (p : PP X) (q : PP Y) :
    -defect b p q ≤ 400 * (b.t + p.portLayout.rad + q.portLayout.rad) * (p.size * q.size) := by
  obtain ⟨hf,hn⟩ := views_fit b p q le_rfl le_rfl le_rfl
  rw [defect_views,neg_sub,sub_le_iff_le_add']
  refine Fits.mono b hf hn (Cost.one ..) ?_
  intro v x h
  rw [one_mulVec,one_mulVec]
  exact photo_implies_negative v x h

@[implicit_reducible] def enlarged (p : PP X) (c : Lift p.gen) : PP c.Z where
  K := p.K
  gen := c.big

lemma defect_lift {u d e : ℝ} (p : PP X) (q : PP Y) (c : Lift p.gen)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hc : (enlarged p c).size ≤ d)
    (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :
    defect b p q ≤ defect b (enlarged p c) q + 800 * u * (d*e) := by
  obtain ⟨hf,hn⟩ := views_fit b p q hp hq hu
  obtain ⟨hf',hn'⟩ := views_fit b (enlarged p c) q hc hq hu
  change Fits _ _ _ (photo c.big q.gen) at hf'
  change Fits _ _ _ (negative c.big q.gen) at hn'
  have pos := Fits.mono b (Fits.push b hf' _ c.surj_spin) hf (Cost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.photo_implies v x h)
  have neg := Fits.mono b hn (Fits.push b hn' _ c.surj_spin) (Cost.one ..) (by
    intro v x h
    rw [one_mulVec,one_mulVec]
    exact c.implies_negative v x h)
  rw [Totals.gl] at pos neg
  rw [defect_views,defect_views]
  change _ ≤ (negative c.big q.gen).total b - (photo c.big q.gen).total b + _
  linarith only [pos,neg]

theorem bounds : Bounds 1624 where
  nonneg := by norm_num
  lower b _ _ _ _ p q := by
    apply (defect_lower b p q).trans
    have := b.tpos
    have := p.portLayout.rad_nonneg
    have := q.portLayout.rad_nonneg
    rw [mul_assoc _ p.size q.size]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p.size_nonneg q.size_nonneg)
  upper b _ _ _ _ p q s t d e hp hq := by
    obtain ⟨i,ti,di⟩ := hp.shade.lift
    obtain ⟨j,tj,ej⟩ := hq.shade.lift
    let r := enlarged p i
    let l := enlarged q j
    let u := b.t + p.portLayout.rad + q.portLayout.rad + s + t
    have h : b.t + p.portLayout.rad + q.portLayout.rad ≤ u := by
      unfold u; linarith [hp.err_nonneg,hq.err_nonneg]
    have h' : b.t + q.portLayout.rad + r.portLayout.rad ≤ u := by
      rw [add_right_comm]; exact h
    have hu := (add_nonneg (add_nonneg b.tpos.le p.portLayout.rad_nonneg) q.portLayout.rad_nonneg).trans h
    have A := defect_lift b p q i hp.card hq.card di h
    have B := defect_lift b q r j hq.card di ej h'
    rw [defect_symm b q r, defect_symm b l r] at B
    have C := (tight_estimate b r l ti tj (M := u) le_rfl).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul di ej l.size_nonneg hp.size_nonneg)
        (by positivity))
    change _ ≤ 1624 * u * d * e
    linarith only [A,B,C]

end TensorBound

open TensorBound

theorem HasInterchange.of_estimates [Totals] : HasInterchange where
  bounds := ⟨_,TensorBound.bounds⟩
  exact_left b _ _ _ _ g q := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    exact defect_zero ..
  exact_right b _ _ _ _ p g := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    rw [defect_symm]
    exact defect_zero ..
