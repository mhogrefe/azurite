/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticTest/Calibration.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Quadrilateral
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Calibration
import Azurite.Theory.Schanuel.Schanuel.CAT.PointedLimit
import Azurite.Theory.Schanuel.Schanuel.Return.TailBound
public import Azurite.Theory.Schanuel.Schanuel.EllipticTest.Uniformity
public import Azurite.Theory.Schanuel.Schanuel.EllipticTest.Detection

set_option linter.all false -- as in the upstream build

section

/-!
# Transport along elliptic paths

The quadrilateral tests imply compatibility of a family of transported
states with the return maps in the limiting metric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Return Circuit CAT Growth Filter EllipticReturn
open scoped Alphabet Topology

namespace EllipticTest

open Strand

variable {ι : Type} {R : Rules} {U : Ultrafilter ι} {s : RotationTree ι GaussianGL → Prop}

/-- Geometry and reference paths -/
structure Course (R : Rules) (U : Ultrafilter ι) (s : RotationTree ι GaussianGL → Prop) where
  H : ι → ℝ
  Y : ι → ℝ
  δ : ι → ℝ
  small : Tendsto δ U (𝓝 0)
  geom : ∀ᶠ i in U, R.geom (H i) (Y i) (δ i)
  fits : FitsAt U s R.S H Y δ
  path : ι → CompactRegion → CompactRegion → BoundaryRotation Deck
  good : ∀ᶠ i in U, ∀ a b,
    Nonempty (TileReturn R.S (H i) (Y i) (δ i) a b (path i a b))
  stay (i) : path i regionI regionI = .const 1
  last (i) : path i regionI regionTranslate = .const M

namespace Course

lemma exists_of_fits (R : Rules) (h : Fits U s) : Nonempty (Course R U s) := by
  classical
  obtain ⟨H, Y, hH, hY, hfit⟩ := h R.S R.finite R.one_mem
  have : UL.Free U := ⟨⟨_, tendsto_nat_floor_atTop.comp hH⟩⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hg (n : ℕ) : ∀ᶠ i in U, R.geom (H i) (Y i) (r n) ∧ 4 ≤ Y i := by
    obtain ⟨L, hL, hl⟩ := R.geom_freq _ (hr n)
    filter_upwards [hH.eventually (eventually_ge_atTop L),
      hH.eventually (eventually_ge_atTop 4),
      hY.eventually (eventually_ge_atTop L)] with i h₁ h₂ h₃
    have hi : 0 < H i := zero_lt_one.trans_le (hL.trans h₁)
    have h₄ : L * H i ≤ Y i := (le_div_iff₀ hi).mp h₃
    exact ⟨hl _ h₁ _ h₄, h₂.trans ((le_mul_of_one_le_left hi.le hL).trans h₄)⟩
  obtain ⟨d, hd, hg'⟩ := UL.diagonal hg
  let δ := r ∘ d
  have small : Tendsto δ U (𝓝 0) := hr'.comp hd
  let path (i : ι) (a b : CompactRegion) : BoundaryRotation Deck :=
    if a = regionI ∧ b = regionI then .const 1
    else if a = regionI ∧ b = regionTranslate then .const M
    else if ok : R.geom (H i) (Y i) (δ i) then (R.returns ok a b).choose
    else .const 1
  have ne : regionTranslate ≠ regionI := by
    intro e
    have hi := congrArg (fun p : CompactRegion => (p.val : ℂ)) e
    change ((M • regionI.val : UpperHalfPlane) : ℂ) = regionI.val at hi
    rw [coe_M_smul, add_eq_left] at hi
    norm_num at hi
  refine ⟨H, Y, δ, small, hg'.mono fun _ => And.left, hfit δ (fun i => hr _) small,
    path, ?_, by simp [path], by simp [path, ne]⟩
  filter_upwards [hg'] with i hi
  intro a b
  have ok : R.geom (H i) (Y i) (δ i) := hi.1
  dsimp only [path]
  rw [dite_eq_left ok]
  split
  · next hab =>
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨.refl R.one_mem hi.2 (hr _).le _⟩
  split
  · next hab =>
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨.translate R.one_mem hi.2 (hr _).le⟩
  exact (R.returns ok a b).choose_spec

variable (c : Course R U s)

/-- Abbreviation for valid paths -/
abbrev Valid (i : ι) (a b : CompactRegion) (p : BoundaryRotation Deck) : Prop :=
  Nonempty (TileReturn R.S (c.H i) (c.Y i) (c.δ i) a b p)

lemma in_script (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck)
    (hp : ∀ᶠ i in U, c.Valid i (a i) (b i) (p i)) :
    s (quad (fun i => c.path i regionI (b i)) (fun i => c.path i regionI (a i)) p
      (fun i => c.path i (b i) regionI)) :=
  c.fits a b _ _ _ _ (c.good.mono fun _ h => h ..) (c.good.mono fun _ h => h ..)
    hp (c.good.mono fun _ h => h ..)

end Course

variable {B : ScaledFamily ι} {S : Strand B}

namespace Strand

variable (S)

abbrev deck (i : ι) : Deck →* Equiv.Perm (S.X i) :=
  (S.rot i).comp cayley

abbrev slide (i : ι) (p : BoundaryRotation Deck) (x : B.arena i (S.X i)) :=
  p.run (fun g => run (S.deck i g)) x

lemma slide_hot (i : ι) (p : BoundaryRotation Deck) : S.slide i p (S.hot i) = S.hot i := by
  simpa only [RotationTree.brush_run] using run_hot (.brush fun _ => p) i (S.deck i)

lemma dist_slide_hot (i : ι) (p : BoundaryRotation Deck) (x : B.arena i (S.X i)) :
    dist (S.slide i p x) (S.hot i) ≤ dist x (S.hot i) := by
  have h := (RotationTree.brush fun _ => p).dist_run_le i
    (act := fun g => run (S.deck i g)) (fun g => isometry_run _) x (S.hot i)
  rw [RotationTree.brush_run, RotationTree.brush_run] at h
  exact (show dist (S.slide i p x) (S.hot i) = dist (S.slide i p x) (S.slide i p (S.hot i)) by
    rw [slide_hot]).le.trans h

lemma fee_slide_hot [∀ i, (B.arena i).Buffered] (i : ι) (p : BoundaryRotation Deck)
    (x : B.arena i (S.X i)) (t : ℝ) :
    tailNorm (S.slide i p x) (S.hot i) t ≤ tailNorm x (S.hot i) t := by
  calc
    _ = tailNorm (S.slide i p x) (S.slide i p (S.hot i)) t := by rw [slide_hot]
    _ ≤ tailNorm x (S.hot i) t := by
      unfold slide
      apply BoundaryRotation.tailNorm_run_le
      intro g u v
      exact (tailNorm_run (S.deck i g) u v t).le

end Strand

namespace Course

variable (c : Course R B.U s)

/-- Our family of states -/
abbrev family (x : S.At) (i : ι) (a : CompactRegion) : B.arena i (S.X i) :=
  S.slide i (c.path i regionI a) (x i)

lemma base_family (x : S.At) (i : ι) : c.family x i regionI = x i := by
  rw [family, c.stay, slide, BoundaryRotation.const_run, map_one]
  exact run_id _

lemma last_family (x : S.At) (i : ι) :
    c.family x i regionTranslate = run (S.deck i M) (c.family x i regionI) := by
  rw [base_family, family, c.last, slide, BoundaryRotation.const_run]

private lemma quad_bound {X : Type*} [MetricSpace X] [Space X] {x o a b z : X}
    (ha : dist a o ≤ dist x o) (hb : dist b o ≤ dist x o)
    (hz : dist z o ≤ dist (chord a b halfTime) o) :
    dist b a ^ 2 ≤ 8 * dist x o * dist z x := by
  have hm := cn a b halfTime o
  rw [coe_halfTime, dist_comm o, dist_comm o a, dist_comm o b, dist_comm a b] at hm
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have hz' := pow_le_pow_left₀ dist_nonneg hz 2
  have ht := mul_le_mul_of_nonneg_left (dist_triangle x z o)
    (show 0 ≤ dist x o from dist_nonneg)
  rw [dist_comm x z] at ht
  linear_combination 4 * hm + 2 * ha' + 2 * hb' + 4 * hz' + 8 * ht +
    4 * sq_nonneg (dist z o - dist x o)

private abbrev script (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) :=
  quad (fun i => c.path i regionI (b i)) (fun i => c.path i regionI (a i)) p
    (fun i => c.path i (b i) regionI)

private lemma script_bound (x : S.At) (a b : ι → CompactRegion) (p : ι → BoundaryRotation Deck) (i : ι) :
    dist (S.slide i (p i) (c.family x i (a i))) (c.family x i (b i)) ^ 2 ≤
      8 * dist (x i) (S.hot i) * dist (repaint (c.script a b p) x i) (x i) := by
  apply quad_bound
  · exact S.dist_slide_hot i (c.path i regionI (b i)) _
  · exact (S.dist_slide_hot i (p i) (c.family x i (a i))).trans
      (S.dist_slide_hot i (c.path i regionI (a i)) _)
  · rw [repaint_apply, script, quad_run]
    exact S.dist_slide_hot i (c.path i (b i) regionI) _

private lemma uniform {K : Type} [Nonempty K] {P : ι → K → Prop}
    (h : ∀ a : ι → K, ∀ᶠ i in U, P i (a i)) :
    ∀ᶠ i in U, ∀ z, P i z := by
  classical
  filter_upwards [h (fun i => Classical.epsilon (fun z => ¬P i z))] with i hi z
  by_contra hz
  exact Classical.epsilon_spec (p := fun z => ¬P i z) ⟨z, hz⟩ hi

variable {x : S.At} {L : ℝ}

lemma small_motion (hx : ∀ q, s q → StateFamily.sq (repaint q x) x = 0)
    (hl : ∀ᶠ i in B.U, √(B.weight i) * dist (x i) (S.hot i) < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in B.U, ∀ a b p, c.Valid i a b p →
      √(B.weight i) * dist (S.slide i p (c.family x i a)) (c.family x i b) < ε := by
  have : Nonempty CompactRegion := ⟨regionI⟩
  have : Nonempty (BoundaryRotation Deck) := ⟨.const M⟩
  refine uniform fun a => uniform fun b => uniform fun p => Ultrafilter.eventually_imp.mpr ?_
  intro hp
  let y := repaint (c.script a b p) x
  have h0 : y.distRoot x = 0 :=
    (y.distRoot_eq_zero_iff _).mpr (hx _ (c.in_script a b p hp))
  have ht : Tendsto (fun i => √(B.weight i) * dist (y i) (x i)) B.U (𝓝 0) :=
    B.root.eval_eq_zero_iff.mp h0
  have ht' := ht.const_mul (8 * L)
  rw [mul_zero] at ht'
  filter_upwards [hl, ht'.eventually_lt_const (show 0 < ε^2 by positivity)] with i hi him
  refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
  calc
    _ ≤ √(B.weight i) ^ 2 * (8 * dist (x i) (S.hot i) * dist (y i) (x i)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (c.script_bound ..) (sq_nonneg _)
    _ = 8 * (√(B.weight i) * dist (x i) (S.hot i)) * (√(B.weight i) * dist (y i) (x i)) := by ring
    _ ≤ 8 * L * (√(B.weight i) * dist (y i) (x i)) := by gcongr
    _ < _ := him

end Course

end EllipticTest

end OAI.NumberTheory.Transcendence.Schanuel
end
end

end

/-!
# Uniform calibration and spin

We transport vertically fixed states along elliptic paths to apply the
fixed-scale calibration inequality. Uniform tail bounds control the error.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open EllipticReturn Return Growth Filter CAT Strand
open scoped Alphabet

variable {ι : Type} (M : DigitScale ι)

private lemma remove (i : ι) (r : ℝ) :
    √(M.weight i) * (r * √(M.r i)) = r := by
  rw [M.weight_eq, Real.sqrt_inv, mul_left_comm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.r_pos i)).ne', mul_one]

private lemma lt_scale (i : ι) {a b : ℝ} (h : √(M.weight i) * a < b) :
    a < b * √(M.r i) :=
  (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (M.weight_pos i))).mp
    (h.trans_eq (remove ..).symm)

variable [∀ i, (M.arena i).Buffered]
variable {s : RotationTree ι GaussianGL → Prop} {R : Rules} {S : Strand M.toScaledFamily}
variable (c : Course R M.U s) {η : ℝ}

/-- Calibration on an elliptic course -/
lemma calibrate (hη : 0 < η) (Δ : ∀ i, M.arena i (S.X i) → ℝ)
    (hl : ∀ᶠ i in M.U, CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) η (S.deck i) (Δ i))
    (x : S.At)
    (hp : ∀ p, s p → StateFamily.sq (repaint p x) x = 0)
    (hb : ∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (S.hot i) < B)
    (htail : ∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
      √(M.weight i) * tailNorm (x i) (S.hot i) (t * √(M.r i)) < y) :
    M.root.eval (fun i => Δ i (x i)) ≤ algebraMap ℝ _ (R.C * η) := by
  obtain ⟨B, hB, hbx⟩ := hb
  obtain ⟨y, hy, rate⟩ := R.rate_exists η hη
  obtain ⟨t, ht, hf⟩ := htail y hy
  obtain ⟨ζ, hζ, rate'⟩ := rate t ht
  obtain ⟨T, hT, hf'⟩ := htail ζ hζ
  obtain ⟨ε, he, hr⟩ := rate' T hT B hB
  rw [← trim_const]
  apply trim_mono
  filter_upwards [hl, hbx, hf, hf', c.small_motion hp hbx he,
    c.small.eventually_lt_const he] with i lamp hbi hfi hfi' hm hd
  have prep : Prepared R (M.k i) (c.H i) (c.Y i) (c.δ i) η t T B y ζ ε (S.deck i)
      (c.family x i) := {
    rate := hr
    small := hd
    end_eq := c.last_family x i
    bounded a := (S.dist_slide_hot ..).trans_lt (lt_scale M i hbi)
    fee a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi)
    fee' a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi')
    move a b p h := lt_scale M i (hm a b p ⟨h⟩) }
  have h := lamp.calibrate _ prep
  rw [Course.base_family] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (remove M i _)

lemma spinner {P : BaseFam M.toScaledFamily}
    (hl : Lit M) (hg : Fits M.U s)
    (hp : ∀ {T : Strand M.toScaledFamily} (x : T.At), P x →
      (∀ p, s p → StateFamily.sq (repaint p x) x = 0) ∧
      (∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (T.hot i) < B) ∧
      (∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
        √(M.weight i) * tailNorm (x i) (T.hot i) (t * √(M.r i)) < y)) :
    HasSpinner P (cayley EllipticReturn.M) := by
  obtain ⟨R, hR⟩ := hl
  obtain ⟨c⟩ := Course.exists_of_fits R hg
  intro T ε he
  have hη := div_pos he R.C_pos
  obtain ⟨Δ, hd⟩ : ∃ Δ : ∀ i, M.arena i (T.X i) → ℝ, ∀ᶠ i in M.U,
      CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i) (Δ i) := by
    refine ⟨fun i => Classical.epsilon
      (CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i)), ?_⟩
    filter_upwards [c.geom, hR] with i hi hl
    exact Classical.epsilon_spec (hl _ _ _ hi _ hη _ (T.deck i))
  refine ⟨⟨Δ, hd.mono fun _ h => Probe.bigger _ cayley h.toProbe⟩,
    hd.mono fun _ h => h.spin, fun x hx => ?_⟩
  obtain ⟨hr, hb, hf⟩ := hp x hx
  exact (calibrate M c hη Δ hd x hr hb hf).trans_eq
    (congrArg _ (mul_div_cancel₀ ε R.C_pos.ne'))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
