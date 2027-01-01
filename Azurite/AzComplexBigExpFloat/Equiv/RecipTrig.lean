/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrig
public import Azurite.AzComplexBigExpFloat.Equiv.Tan
public import Azurite.AzBigExpFloat.Equiv.Sec
public import Azurite.AzBigExpFloat.Equiv.Csc
public import Azurite.AzBigExpFloat.Equiv.Cot
public import Azurite.AzBigExpFloat.Equiv.Sech
public import Azurite.AzBigExpFloat.Equiv.Csch
public import Azurite.AzBigExpFloat.Equiv.Coth

@[expose] public section

/-!
# Correct rounding of `sec z`, `csc z` and `cot z`

* `secPrecRound_eq_liftC`, `cscPrecRound_eq_liftC`, `cotPrecRound_eq_liftC`: for **all** operands the functions are the lifts of
  the specifications `CSpec.sec`, `CSpec.csc` and `CSpec.cot`, whose parts are `CSpec.secCsc` and `CSpec.cotPartOf` (the rules in
  `RecipTrig.lean`).
* `secPrecRound_eq_roundC`, `cscPrecRound_eq_roundC`, `cotPrecRound_eq_roundC`: for a finite `z` (`z ≠ 0` for the last two) the
  results are `1/cos z`, `1/sin z` and `cos z/sin z` with the two parts correctly rounded, independently.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The parts on the axes -/

theorem recipPart_axis (cs : Bool) {x : ℝ} (hx : cs = true → Real.sin x ≠ 0) :
    recipPart cs false x 0 = if cs then 1 / Real.sin x else 1 / Real.cos x := by
  unfold recipPart
  cases cs
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Real.cosh_zero, Real.sinh_zero]
    by_cases h : Real.cos x = 0
    · simp [h]
    · field_simp; ring
  · have := hx rfl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Real.cosh_zero, Real.sinh_zero]
    field_simp
    ring

theorem recipPart_im_axis (cs : Bool) {y : ℝ} (hy : y ≠ 0) :
    recipPart cs cs 0 y = if cs then (Real.sinh y)⁻¹ else (Real.cosh y)⁻¹ := by
  have h1 : Real.sinh y ≠ 0 := fun h => hy (Real.sinh_eq_zero.mp h)
  have h2 := (Real.cosh_pos y).ne'
  unfold recipPart
  cases cs
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Real.cos_zero, one_mul, one_pow]
    rw [add_comm, ← Real.cosh_sq]
    field_simp
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Real.cos_zero, Real.sin_zero, one_mul]
    field_simp
    ring

theorem recipPart_zero {cs im : Bool} {x y : ℝ} (h : ((cs != im) = true ∧ x = 0) ∨ (im = true ∧ y = 0)) :
    recipPart cs im x y = 0 := by
  unfold recipPart
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp

theorem cotPart_axis {x : ℝ} (hx : Real.sin x ≠ 0) : cotPart false x 0 = Real.cos x / Real.sin x := by
  unfold cotPart
  simp only [Bool.false_eq_true, ↓reduceIte, Real.sinh_zero]
  field_simp
  ring

theorem cotPart_im_axis {y : ℝ} (hy : y ≠ 0) : cotPart true 0 y = (Real.tanh y)⁻¹ := by
  have h1 : Real.sinh y ≠ 0 := fun h => hy (Real.sinh_eq_zero.mp h)
  have h2 := (Real.cosh_pos y).ne'
  unfold cotPart
  simp only [↓reduceIte, Real.sin_zero, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem cotPart_zero {im : Bool} {x y : ℝ} (h : if im then y = 0 else x = 0) : cotPart im x y = 0 := by
  unfold cotPart
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> rw [h] <;> simp

/-- `csc` and `cot` where the sine is not `0`. -/
theorem csc_cot_coe {x : ℝ} (hx : Real.sin x ≠ 0) :
    finiteOrNone (AzBigExpFloat.Spec.csc (x : EReal)) = some ((1 / Real.sin x : ℝ) : EReal) ∧
      finiteOrNone (AzBigExpFloat.Spec.cot (x : EReal)) = some ((Real.cos x / Real.sin x : ℝ) : EReal) := by
  rw [Spec.csc_coe, Spec.cot_coe]
  unfold Spec.cscSigned Spec.cotSigned
  rw [ite_eq_right hx, ite_eq_right hx, finiteOrNone_coe, finiteOrNone_coe]
  exact ⟨rfl, rfl⟩

/-! ### The specifications -/

namespace CSpec

open Classical in
/-- A part of `sec (a + ib)`, or of `csc (a + ib)` for `cs` (the negative of the imaginary one), by the rules. -/
noncomputable def secCsc (cs im : Bool) (a b : Option EReal) : Option EReal :=
  if cs = true ∧ a = some 0 ∧ b = some 0 then none
  else if (b = some ⊤ ∨ b = some ⊥) ∨ ((cs != im) = true ∧ a = some 0) ∨ (im = true ∧ b = some 0) then some 0
  else if (∃ x : ℝ, a = some (x : EReal)) ∧ ∃ y : ℝ, b = some (y : EReal) then
    some ((recipPart cs im (a.getD 0).toReal (b.getD 0).toReal : ℝ) : EReal)
  else none

open Classical in
/-- The real part of `cot (a + ib)`, or the negative of the imaginary part, by the rules. -/
noncomputable def cotPartOf (im : Bool) (a b : Option EReal) : Option EReal :=
  if a = some 0 ∧ b = some 0 then none
  else if b = some ⊤ then some ((if im then 1 else 0 : ℝ) : EReal)
  else if b = some ⊥ then some ((if im then -1 else 0 : ℝ) : EReal)
  else if if im then b = some 0 else a = some 0 then some 0
  else if (∃ x : ℝ, a = some (x : EReal)) ∧ ∃ y : ℝ, b = some (y : EReal) then
    some ((cotPart im (a.getD 0).toReal (b.getD 0).toReal : ℝ) : EReal)
  else none

/-- `sec v`. -/
noncomputable def sec (v : CVal) : CVal := (secCsc false false v.1 v.2, secCsc false true v.1 v.2)

/-- `csc v`. -/
noncomputable def csc (v : CVal) : CVal := (secCsc true false v.1 v.2, (secCsc true true v.1 v.2).map fun x => -x)

/-- `cot v`. -/
noncomputable def cot (v : CVal) : CVal := (cotPartOf false v.1 v.2, (cotPartOf true v.1 v.2).map fun x => -x)

end CSpec

theorem exists_real (r : ℝ) : ∃ x : ℝ, (some (r : EReal) : Option EReal) = some (x : EReal) := ⟨r, rfl⟩

theorem exists_zero : ∃ x : ℝ, (some 0 : Option EReal) = some (x : EReal) := ⟨0, by simp⟩

/-- The kinds of a float, for the rules. -/
theorem kinds (x : AzBigExpFloat) : (x.isZero = true ∧ x.toVal = some 0) ∨ (x.isInfinite = true ∧ x.isZero = false ∧
      (x.toVal = some ⊤ ∨ x.toVal = some ⊥)) ∨ (x.isNormal = true ∧ x.isZero = false ∧ x.isInfinite = false ∧
        fval x ≠ 0 ∧ x.toVal = some ((fval x : ℝ) : EReal)) ∨
    (x = .nan ∧ x.isZero = false ∧ x.isInfinite = false ∧ x.isNormal = false ∧ x.toVal = none) := by
  cases x with
  | nan => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))
  | zero => exact Or.inl ⟨rfl, toVal_zero⟩
  | infinity s => refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩); cases s <;> simp
  | finite s e q m hv =>
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, fval_normal_ne_zero (b := .finite s e q m hv) rfl,
      toVal_of_isFinite (x := .finite s e q m hv) rfl⟩))

theorem sin_fval_ne {a : AzBigExpFloat} (h : a.isNormal = true) : Real.sin (fval a) ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_rat_fval ((isNormal_iff_isFinite_ne_zero a).mp h).1
  have h0 := fval_normal_ne_zero h
  rw [hq] at h0 ⊢
  exact (irrational_sin_rat (by exact_mod_cast h0)).ne_zero

/-- **Every part of `sec` and `csc` follows the rules**, for all operands. -/
theorem recipRulePart_eq (cs im : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    recipRulePart cs im a b p mode = roundVal p mode (CSpec.secCsc cs im a.toVal b.toVal) := by
  unfold recipRulePart CSpec.secCsc
  rcases kinds b with ⟨b1, b2⟩ | ⟨b1, b0, b2⟩ | ⟨b1, b0, bi, bn, b2⟩ | ⟨-, b0, bi, bn, b2⟩
  · -- `b = 0`
    have bi : b.isInfinite = false := by cases b <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isInfinite]
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b1, bi, a2, b2]
      cases cs
      · cases im
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self, false_and,
            Option.some.injEq, EReal.zero_ne_top, EReal.zero_ne_bot, Option.getD_some, EReal.toReal_zero]
          rw [ite_eq_left (And.intro (exists_zero) (exists_zero)), secPrecRound_eq_liftVal, liftVal, a2, Option.bind_some, ← EReal.coe_zero,
            Spec.sec_coe, recipPart_axis false (by simp)]
          rfl
        · simp
      · simp
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      have har : ¬ ∃ x : ℝ, a.toVal = some (x : EReal) := by
        rintro ⟨x, hx⟩; rcases a2 with h | h <;> rw [h] at hx <;> simp at hx
      rw [a0, b1, bi, b2]
      cases im
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false, ha0, false_and, and_false,
          har, Option.some.injEq, EReal.zero_ne_top, EReal.zero_ne_bot, or_self]
        cases cs
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [secPrecRound_eq_liftVal, liftVal]
          rcases a2 with h | h <;> rw [h] <;> simp
        · simp only [↓reduceIte]
          rw [cscPrecRound_eq_liftVal, liftVal]
          rcases a2 with h | h <;> rw [h] <;> simp
      · simp [ha0]
    · have hs := sin_fval_ne a1
      rw [a0, b1, bi, a2, b2]
      cases im
      · have hx : ((fval a : ℝ) : EReal) ≠ 0 := by exact_mod_cast an
        simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Option.some.injEq, hx,
          false_and, and_false, EReal.zero_ne_top, EReal.zero_ne_bot, or_self, Option.getD_some, EReal.toReal_coe,
          EReal.toReal_zero]
        rw [ite_eq_left (And.intro (exists_real _) (exists_zero)), recipPart_axis cs (fun _ => hs)]
        cases cs
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [secPrecRound_eq_liftVal, liftVal, a2, Option.bind_some, Spec.sec_coe]
        · simp only [↓reduceIte]
          rw [cscPrecRound_eq_liftVal, liftVal, a2, Option.bind_some, (csc_cot_coe hs).1]
      · simp [an]
    · rw [b1, bi, b2]
      cases im
      · simp only [AzBigExpFloat.isZero, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
          toVal_nan, reduceCtorEq, false_and, and_false, exists_false, Option.some.injEq, EReal.zero_ne_top,
          EReal.zero_ne_bot, or_self]
        cases cs
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [secPrecRound_eq_liftVal]; rfl
        · simp only [↓reduceIte]
          rw [cscPrecRound_eq_liftVal]; rfl
      · simp [AzBigExpFloat.isZero]
  · -- `b = ±∞`
    have hb0 : b.toVal ≠ some 0 := by rcases b2 with h | h <;> rw [h] <;> simp
    rw [b0, b1]
    simp [hb0, b2]
  · -- `b` finite, not `0`
    have hb0 : ((fval b : ℝ) : EReal) ≠ 0 := by exact_mod_cast bn
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b0, bi, a2, b2]
      by_cases hc : (cs != im) = true
      · simp [hc, hb0]
      · have hci : im = cs := by cases cs <;> cases im <;> simp_all
        subst hci
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and, Bool.or_self,
          Option.some.injEq, hb0, and_false, EReal.coe_ne_top, EReal.coe_ne_bot, or_self, Option.getD_some, EReal.toReal_coe,
          EReal.toReal_zero, false_and]
        rw [ite_eq_left (And.intro (exists_zero) (exists_real _)), recipPart_im_axis _ bn]
        cases im
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [sechPrecRound_eq_liftVal, liftVal, b2, Option.bind_some, Spec.sech_coe]
        · simp only [↓reduceIte]
          rw [cschPrecRound_eq_liftVal, liftVal, b2, Option.bind_some, Spec.csch_coe bn, finiteOrNone_coe]
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      have har : ¬ ∃ x : ℝ, a.toVal = some (x : EReal) := by
        rintro ⟨x, hx⟩; rcases a2 with h | h <;> rw [h] at hx <;> simp at hx
      have han : a.isNormal = false := by cases a <;> simp_all [AzBigExpFloat.isInfinite, AzBigExpFloat.isNormal]
      rw [a0, b0, bi, b2]
      simp [ha0, hb0, har, han]
    · have ha0 : ((fval a : ℝ) : EReal) ≠ 0 := by exact_mod_cast an
      rw [a0, b0, bi, a2, b2]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Option.some.injEq, ha0, hb0, and_false,
        EReal.coe_ne_top, EReal.coe_ne_bot, or_self, Option.getD_some, EReal.toReal_coe]
      rw [dite_eq_left ⟨a1, b1⟩, ite_eq_left (And.intro (exists_real _) (exists_real _)), recipPartRound_eq]
    · rw [b0, bi, b2]
      simp [AzBigExpFloat.isZero, AzBigExpFloat.isNormal, bn]
  · -- `b` undefined
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b0, bi, a2, b2]
      by_cases hc : (cs != im) = true
      · simp [hc]
      · have hci : im = cs := by cases cs <;> cases im <;> simp_all
        subst hci
        cases im
        · simp [sechPrecRound_eq_liftVal, liftVal, b2]
        · simp [cschPrecRound_eq_liftVal, liftVal, b2]
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      rw [a0, b0, bi, b2]
      simp [ha0, bn]
    · rw [a0, b0, bi, a2, b2]
      simp [an, bn]
    · rw [b0, bi, b2]
      simp [AzBigExpFloat.isZero, bn]

/-- **Every part of `cot` follows the rules**, for all operands. -/
theorem cotRulePart_eq (im : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cotRulePart im a b p mode = roundVal p mode (CSpec.cotPartOf im a.toVal b.toVal) := by
  unfold cotRulePart CSpec.cotPartOf
  rcases kinds b with ⟨b1, b2⟩ | ⟨b1, b0, b2⟩ | ⟨b1, b0, bi, bn, b2⟩ | ⟨-, b0, bi, bn, b2⟩
  · -- `b = 0`
    have bi : b.isInfinite = false := by cases b <;> simp_all [AzBigExpFloat.isZero, AzBigExpFloat.isInfinite]
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b1, a2, b2]; simp
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      have har : ¬ ∃ x : ℝ, a.toVal = some (x : EReal) := by
        rintro ⟨x, hx⟩; rcases a2 with h | h <;> rw [h] at hx <;> simp at hx
      rw [a0, b1, bi, b2]
      cases im
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_self, ha0, false_and, har, Option.some.injEq,
          EReal.zero_ne_top, EReal.zero_ne_bot]
        rw [cotPrecRound_eq_liftVal, liftVal]
        rcases a2 with h | h <;> rw [h] <;> simp
      · simp [ha0]
    · have hs := sin_fval_ne a1
      have hx : ((fval a : ℝ) : EReal) ≠ 0 := by exact_mod_cast an
      rw [a0, b1, bi, a2, b2]
      cases im
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Option.some.injEq, hx, false_and,
          EReal.zero_ne_top, EReal.zero_ne_bot, Option.getD_some, EReal.toReal_coe, EReal.toReal_zero]
        rw [ite_eq_left (And.intro (exists_real _) (exists_zero)), cotPart_axis hs, cotPrecRound_eq_liftVal, liftVal, a2, Option.bind_some,
          (csc_cot_coe hs).2]
      · simp [an]
    · rw [b1, bi, b2]
      cases im
      · simp only [AzBigExpFloat.isZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_self, toVal_nan, reduceCtorEq,
          false_and, exists_false, Option.some.injEq, EReal.zero_ne_top, EReal.zero_ne_bot]
        rw [cotPrecRound_eq_liftVal]; rfl
      · simp [AzBigExpFloat.isZero]
  · -- `b = ±∞`
    rw [b0, b1]
    cases im
    · rcases b2 with h | h <;> rw [h] <;> simp
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
      rw [cothPrecRound_eq_liftVal, liftVal]
      rcases b2 with h | h <;> rw [h] <;> simp [-EReal.coe_one, -EReal.coe_neg]
  · -- `b` finite, not `0`
    have hb0 : ((fval b : ℝ) : EReal) ≠ 0 := by exact_mod_cast bn
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b0, bi, a2, b2]
      cases im
      · simp [bn]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Option.some.injEq, hb0, and_false,
          EReal.coe_ne_top, EReal.coe_ne_bot, Option.getD_some, EReal.toReal_coe, EReal.toReal_zero]
        rw [ite_eq_left (And.intro (exists_zero) (exists_real _)), cotPart_im_axis bn, cothPrecRound_eq_liftVal, liftVal, b2, Option.bind_some,
          Spec.coth_coe bn, finiteOrNone_coe]
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      have har : ¬ ∃ x : ℝ, a.toVal = some (x : EReal) := by
        rintro ⟨x, hx⟩; rcases a2 with h | h <;> rw [h] at hx <;> simp at hx
      have han : a.isNormal = false := by cases a <;> simp_all [AzBigExpFloat.isInfinite, AzBigExpFloat.isNormal]
      rw [a0, b0, bi, b2]
      cases im <;> simp [ha0, hb0, har, han]
    · have ha0 : ((fval a : ℝ) : EReal) ≠ 0 := by exact_mod_cast an
      rw [a0, b0, bi, a2, b2]
      cases im <;>
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Option.some.injEq, ha0, hb0, and_false,
          EReal.coe_ne_top, EReal.coe_ne_bot, Option.getD_some, EReal.toReal_coe]
        rw [dite_eq_left ⟨a1, b1⟩, ite_eq_left (And.intro (exists_real _) (exists_real _)), cotPartRound_eq]
    · rw [b0, bi, b2]
      cases im <;> simp [AzBigExpFloat.isZero, AzBigExpFloat.isNormal, bn]
  · -- `b` undefined
    rcases kinds a with ⟨a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a1, a0, ai, an, a2⟩ | ⟨rfl, a0, ai, an, a2⟩
    · rw [a1, b0, bi, a2, b2]
      cases im
      · simp
      · simp [cothPrecRound_eq_liftVal, liftVal, b2]
    · have ha0 : a.toVal ≠ some 0 := by rcases a2 with h | h <;> rw [h] <;> simp
      rw [a0, b0, bi, b2]
      cases im <;> simp [ha0, bn]
    · rw [a0, b0, bi, a2, b2]
      cases im <;> simp [an, bn]
    · rw [b0, bi, b2]
      cases im <;> simp [AzBigExpFloat.isZero, bn]

/-! ### The complex functions -/

theorem secCsc_coe (cs im : Bool) {x y : ℝ} (h : cs = true → x ≠ 0 ∨ y ≠ 0) :
    CSpec.secCsc cs im (some (x : EReal)) (some (y : EReal)) = some ((recipPart cs im x y : ℝ) : EReal) := by
  unfold CSpec.secCsc
  have h1 : ¬ (cs = true ∧ (some (x : EReal) : Option EReal) = some 0 ∧ (some (y : EReal) : Option EReal) = some 0) := by
    simp only [Option.some.injEq, EReal.coe_eq_zero]
    rintro ⟨hc, hx, hy⟩
    exact (h hc).elim (fun h => h hx) (fun h => h hy)
  rw [ite_eq_right h1]
  split_ifs with h2 h3
  · simp only [Option.some.injEq, EReal.coe_ne_top, EReal.coe_ne_bot, or_self, false_or, EReal.coe_eq_zero] at h2
    rw [recipPart_zero h2, EReal.coe_zero]
  · simp
  · exact absurd ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ h3

theorem cotPartOf_coe (im : Bool) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    CSpec.cotPartOf im (some (x : EReal)) (some (y : EReal)) = some ((cotPart im x y : ℝ) : EReal) := by
  unfold CSpec.cotPartOf
  have h1 : ¬ ((some (x : EReal) : Option EReal) = some 0 ∧ (some (y : EReal) : Option EReal) = some 0) := by
    simp only [Option.some.injEq, EReal.coe_eq_zero]
    rintro ⟨hx, hy⟩
    exact h.elim (fun h => h hx) (fun h => h hy)
  rw [ite_eq_right h1, ite_eq_right (by simp), ite_eq_right (by simp)]
  by_cases h2 : if im then (some (y : EReal) : Option EReal) = some 0 else (some (x : EReal) : Option EReal) = some 0
  · rw [ite_eq_left h2]
    simp only [Option.some.injEq, EReal.coe_eq_zero] at h2
    rw [cotPart_zero h2, EReal.coe_zero]
  · rw [ite_eq_right h2, ite_eq_left ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩]
    simp

theorem sin_cos_parts (c : ℂ) : Complex.sin c = ⟨Real.sin c.re * Real.cosh c.im, Real.cos c.re * Real.sinh c.im⟩ ∧
    Complex.cos c = ⟨Real.cos c.re * Real.cosh c.im, -(Real.sin c.re * Real.sinh c.im)⟩ := by
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  constructor
  · conv_lhs => rw [e, Complex.sin_add_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  · conv_lhs => rw [e, Complex.cos_add_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem normSq_sin_cos (x y : ℝ) :
    (Real.sin x * Real.cosh y) * (Real.sin x * Real.cosh y) + (Real.cos x * Real.sinh y) * (Real.cos x * Real.sinh y)
        = Real.sin x ^ 2 + Real.sinh y ^ 2 ∧
      (Real.cos x * Real.cosh y) * (Real.cos x * Real.cosh y) + -(Real.sin x * Real.sinh y) * -(Real.sin x * Real.sinh y)
        = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  constructor
  · linear_combination Real.sin x ^ 2 * h2 + Real.sinh y ^ 2 * h1
  · linear_combination Real.cos x ^ 2 * h2 + Real.sinh y ^ 2 * h1

/-- The parts of `1/cos c`, `1/sin c` and `cos c/sin c`. -/
theorem recip_parts (c : ℂ) :
    ((Complex.cos c)⁻¹.re = recipPart false false c.re c.im ∧ (Complex.cos c)⁻¹.im = recipPart false true c.re c.im) ∧
    ((Complex.sin c)⁻¹.re = recipPart true false c.re c.im ∧ (Complex.sin c)⁻¹.im = -recipPart true true c.re c.im) ∧
    ((Complex.cos c / Complex.sin c).re = cotPart false c.re c.im ∧
      (Complex.cos c / Complex.sin c).im = -cotPart true c.re c.im) := by
  obtain ⟨hs, hc⟩ := sin_cos_parts c
  obtain ⟨n1, n2⟩ := normSq_sin_cos c.re c.im
  have h1 : (1 : ℂ) = ⟨1, 0⟩ := rfl
  have k1 := Real.sin_sq_add_cos_sq c.re
  have k2 := Real.cosh_sq c.im
  obtain ⟨a1, a2⟩ := div_parts h1 hc
  obtain ⟨b1, b2⟩ := div_parts h1 hs
  obtain ⟨c1, c2⟩ := div_parts hc hs
  rw [n2] at a1 a2
  rw [n1] at b1 b2 c1 c2
  rw [← one_div, ← one_div, a1, a2, b1, b2, c1, c2]
  unfold recipPart cotPart
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · rw [← neg_div]; congr 1; ring
  · congr 1; linear_combination Real.sin c.re * Real.cos c.re * k2
  · rw [← neg_div]; congr 1; linear_combination -(Real.sinh c.im * Real.cosh c.im) * k1

theorem ne_zero_parts {c : ℂ} (h : c ≠ 0) : c.re ≠ 0 ∨ c.im ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (Complex.ext hc.1 hc.2)

theorem sec_ofComplex (c : ℂ) : CSpec.sec (CVal.ofComplex c) = CVal.ofComplex (Complex.cos c)⁻¹ := by
  obtain ⟨⟨h1, h2⟩, -⟩ := recip_parts c
  unfold CSpec.sec CVal.ofComplex
  rw [secCsc_coe _ _ (by simp), secCsc_coe _ _ (by simp), h1, h2]

theorem csc_ofComplex {c : ℂ} (h0 : c ≠ 0) : CSpec.csc (CVal.ofComplex c) = CVal.ofComplex (Complex.sin c)⁻¹ := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := recip_parts c
  unfold CSpec.csc CVal.ofComplex
  rw [secCsc_coe _ _ (fun _ => ne_zero_parts h0), secCsc_coe _ _ (fun _ => ne_zero_parts h0), h1, h2, Option.map_some,
    EReal.coe_neg]

theorem cot_ofComplex {c : ℂ} (h0 : c ≠ 0) :
    CSpec.cot (CVal.ofComplex c) = CVal.ofComplex (Complex.cos c / Complex.sin c) := by
  obtain ⟨-, -, h1, h2⟩ := recip_parts c
  unfold CSpec.cot CVal.ofComplex
  rw [cotPartOf_coe _ (ne_zero_parts h0), cotPartOf_coe _ (ne_zero_parts h0), h1, h2, Option.map_some, EReal.coe_neg]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sec z`** is the lift of `CSpec.sec`, for all operands. -/
theorem secPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    secPrecRound z pRe pIm mRe mIm = liftC CSpec.sec z pRe pIm mRe mIm := by
  unfold secPrecRound liftC CSpec.sec
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRulePart_eq, recipRulePart_eq]
  rfl

/-- **`sec z` is correctly rounded.** -/
theorem secPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    secPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((Complex.cos (toComplex z))⁻¹) := by
  rw [secPrecRound_eq_liftC, liftC_finite (g := fun c => (Complex.cos c)⁻¹) hz (sec_ofComplex _)]

/-- **`csc z`** is the lift of `CSpec.csc`, for all operands. -/
theorem cscPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    cscPrecRound z pRe pIm mRe mIm = liftC CSpec.csc z pRe pIm mRe mIm := by
  unfold cscPrecRound liftC CSpec.csc roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRulePart_eq, recipRulePart_eq, roundVal_map_neg]
  rfl

/-- **`csc z` is correctly rounded.** -/
theorem cscPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    cscPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((Complex.sin (toComplex z))⁻¹) := by
  rw [cscPrecRound_eq_liftC, liftC_finite (g := fun c => (Complex.sin c)⁻¹) hz (csc_ofComplex h0)]

/-- **`cot z`** is the lift of `CSpec.cot`, for all operands. -/
theorem cotPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    cotPrecRound z pRe pIm mRe mIm = liftC CSpec.cot z pRe pIm mRe mIm := by
  unfold cotPrecRound liftC CSpec.cot roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), cotRulePart_eq, cotRulePart_eq, roundVal_map_neg]
  rfl

/-- **`cot z` is correctly rounded.** -/
theorem cotPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    cotPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.cos (toComplex z) / Complex.sin (toComplex z)) := by
  rw [cotPrecRound_eq_liftC, liftC_finite (g := fun c => Complex.cos c / Complex.sin c) hz (cot_ofComplex h0)]

end

end Azurite.AzComplexBigExpFloat
