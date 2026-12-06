/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Agm
public import Azurite.AzBigExpFloat.Equiv.ZivSpec

@[expose] public section

/-!
# Equivalence: the arithmetic–geometric mean

**`agmPrecRound_eq_liftVal₂`**: `agmPrecRound x y p mode` is `liftVal₂ Spec.agmCore x y p mode`, the
correctly rounded value of the extended-real specification `Spec.agmCore`
(`Equiv/AgmBracket.lean`), unconditionally; likewise **`agmRatPrecRound_eq_liftVal₀`** for two
rationals and **`agmFloatRatPrecRound_eq_roundVal`** for a float and a rational.

The special values are checked case by case.  On distinct positive finite arguments the value
is irrational (`irrational_AGM_of_isDyadic`, from `Azurite.Schneider.irrational_AGM`), hence no
rounding boundary, and the backed Ziv loop on the enclosing brackets (`agmApprox_spec`) gives
the correctly rounded value (`zivLoopBacked_eq`).
-/

namespace Azurite.AzBigExpFloat

open Azurite.BZ
open RoundingTarget

/-! ### Rationals -/

/-- **`agmRatCorePrecRound` is the correctly rounded AGM of two rationals.** -/
theorem agmRatCorePrecRound_eq_liftVal₀ (q₁ q₂ : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmRatCorePrecRound q₁ q₂ p mode
      = liftVal₀ (Spec.agmCore (AzRat.toRat q₁ : ℝ) (AzRat.toRat q₂ : ℝ)) p mode := by
  unfold agmRatCorePrecRound liftVal₀
  split_ifs with h1 h2 h3 hp
  · rcases h1 with h | h
    · rw [Spec.agm_of_neg_left (EReal.coe_neg'.mpr ((azRat_lt_zero_iff q₁).mp h))]; rfl
    · rw [Spec.agm_of_neg_right _ (EReal.coe_neg'.mpr ((azRat_lt_zero_iff q₂).mp h))]; rfl
  · obtain ⟨hq₁, hq₂⟩ := not_or.mp h1
    rw [azRat_lt_zero_iff, not_lt] at hq₁ hq₂
    rcases h2 with h | h
    · rw [(azRat_eq_zero_iff q₁).mp h, EReal.coe_zero,
        Spec.agm_zero_of_nonneg_ne_top (EReal.coe_nonneg.mpr hq₂) (EReal.coe_ne_top _),
        roundVal_zero]
    · rw [(azRat_eq_zero_iff q₂).mp h, EReal.coe_zero,
        Spec.agm_of_nonneg_ne_top_zero (EReal.coe_nonneg.mpr hq₁) (EReal.coe_ne_top _),
        roundVal_zero]
  · obtain ⟨hq₁, -⟩ := not_or.mp h1
    obtain ⟨hz₁, -⟩ := not_or.mp h2
    rw [azRat_lt_zero_iff, not_lt] at hq₁
    have hz₁' : (AzRat.toRat q₁ : ℝ) ≠ 0 := fun h => hz₁ ((azRat_eq_zero_iff q₁).mpr h)
    have ha : 0 < (AzRat.toRat q₁ : ℝ) := lt_of_le_of_ne hq₁ (Ne.symm hz₁')
    rw [← h3, Spec.agm_coe_coe ha ha, AGM_self ha.le, ofAzRatRound_eq_roundVal]
  · exact absurd hp (NeZero.ne p)
  · obtain ⟨ha, hb, hab⟩ := agmRat_vals h1 h2 h3
    have hirr := irrational_AGM_of_isDyadic ⟨_, rfl⟩ ⟨_, rfl⟩ ha hb hab
    rw [Spec.agm_coe_coe ha hb]
    exact zivLoopBacked_eq p mode _ (not_mem_floatSet_of_irrational p hirr) 1
      (fun w hw => Or.inl (by
        have : NeZero w := ⟨by omega⟩
        obtain ⟨lv, hv, l1, l2, l3, l4, -⟩ := agmRatApprox_spec ha hb hab w
        exact ⟨lv, hv, l1, l2, l3, l4⟩))
      _ _ (by unfold zivGuardBits; omega) (by unfold zivGuardBits; omega) _

/-! ### A float and a rational -/

/-- **`agmFloatRatCorePrecRound` is the correctly rounded `AGM(x, q)`.** -/
theorem agmFloatRatCorePrecRound_eq_roundVal (x : AzBigExpFloat) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    agmFloatRatCorePrecRound x q p mode
      = roundVal p mode (x.toVal.bind fun a => Spec.agmCore a (AzRat.toRat q : ℝ)) := by
  have hq0 : ((AzRat.toRat q : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hp := NeZero.ne p
  cases x with
  | nan => simp [agmFloatRatCorePrecRound, isNaN]
  | infinity s =>
    cases s with
    | false =>
      simp [agmFloatRatCorePrecRound, isNaN, isNegative, Spec.agm_of_neg_left EReal.bot_lt_zero]
    | true =>
      by_cases hneg : q < 0
      · have h := EReal.coe_neg'.mpr ((azRat_lt_zero_iff q).mp hneg)
        simp [agmFloatRatCorePrecRound, isNaN, isNegative, hneg, Spec.agm_of_neg_right _ h]
      · by_cases hz : q = 0
        · subst hz
          simp [agmFloatRatCorePrecRound, isNaN, isNegative, isInfinite, Spec.agm_top_zero]
        · have hpos : (0 : EReal) < ((AzRat.toRat q : ℝ) : EReal) := by
            rw [azRat_lt_zero_iff, not_lt] at hneg
            rw [azRat_eq_zero_iff] at hz
            exact EReal.coe_pos.mpr (lt_of_le_of_ne hneg (Ne.symm hz))
          simp [agmFloatRatCorePrecRound, isNaN, isNegative, isZero, isInfinite, hneg, hz,
            Spec.agm_top_of_pos hpos]
  | zero =>
    by_cases hneg : q < 0
    · have h := EReal.coe_neg'.mpr ((azRat_lt_zero_iff q).mp hneg)
      simp [agmFloatRatCorePrecRound, isNaN, isNegative, hneg, Spec.agm_of_neg_right _ h]
    · have hq : (0 : EReal) ≤ ((AzRat.toRat q : ℝ) : EReal) := by
        rw [azRat_lt_zero_iff, not_lt] at hneg
        exact EReal.coe_nonneg.mpr hneg
      by_cases hz : q = 0
      · subst hz
        simp [agmFloatRatCorePrecRound, isNaN, isNegative, isInfinite,
          Spec.agm_zero_of_nonneg_ne_top le_rfl EReal.zero_ne_top]
      · simp [agmFloatRatCorePrecRound, isNaN, isNegative, isZero, hneg, hz,
          Spec.agm_zero_of_nonneg_ne_top hq hq0]
  | finite s e q' m hv =>
    cases s with
    | false =>
      simp [agmFloatRatCorePrecRound, isNaN, isNegative,
        Spec.agm_of_neg_left (finiteVal_false_neg_ereal e hv)]
    | true =>
      have hx : (finite true e q' m hv).toVal = some ((finiteVal true e m : ℝ) : EReal) := rfl
      have ha := finiteVal_true_pos e hv
      by_cases hneg : q < 0
      · have h := EReal.coe_neg'.mpr ((azRat_lt_zero_iff q).mp hneg)
        simp [agmFloatRatCorePrecRound, isNaN, isNegative, hneg, Spec.agm_of_neg_right _ h]
      · have hq : 0 ≤ (AzRat.toRat q : ℝ) := by rwa [azRat_lt_zero_iff, not_lt] at hneg
        by_cases hz : q = 0
        · subst hz
          simp [agmFloatRatCorePrecRound, isNaN, isNegative, isInfinite,
            Spec.agm_of_nonneg_ne_top_zero (finiteVal_true_pos_ereal e hv).le (EReal.coe_ne_top _)]
        · have hb : 0 < (AzRat.toRat q : ℝ) := by
            rw [azRat_eq_zero_iff] at hz
            exact lt_of_le_of_ne hq (Ne.symm hz)
          rw [hx, Option.bind_some, Spec.agm_coe_coe ha hb]
          have n1 : ¬ (finite true e q' m hv).isNaN = true := by simp [isNaN]
          have n2 : ¬ ((finite true e q' m hv).isNegative = true ∨ q < 0) := by
            simp [isNegative, hneg]
          have n4 : ¬ (finite true e q' m hv).isZero = true := by simp [isZero]
          have n5 : ¬ (finite true e q' m hv).isInfinite = true := by simp [isInfinite]
          unfold agmFloatRatCorePrecRound
          simp only [dite_eq_right n1, dite_eq_right n2, dite_eq_right hz, dite_eq_right n4,
            dite_eq_right n5, dite_eq_right hp]
          split_ifs with heq
          · have hab := (subRat_isZero_iff hx q).mp heq
            rw [← hab, AGM_self ha.le]
            exact setPrecRound_eq_roundVal hx p mode
          · have hab : finiteVal true e m ≠ AzRat.toRat q := fun h =>
              heq ((subRat_isZero_iff hx q).mpr h)
            have hirr := irrational_AGM_of_isDyadic (exists_rat_of_toVal hx) ⟨_, rfl⟩ ha hb hab
            exact zivLoopBacked_eq p mode _ (not_mem_floatSet_of_irrational p hirr) 1
              (fun w hw => Or.inl (by
                have : NeZero w := ⟨by omega⟩
                obtain ⟨lv, hv', l1, l2, l3, l4, -⟩ := agmFloatRatApprox_spec hx ha hb hab w
                exact ⟨lv, hv', l1, l2, l3, l4⟩))
              _ _ (by unfold zivGuardBits; omega) (by unfold zivGuardBits; omega) _

/-! ### Floats -/

/-- **`agmCorePrecRound` is the correctly rounded AGM.** -/
theorem agmCorePrecRound_eq_liftVal₂ (x y : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    agmCorePrecRound x y p mode = liftVal₂ Spec.agmCore x y p mode := by
  have hp := NeZero.ne p
  cases x with
  | nan => simp [agmCorePrecRound, isNaN, liftVal₂]
  | infinity s =>
    cases y with
    | nan => simp [agmCorePrecRound, isNaN, liftVal₂]
    | infinity t =>
      cases s <;> cases t <;>
        simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
          Spec.agm_top_of_pos, Spec.agm_of_neg_left, Spec.agm_of_neg_right, EReal.bot_lt_zero,
          EReal.zero_lt_top]
    | zero =>
      cases s <;> simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
        Spec.agm_top_zero, Spec.agm_of_neg_left, EReal.bot_lt_zero]
    | finite t e q m hv =>
      cases s <;> cases t <;>
        simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
          Spec.agm_top_of_pos (finiteVal_true_pos_ereal e hv), Spec.agm_of_neg_left,
          Spec.agm_of_neg_right, EReal.bot_lt_zero, finiteVal_false_neg_ereal e hv]
  | zero =>
    cases y with
    | nan => simp [agmCorePrecRound, isNaN, liftVal₂]
    | infinity t =>
      cases t <;> simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
        Spec.agm_zero_top, Spec.agm_of_neg_right, EReal.bot_lt_zero]
    | zero =>
      simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
        Spec.agm_zero_of_nonneg_ne_top le_rfl EReal.zero_ne_top]
    | finite t e q m hv =>
      cases t <;> simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
        Spec.agm_of_neg_right, finiteVal_false_neg_ereal e hv,
        Spec.agm_zero_of_nonneg_ne_top (finiteVal_true_pos_ereal e hv).le (EReal.coe_ne_top _)]
  | finite s e q m hv =>
    cases y with
    | nan => simp [agmCorePrecRound, isNaN, liftVal₂]
    | infinity t =>
      cases s <;> cases t <;>
        simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
          Spec.agm_of_pos_top (finiteVal_true_pos_ereal e hv), Spec.agm_of_neg_left,
          Spec.agm_of_neg_right, EReal.bot_lt_zero, finiteVal_false_neg_ereal e hv]
    | zero =>
      cases s <;> simp [agmCorePrecRound, isNaN, isNegative, isZero, isInfinite, liftVal₂,
        Spec.agm_of_neg_left, finiteVal_false_neg_ereal e hv,
        Spec.agm_of_nonneg_ne_top_zero (finiteVal_true_pos_ereal e hv).le (EReal.coe_ne_top _)]
    | finite t e' q' m' hv' =>
      cases s with
      | false =>
        simp [agmCorePrecRound, isNaN, isNegative, liftVal₂, Spec.agm_of_neg_left,
          finiteVal_false_neg_ereal e hv]
      | true =>
        cases t with
        | false =>
          simp [agmCorePrecRound, isNaN, isNegative, liftVal₂, Spec.agm_of_neg_right,
            finiteVal_false_neg_ereal e' hv']
        | true =>
          have hx : (finite true e q m hv).toVal
              = some ((finiteVal true e m : ℝ) : EReal) := rfl
          have hy : (finite true e' q' m' hv').toVal
              = some ((finiteVal true e' m' : ℝ) : EReal) := rfl
          have ha := finiteVal_true_pos e hv
          have hb := finiteVal_true_pos e' hv'
          rw [liftVal₂, hx, hy, Option.bind_some, Option.bind_some, Spec.agm_coe_coe ha hb]
          have n1 : ¬ ((finite true e q m hv).isNaN || (finite true e' q' m' hv').isNaN)
              = true := by simp [isNaN]
          have n2 : ¬ ((finite true e q m hv).isNegative
              || (finite true e' q' m' hv').isNegative) = true := by simp [isNegative]
          have n3 : ¬ ((finite true e q m hv).isZero || (finite true e' q' m' hv').isZero)
              = true := by simp [isZero]
          have n4 : ¬ ((finite true e q m hv).isInfinite
              || (finite true e' q' m' hv').isInfinite) = true := by simp [isInfinite]
          unfold agmCorePrecRound
          simp only [dite_eq_right n1, dite_eq_right n2, dite_eq_right n3, dite_eq_right n4,
            dite_eq_right hp]
          split_ifs with heq
          · obtain ⟨v, hXv, hYv⟩ := (eqIEEE_iff _ _).mp heq
            rw [hx] at hXv
            rw [hy] at hYv
            have hab : finiteVal true e' m' = finiteVal true e m :=
              EReal.coe_eq_coe_iff.mp (Option.some_injective _ (hYv.trans hXv.symm))
            rw [hab, AGM_self ha.le]
            exact setPrecRound_eq_roundVal hx p mode
          · have hab : finiteVal true e m ≠ finiteVal true e' m' := fun h =>
              heq ((eqIEEE_iff _ _).mpr ⟨_, hx, by rw [hy, h]⟩)
            have hirr := irrational_AGM_of_isDyadic (exists_rat_of_toVal hx)
              (exists_rat_of_toVal hy) ha hb hab
            exact zivLoopBacked_eq p mode _ (not_mem_floatSet_of_irrational p hirr) 1
              (fun w hw => Or.inl (by
                have : NeZero w := ⟨by omega⟩
                obtain ⟨lv, hv'', l1, l2, l3, l4, -⟩ := agmApprox_spec hx hy ha hb hab w
                exact ⟨lv, hv'', l1, l2, l3, l4⟩))
              _ _ (by unfold zivGuardBits; omega) (by unfold zivGuardBits; omega) _


/-! ### Malachite's rule for a zero argument -/

namespace Spec

/-- Malachite's (MPFR's) AGM: `0` when an argument is zero and both are finite, even if the other
is negative; `agmCore` otherwise. -/
noncomputable def agm (a b : EReal) : Option EReal :=
  if (a = 0 ∨ b = 0) ∧ a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥ then some 0 else agmCore a b

theorem agm_coe_of_zero {a b : ℝ} (h : a = 0 ∨ b = 0) : agm (a : EReal) (b : EReal) = some 0 := by
  unfold agm
  rw [ite_eq_left ⟨by rcases h with h | h <;> simp [h], EReal.coe_ne_top _, EReal.coe_ne_bot _,
    EReal.coe_ne_top _, EReal.coe_ne_bot _⟩]

theorem agm_eq_core {a b : EReal}
    (h : ¬ ((a = 0 ∨ b = 0) ∧ a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥)) : agm a b = agmCore a b := by
  unfold agm
  rw [ite_eq_right h]

end Spec

/-- A finite float has a real value, zero exactly when the float is. -/
theorem exists_toVal_isZero_of_isFinite {x : AzBigExpFloat} (h : x.isFinite = true) :
    ∃ r : ℝ, x.toVal = some (r : EReal) ∧ (x.isZero = true ↔ r = 0) := by
  cases x with
  | nan => simp [isFinite] at h
  | infinity s => simp [isFinite] at h
  | zero => exact ⟨0, by simp [toVal], by simp [isZero]⟩
  | finite s e q m hv => exact ⟨finiteVal s e m, rfl, by simp [isZero, finiteVal_ne_zero s e hv]⟩

/-- A float that is not finite is `NaN` or infinite. -/
theorem toVal_of_isFinite_false {x : AzBigExpFloat} (h : x.isFinite = false) :
    x.toVal = none ∨ x.toVal = some ⊤ ∨ x.toVal = some ⊥ := by
  cases x with
  | nan => exact Or.inl rfl
  | infinity s => cases s <;> simp [toVal]
  | zero => simp [isFinite] at h
  | finite s e q m hv => simp [isFinite] at h

/-- **`agmRatPrecRound` is the correctly rounded AGM of two rationals**, with Malachite's rule
for a zero argument. -/
theorem agmRatPrecRound_eq_liftVal₀ (q₁ q₂ : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmRatPrecRound q₁ q₂ p mode
      = liftVal₀ (Spec.agm (AzRat.toRat q₁ : ℝ) (AzRat.toRat q₂ : ℝ)) p mode := by
  unfold agmRatPrecRound
  by_cases h : q₁ = 0 ∨ q₂ = 0
  · rw [ite_eq_left h, liftVal₀, Spec.agm_coe_of_zero, roundVal_zero]
    rcases h with h | h
    · exact Or.inl ((azRat_eq_zero_iff q₁).mp h)
    · exact Or.inr ((azRat_eq_zero_iff q₂).mp h)
  · rw [ite_eq_right h, agmRatCorePrecRound_eq_liftVal₀, Spec.agm_eq_core]
    rintro ⟨h' | h', -⟩
    · exact h (Or.inl ((azRat_eq_zero_iff q₁).mpr (EReal.coe_eq_zero.mp h')))
    · exact h (Or.inr ((azRat_eq_zero_iff q₂).mpr (EReal.coe_eq_zero.mp h')))

/-- **`agmFloatRatPrecRound` is the correctly rounded `AGM(x, q)`**, with Malachite's rule for a
zero argument. -/
theorem agmFloatRatPrecRound_eq_roundVal (x : AzBigExpFloat) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    agmFloatRatPrecRound x q p mode
      = roundVal p mode (x.toVal.bind fun a => Spec.agm a (AzRat.toRat q : ℝ)) := by
  unfold agmFloatRatPrecRound
  by_cases h : (x.isFinite && (x.isZero || decide (q = 0))) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨r, hr, hz⟩ := exists_toVal_isZero_of_isFinite h.1
    rw [hr, Option.bind_some, Spec.agm_coe_of_zero, roundVal_zero]
    rcases h.2 with h' | h'
    · exact Or.inl (hz.mp h')
    · exact Or.inr ((azRat_eq_zero_iff q).mp h')
  · rw [ite_eq_right h, agmFloatRatCorePrecRound_eq_roundVal]
    congr 1
    cases hf : x.isFinite with
    | false =>
      rcases toVal_of_isFinite_false hf with h' | h' | h' <;> rw [h'] <;> try rfl
      · simp only [Option.bind_some]
        rw [Spec.agm_eq_core (fun hc => hc.2.1 rfl)]
      · simp only [Option.bind_some]
        rw [Spec.agm_eq_core (fun hc => hc.2.2.1 rfl)]
    | true =>
      obtain ⟨r, hr, hz⟩ := exists_toVal_isZero_of_isFinite hf
      rw [hr, Option.bind_some, Option.bind_some, Spec.agm_eq_core]
      rintro ⟨h' | h', -⟩
      · exact h (by simp [hf, hz.mpr (EReal.coe_eq_zero.mp h')])
      · exact h (by simp [hf, (azRat_eq_zero_iff q).mpr (EReal.coe_eq_zero.mp h')])

/-- **`agmPrecRound` is the correctly rounded AGM**, with Malachite's rule for a zero
argument. -/
theorem agmPrecRound_eq_liftVal₂ (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    agmPrecRound x y p mode = liftVal₂ Spec.agm x y p mode := by
  unfold agmPrecRound
  by_cases h : ((x.isZero || y.isZero) && x.isFinite && y.isFinite) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hzz, hxf⟩, hyf⟩ := h
    obtain ⟨r, hr, hzr⟩ := exists_toVal_isZero_of_isFinite hxf
    obtain ⟨t, ht, hzt⟩ := exists_toVal_isZero_of_isFinite hyf
    rw [liftVal₂, hr, ht, Option.bind_some, Option.bind_some, Spec.agm_coe_of_zero, roundVal_zero]
    rcases hzz with h' | h'
    · exact Or.inl (hzr.mp h')
    · exact Or.inr (hzt.mp h')
  · rw [ite_eq_right h, agmCorePrecRound_eq_liftVal₂]
    unfold liftVal₂
    congr 1
    have key : ∀ a b : EReal, x.toVal = some a → y.toVal = some b →
        Spec.agm a b = Spec.agmCore a b := by
      intro a b ha hb
      apply Spec.agm_eq_core
      rintro ⟨hab, hat, hab', hbt, hbb⟩
      cases hxf : x.isFinite with
      | false =>
        rcases toVal_of_isFinite_false hxf with h' | h' | h' <;> rw [h'] at ha <;> cases ha
        · exact hat rfl
        · exact hab' rfl
      | true =>
      cases hyf : y.isFinite with
      | false =>
        rcases toVal_of_isFinite_false hyf with h' | h' | h' <;> rw [h'] at hb <;> cases hb
        · exact hbt rfl
        · exact hbb rfl
      | true =>
        obtain ⟨r, hr, hzr⟩ := exists_toVal_isZero_of_isFinite hxf
        obtain ⟨t, ht, hzt⟩ := exists_toVal_isZero_of_isFinite hyf
        rw [hr] at ha; rw [ht] at hb
        cases ha; cases hb
        apply h
        rcases hab with h' | h'
        · simp [hxf, hyf, hzr.mpr (EReal.coe_eq_zero.mp h')]
        · simp [hxf, hyf, hzt.mpr (EReal.coe_eq_zero.mp h')]
    cases ha : x.toVal with
    | none => rfl
    | some a =>
      cases hb : y.toVal with
      | none => rfl
      | some b => simp only [Option.bind_some, key a b ha hb]

end Azurite.AzBigExpFloat
