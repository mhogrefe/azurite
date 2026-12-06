/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.LogBaseP1
public import Azurite.AzBigExpFloat.Equiv.LogBase
public import Azurite.AzBigExpFloat.Equiv.Log2P1

@[expose] public section

/-!
# Equivalence: `log_b (1 + x)`

`logBaseP1PrecRound_eq_liftVal : logBaseP1PrecRound x b p mode = liftVal (fun a => Spec.logBase
b.toNat (a + 1)) x p mode` for `2 ≤ b`: `log_b (1 + x)` is correctly rounded in every mode, with
the exact comparison, and without fuel.
-/

namespace Azurite.AzBigExpFloat

/-- The specification of a bracket function for `log_b (1 + x)`: the conclusion of
`logBaseP1Approx_spec`. -/
def LogBaseP1ApproxFn (b : UInt64) (A : AzBigExpFloat → ℕ → Roundable × Roundable) : Prop :=
  ∀ {w : ℕ}, 64 ≤ w → ∀ {x : AzBigExpFloat} {xv : ℝ}, x.toVal = some (xv : EReal) → -1 < xv →
    2 ≤ b.toNat → Irrational (Real.log (1 + xv) / Real.log b.toNat) →
    ∃ lv hv : ℝ, Rounds (A x w).1 lv ∧ Rounds (A x w).2 hv ∧
      lv < Real.log (1 + xv) / Real.log b.toNat ∧ Real.log (1 + xv) / Real.log b.toNat < hv ∧
      hv - lv ≤ logBaseRatEps (⌊2 * |Real.log (1 + xv)|⌋₊ + 2)
        ((baseFloat b).exponent?.getD 0).toInt |Real.log (1 + xv)| w

/-- The finite case: both exact branches and both Ziv loops round `ln (1 + x) / ln b`. -/
theorem logBaseP1Finite_eq (b : UInt64) (A : AzBigExpFloat → ℕ → Roundable × Roundable)
    (hA : ∀ (p : ℕ) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {xv : ℝ},
      x.toVal = some (xv : EReal) → -1 < xv → 2 ≤ b.toNat →
      Irrational (Real.log (1 + xv) / Real.log b.toNat) → ∀ w₀ : ℕ, 0 < w₀ →
      ∃ f : ℕ, (roundingPossible (A x (w₀ * 2 ^ f)).1 (A x (w₀ * 2 ^ f)).2 p mode).isSome = true)
    (hspec : LogBaseP1ApproxFn b A)
    (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (hgt : -1 < finiteVal s e m) (hb : 2 ≤ b.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    logBaseP1Finite b A hA s e hv hgt hb p mode
      = roundVal p mode
          (some ((Real.log (1 + finiteVal s e m) / Real.log b.toNat : ℝ) : EReal)) := by
  have hpos : 0 < 1 + finiteVal s e m := by linarith
  have hw : NeZero (lnP1Start e p) := ⟨by have := lnP1Start_ge e p; omega⟩
  unfold logBaseP1Finite
  split
  · -- a power-of-two base
    next k hk =>
      have hbk : b.toNat = 2 ^ k := by
        have := (AzNat.checkedLogBase2_eq_some_iff _ k).mp hk
        rwa [AzNat.toNat_ofNat] at this
      split
      · next j hj =>
        rw [ofAzRatRound_eq_roundVal, AzRat.toRat_ofAzInts, toInt_toAzInt, AzNat.toNat_ofNat,
          onePlusPow2Exponent?_some (toVal_finite s e q m hv) _ hj, hbk, log_div_log_two_pow,
          logb_two_zpow]
        push_cast
        rfl
      · next hj =>
        have hirr := irrational_log_div_log_one_add_of_pow2 s e hv hgt b hb hk
          (w := lnP1Start e p) (by have := lnP1Start_ge e p; omega) hj
        split
        · next r hT =>
          have hk0 : k ≠ 0 := by
            rintro rfl
            rw [pow_zero] at hbk
            omega
          have := log2P1Pow2Fast?_eq (toVal_finite s e q m hv)
            (k := (AzNat.ofNat k).toAzInt)
            (by rw [toInt_toAzInt, AzNat.toNat_ofNat]; exact_mod_cast hk0) hT
          rw [toInt_toAzInt, AzNat.toNat_ofNat] at this
          rw [hbk, log_div_log_two_pow]
          exact_mod_cast this
        exact zivLoopCertified_eq_threshold p mode _
          (Real.log (1 + finiteVal s e m) / Real.log b.toNat) _ (by have := lnP1Start_ge e p; omega)
          (fun w hw => by
            obtain ⟨lv, hv', hl, hh, hlo, hhi, -⟩ :=
              hspec (w := w) (by have := lnP1Start_ge e p; omega)
                (toVal_finite s e q m hv) hgt hb hirr
            exact ⟨lv, hv', hl, hh, hlo.le, hhi.le, fun h => absurd h hlo.ne⟩) _
  · next hk =>
    split
    · next r hx =>
      obtain ⟨v, hvv, -, hval⟩ :=
        logBaseP1Exact?_some _ _ (by rw [AzNat.toNat_ofNat]; exact hb) r hx
      rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hvv
      rw [ofAzRatRound_eq_roundVal, ← hval, hvv, AzNat.toNat_ofNat]
    · next hx =>
      have hirr := AzNat.toNat_ofNat b.toNat ▸
        irrational_of_logBaseP1Exact?_none s e hv (AzNat.ofNat b.toNat)
          (by rw [AzNat.toNat_ofNat]; exact hb) (by rw [AzNat.toNat_ofNat]; exact b.toBitVec.isLt)
          ((AzNat.checkedLogBase2_eq_none_iff _).mp hk) hgt hx
      exact zivLoopCertified_eq_threshold p mode _
        (Real.log (1 + finiteVal s e m) / Real.log b.toNat) _ (by have := lnP1Start_ge e p; omega)
        (fun w hw => by
          obtain ⟨lv, hv', hl, hh, hlo, hhi, -⟩ :=
            hspec (w := w) (by have := lnP1Start_ge e p; omega)
              (toVal_finite s e q m hv) hgt hb hirr
          exact ⟨lv, hv', hl, hh, hlo.le, hhi.le, fun h => absurd h hlo.ne⟩) _

/-- `logBaseP1PrecRoundCore b A hA` is correctly rounded for every bracket function `A` with the
conclusion of `logBaseP1Approx_spec`. -/
theorem logBaseP1PrecRoundCore_eq_liftVal (b : UInt64) (A : AzBigExpFloat → ℕ → Roundable × Roundable)
    (hA) (hspec : LogBaseP1ApproxFn b A) (x : AzBigExpFloat) (hb : 2 ≤ b.toNat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    logBaseP1PrecRoundCore b A hA x p mode
      = liftVal (fun a => Spec.logBase b.toNat (a + 1)) x p mode := by
  unfold logBaseP1PrecRoundCore liftVal
  rw [dite_eq_right (not_lt.mpr hb)]
  cases x with
  | nan => rfl
  | infinity s =>
    cases s
    · simp only [toVal_infinity, Bool.false_eq_true, ↓reduceIte, Option.bind_some, EReal.bot_add,
        Spec.logBase_bot, roundVal_none]
    · simp only [toVal_infinity, ↓reduceIte, Option.bind_some]
      rw [← EReal.coe_one, EReal.top_add_coe, Spec.logBase_top _ hb, roundVal_top]
  | zero =>
    simp only [toVal_zero, Option.bind_some]
    rw [zero_add, ← EReal.coe_one, Spec.logBase_coe _ hb _ one_pos, Real.log_one, zero_div,
      EReal.coe_zero, roundVal_zero]
  | finite s e q m hv =>
    cases s with
    | true =>
      have hpos := finiteVal_true_pos e hv
      simp only [toVal_finite, Option.bind_some]
      split_ifs with hp
      · exact absurd hp (NeZero.ne p)
      rw [← EReal.coe_one, ← EReal.coe_add, Spec.logBase_coe _ hb _ (by linarith),
        add_comm (finiteVal true e m) 1]
      exact logBaseP1Finite_eq b A hA hspec true e hv _ hb p mode
    | false =>
      simp only [toVal_finite, Option.bind_some]
      split_ifs with hneg heq hp
      · obtain ⟨v, hx, h1⟩ := (eqIEEE_iff _ _).mp heq
        rw [toVal_finite] at hx
        rw [toVal_neg_one, ← hx, Option.some.injEq, EReal.coe_eq_coe_iff] at h1
        rw [← h1, ← EReal.coe_one, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
          Spec.logBase_zero _ hb, roundVal_bot]
      · have hle := finiteVal_false_le_neg_one e hv hneg
        have hne : finiteVal false e m ≠ -1 := fun h => heq ((eqIEEE_iff _ _).mpr
          ⟨((-1 : ℝ) : EReal), by rw [toVal_finite, h], toVal_neg_one⟩)
        have hlt : finiteVal false e m + 1 < 0 := by
          rcases lt_or_eq_of_le hle with h | h
          · linarith
          · exact absurd h hne
        rw [← EReal.coe_one, ← EReal.coe_add, Spec.logBase_coe_neg _ _ hlt, roundVal_none]
      · exact absurd hp (NeZero.ne p)
      · have hgt := finiteVal_false_gt_neg_one e hv hneg
        rw [← EReal.coe_one, ← EReal.coe_add, Spec.logBase_coe _ hb _ (by linarith),
          add_comm (finiteVal false e m) 1]
        exact logBaseP1Finite_eq b A hA hspec false e hv hgt hb p mode

/-- **`log_b (1 + x)` is correctly rounded.** -/
theorem logBaseP1PrecRound_eq_liftVal (x : AzBigExpFloat) (b : UInt64) (hb : 2 ≤ b.toNat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    logBaseP1PrecRound x b p mode
      = liftVal (fun a => Spec.logBase b.toNat (a + 1)) x p mode :=
  logBaseP1PrecRoundCore_eq_liftVal b _ _
    (fun hw _ _ hx hx1 hb hirr => logBaseP1Approx_spec hw hx hx1 b hb hirr) x hb p mode

/-- **`log_b (1 + x)` with precomputed constants is correctly rounded.** -/
theorem logBaseP1PrecRoundWith_eq_liftVal (cb : LogBaseConsts) (x : AzBigExpFloat)
    (hb : 2 ≤ cb.base.toNat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    logBaseP1PrecRoundWith cb x p mode
      = liftVal (fun a => Spec.logBase cb.base.toNat (a + 1)) x p mode :=
  logBaseP1PrecRoundCore_eq_liftVal cb.base _ _
    (fun hw _ _ hx hx1 hb hirr => logBaseP1ApproxWith_spec cb hw hx hx1 hb hirr) x hb p mode

theorem logBaseP1PrecRoundWith_eq_logBaseP1PrecRound (cb : LogBaseConsts) (x : AzBigExpFloat) (p : ℕ)
    (mode : RoundingMode) :
    logBaseP1PrecRoundWith cb x p mode = logBaseP1PrecRound x cb.base p mode := by
  by_cases hb : cb.base.toNat < 2
  · simp [logBaseP1PrecRoundWith, logBaseP1PrecRound, logBaseP1PrecRoundCore, hb]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    cases x with
    | finite s e q m hv =>
      cases s <;> simp [logBaseP1PrecRoundWith, logBaseP1PrecRound, logBaseP1PrecRoundCore, hb]
    | _ => rfl
  · have : NeZero p := ⟨hp.ne'⟩
    rw [logBaseP1PrecRoundWith_eq_liftVal cb x (not_lt.mp hb),
      logBaseP1PrecRound_eq_liftVal x cb.base (not_lt.mp hb)]

theorem logBaseP1With_eq_logBaseP1 (cb : LogBaseConsts) (x : AzBigExpFloat) :
    logBaseP1With cb x = logBaseP1 x cb.base := by
  unfold logBaseP1With logBaseP1
  rw [logBaseP1PrecRoundWith_eq_logBaseP1PrecRound]

end Azurite.AzBigExpFloat
