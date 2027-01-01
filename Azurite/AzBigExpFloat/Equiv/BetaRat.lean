/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.BetaRat
public import Azurite.AzBigExpFloat.Equiv.Beta
public import Azurite.AzBigExpFloat.Equiv.BetaRatCertificate
public import Azurite.AzBigExpFloat.Equiv.GammaRat
public import Azurite.AzBigExpFloat.Equiv.PowRat
public import Azurite.AzBigExpFloat.Equiv.NanIf

@[expose] public section

/-!
# Equivalence: the Beta function of two rationals

`betaRatLimPrecRound_eq_or`: `betaRatLimPrecRound a b p mode` is the correct rounding of
`Spec.beta a b` (`Equiv/Beta.lean`), or `(nan, .eq)` when the fuel of the Ziv loop runs out.
The steps: `lnGammaRatEncl_isEncl`, `gammaRatFrac_spec`, `betaRatPole_iff`,
`sum_nonpos_int_iff`, `betaRatIntQuot_eq`.
-/

namespace Azurite.AzBigExpFloat

open Real

/-- **The exact path answers with the rounding of `B(a, b)`**, for a positive integer `b`. -/
theorem betaRatIntQuot_eq_of_int {a b : AzRat} (ha0 : a.num ≠ 0) (hnp : betaRatPole a ≠ true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) (hd : b.den = 1) (hs : b.sign = true) (hb0 : b.num ≠ 0) :
    betaRatIntQuot a b p mode = roundVal p mode (some ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ)
      * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)) := by
  unfold betaRatIntQuot
  have hbv : ((AzRat.toRat b : ℚ) : ℝ) = (b.num.toNat : ℕ) := by
    rw [coe_toRat_eq_mkNorm_of_den_one b hd, AzNat.toInt_mkNorm, hs]
    simp
  have hn1 : 1 ≤ b.num.toNat :=
    Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hb0 (AzNat.toNat_injective (by rw [h0, AzNat.toNat_zero]))
  have hden : (0 : ℝ) < a.den.toNat := den_pos_real a
  have hN : ((AzInt.mkNorm a.sign a.num).toInt : ℝ) / ((a.den.toAzInt).toInt : ℝ)
      = ((AzRat.toRat a : ℚ) : ℝ) := by
    rw [coe_toRat_eq_sign_mul, AzNat.toInt_mkNorm, AzRat.toInt_toAzInt']
    cases a.sign <;> simp [neg_div]
  have hx0 : ((AzRat.toRat a : ℚ) : ℝ) ≠ 0 := fun h' =>
    ha0 ((AzRat.toRat_eq_zero_iff a).mp (by exact_mod_cast h'))
  rw [hbv]
  exact betaIntQuot_eq (by rw [AzRat.toInt_toAzInt']; exact_mod_cast hden) hN
    (ne_neg_nat_of_not_pole hx0 (fun hp => hnp ((betaRatPole_iff a).mpr hp))) hn1 p mode

theorem betaRatIntQuot_eq {a b : AzRat} (ha0 : a.num ≠ 0) (hnp : betaRatPole a ≠ true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) (h : betaRatIsSmallInt a b p = true) :
    betaRatIntQuot a b p mode = roundVal p mode (some ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ)
      * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)) := by
  unfold betaRatIsSmallInt at h
  rw [decide_eq_true_eq] at h
  exact betaRatIntQuot_eq_of_int ha0 hnp p mode h.1 h.2.1 h.2.2.1

theorem betaRatLongInt?_eq {a b : AzRat} (ha0 : a.num ≠ 0) (hnp : betaRatPole a ≠ true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) {r : AzBigExpFloat × Ordering} (h : betaRatLongInt? a b p mode = some r) :
    r = roundVal p mode (some ((Real.Gamma ((AzRat.toRat a : ℚ) : ℝ)
      * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
      / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) : ℝ) : EReal)) := by
  unfold betaRatLongInt? at h
  split at h
  · rename_i hc
    rw [Option.some.injEq] at h
    rw [← h]; exact betaRatIntQuot_eq_of_int ha0 hnp p mode hc.1 hc.2.1 hc.2.2.1
  · cases h

/-- The bracket of `B(a, b)` for rationals is valid, or rejected. -/
theorem betaRatApprox_valid_or_none (a b : AzRat) {w : ℕ} (hw : 64 ≤ w) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    (∃ lv hv : ℝ, Rounds (betaRatApprox a b (a + b) w).1 lv ∧
        Rounds (betaRatApprox a b (a + b) w).2 hv ∧
        lv ≤ Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
          / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) ∧
        Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
          / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) ≤ hv ∧
        (lv = Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
            / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)) →
          hv = Real.Gamma ((AzRat.toRat a : ℚ) : ℝ) * Real.Gamma ((AzRat.toRat b : ℚ) : ℝ)
            / Real.Gamma (((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ)))) ∨
      roundingPossible (betaRatApprox a b (a + b) w).1 (betaRatApprox a b (a + b) w).2 p mode
        = none := by
  have hsum : ((AzRat.toRat (a + b) : ℚ) : ℝ)
      = ((AzRat.toRat a : ℚ) : ℝ) + ((AzRat.toRat b : ℚ) : ℝ) := by
    rw [AzRat.toRat_add]; push_cast; rfl
  refine gammaApproxOf_valid_or_none (fun _ _ hc => ?_) w p mode
  have := betaEnclOf_spec (fun V _ => lnGammaRatEncl_isEncl a V)
    (fun V _ => lnGammaRatEncl_isEncl b V) (fun V _ => lnGammaRatEncl_isEncl (a + b) V)
    (fun W σ k E _ hF => gammaRatFrac_spec a hF) (fun W σ k E _ hF => gammaRatFrac_spec b hF)
    (fun W σ k E _ hF => gammaRatFrac_spec (a + b) hF) hw hc
  rwa [hsum] at this

/-- **`B` of two rationals is correctly rounded at every argument**, at every fuel. -/
theorem betaRatLimPrecRoundFuel_eq (fuel : ℕ) (a b : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaRatLimPrecRoundFuel fuel a b p mode = roundVal p mode (Spec.beta
        (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)) := by
  have hp := NeZero.ne p
  set av := ((AzRat.toRat a : ℚ) : ℝ) with hav
  set bv := ((AzRat.toRat b : ℚ) : ℝ) with hbv
  unfold betaRatLimPrecRoundFuel
  by_cases hpole' : (betaRatPole a || betaRatPole b) = true
  · rw [dite_eq_left hpole']
    rw [Bool.or_eq_true, betaRatPole_iff, betaRatPole_iff] at hpole'
    rw [Spec.beta_coe_of_pole hpole', roundVal_none]
  rw [dite_eq_right hpole']
  have hpa : betaRatPole a ≠ true := fun h => hpole' (by rw [h, Bool.true_or])
  have hpb : betaRatPole b ≠ true := fun h => hpole' (by rw [h, Bool.or_true])
  have hpole := hpole'
  rw [Bool.or_eq_true, betaRatPole_iff, betaRatPole_iff] at hpole
  by_cases hzero' : a.num = 0 ∨ b.num = 0
  · rw [dite_eq_left hzero']
    rw [num_eq_zero_iff_coe a, num_eq_zero_iff_coe b] at hzero'
    rw [Spec.beta_coe_of_zero hpole hzero', roundVal_top]
  rw [dite_eq_right hzero', dite_eq_right hp]
  have ha0 : a.num ≠ 0 := fun h => hzero' (Or.inl h)
  have hb0 : b.num ≠ 0 := fun h => hzero' (Or.inr h)
  have hzero := hzero'
  rw [num_eq_zero_iff_coe a, num_eq_zero_iff_coe b] at hzero
  rw [Spec.beta_coe hpole hzero]
  by_cases h1 : betaRatIsSmallInt a b p = true
  · rw [dite_eq_left h1]
    exact betaRatIntQuot_eq ha0 hpa p mode h1
  rw [dite_eq_right h1]
  by_cases h2 : betaRatIsSmallInt b a p = true
  · rw [dite_eq_left h2, betaRatIntQuot_eq hb0 hpb p mode h2, mul_comm (Real.Gamma _), add_comm]
  rw [dite_eq_right h2]
  have hsum : ((AzRat.toRat (a + b) : ℚ) : ℝ) = av + bv := by
    rw [AzRat.toRat_add]; push_cast; rfl
  by_cases hs : (a + b).den = 1 ∧ ((a + b).num = 0 ∨ (a + b).sign = false)
  · rw [dite_eq_left hs]
    obtain ⟨hle, k, hk⟩ := (nonpos_int_iff (a + b)).mp hs
    rw [hsum] at hle hk
    rw [gamma_eq_zero_of_nonpos_int hle hk, div_zero, EReal.coe_zero, roundVal_zero]
  rw [dite_eq_right hs]
  split
  · next r hr =>
    refine orTry_eq (fun _ h => betaRatNear?_eq
      (ne_neg_nat_of_not_nonpos_int fun h => hpole (Or.inl ⟨lt_of_le_of_ne h.1 fun h' => hzero (Or.inl h'), h.2⟩))
      (ne_neg_nat_of_not_nonpos_int fun h => hpole (Or.inr ⟨lt_of_le_of_ne h.1 fun h' => hzero (Or.inr h'), h.2⟩))
      (ne_neg_nat_of_not_nonpos_int fun h => hs ((nonpos_int_iff (a + b)).mpr (by rw [hsum]; exact h))) h)
      (fun _ h => orTry_eq (fun _ h => betaRatLongInt?_eq ha0 hpa p mode h) (fun _ h => ?_) h) hr
    rw [betaRatLongInt?_eq hb0 hpb p mode h, mul_comm (Real.Gamma _), add_comm]
  exact zivLoopBacked_eq p mode (betaRatApprox a b (a + b))
    (betaRat_not_mem_floatSet hpole' hzero' h1 h2 hs) 64
    (fun w hw => (betaRatApprox_valid_or_none a b hw p mode).imp_left
      fun ⟨lv, hv, h1, h2, h3, h4, _⟩ => ⟨lv, hv, h1, h2, h3, h4⟩)
    fuel _ (le_max_left _ _) (by omega) _

/-- `betaRatLimPrecRoundFuel_eq` in the form of the functions with fuel. -/
theorem betaRatLimPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaRatLimPrecRoundFuel fuel a b p mode = roundVal p mode (Spec.beta
        (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)) ∨
      betaRatLimPrecRoundFuel fuel a b p mode = (nan, .eq) :=
  Or.inl (betaRatLimPrecRoundFuel_eq fuel a b p mode)

/-- **`B` of two rationals is correctly rounded at every argument.** -/
theorem betaRatLimPrecRound_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatLimPrecRound a b p mode = roundVal p mode (Spec.beta
        (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)) :=
  betaRatLimPrecRoundFuel_eq (gammaFuel p) a b p mode

/-- `betaRatLimPrecRound_eq` in the form of the functions with fuel. -/
theorem betaRatLimPrecRound_eq_or (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatLimPrecRound a b p mode = roundVal p mode (Spec.beta
        (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal)) ∨
      betaRatLimPrecRound a b p mode = (nan, .eq) :=
  Or.inl (betaRatLimPrecRound_eq a b p mode)

/-- **The specification of `B` for rationals** (`ZivSpec`): correctly rounded at every fuel and
every argument (`betaRatLimPrecRoundFuel_eq`).  The two sets are the special values (`NaN`,
`+∞`, the zeros) and the arguments recognized by `betaRatSpecial`, where the value is
irrational: `a` and `b` not integers (Schneider's theorem when `a + b` is not an integer
either). -/
theorem betaRatLimPrecRoundFuel_zivSpec :
    ZivSpec
      (fun ab : AzRat × AzRat => Spec.beta (((AzRat.toRat ab.1 : ℚ) : ℝ) : EReal)
        (((AzRat.toRat ab.2 : ℚ) : ℝ) : EReal))
      (fun fuel ab p mode => betaRatLimPrecRoundFuel fuel ab.1 ab.2 p mode)
      {ab | (((AzRat.toRat ab.1 : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat ab.1 : ℚ) : ℝ) = k) ∨
        (((AzRat.toRat ab.2 : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat ab.2 : ℚ) : ℝ) = k) ∨
        ((AzRat.toRat ab.1 : ℚ) : ℝ) = 0 ∨ ((AzRat.toRat ab.2 : ℚ) : ℝ) = 0 ∨
        (((AzRat.toRat ab.1 : ℚ) : ℝ) + ((AzRat.toRat ab.2 : ℚ) : ℝ) ≤ 0 ∧
          ∃ k : ℤ, ((AzRat.toRat ab.1 : ℚ) : ℝ) + ((AzRat.toRat ab.2 : ℚ) : ℝ) = k)}
      {ab | betaRatSpecial ab.1 ab.2 = true ∧
        ¬ ((ab.1 + ab.2).den = 1 ∧ ((ab.1 + ab.2).num = 0 ∨ (ab.1 + ab.2).sign = false))} where
  sound := fun fuel ab p _ mode => betaRatLimPrecRoundFuel_eq_or fuel ab.1 ab.2 p mode
  complete := fun ab p _ mode _ => ⟨0, fun fuel _ => betaRatLimPrecRoundFuel_eq fuel ab.1 ab.2 p mode⟩
  dyadic := fun ab hab v hv => by
    rcases Spec.beta_eq_coe_cases hv with rfl | ⟨av, bv, ha, hb, hpole, hzero, rfl⟩
    · exact isDyadic_zero
    · rw [EReal.coe_eq_coe_iff] at ha hb
      rw [← ha, ← hb] at hpole hzero ⊢
      rcases hab with h | h | h | h | ⟨hle, k, hk⟩
      · exact absurd (Or.inl h) hpole
      · exact absurd (Or.inr h) hpole
      · exact absurd (Or.inl h) hzero
      · exact absurd (Or.inr h) hzero
      · rw [gamma_eq_zero_of_nonpos_int hle hk, div_zero]
        exact isDyadic_zero
  nondyadic := fun ab h => by
    obtain ⟨hc, hs⟩ := h
    obtain ⟨hda, hdb⟩ := betaRatSpecial_spec hc
    have hirr := irrational_beta_of_ratSpecial hc hs
    have hna := not_exists_int_of_den_ne_one ab.1 hda
    have hnb := not_exists_int_of_den_ne_one ab.2 hdb
    have hpole : ¬ ((((AzRat.toRat ab.1 : ℚ) : ℝ) < 0 ∧
          ∃ k : ℤ, ((AzRat.toRat ab.1 : ℚ) : ℝ) = k) ∨
        (((AzRat.toRat ab.2 : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat ab.2 : ℚ) : ℝ) = k)) := by
      rintro (h | h)
      · exact hna h.2
      · exact hnb h.2
    have hzero : ¬ (((AzRat.toRat ab.1 : ℚ) : ℝ) = 0 ∨ ((AzRat.toRat ab.2 : ℚ) : ℝ) = 0) := by
      rintro (h | h)
      · exact hna ⟨0, by simpa using h⟩
      · exact hnb ⟨0, by simpa using h⟩
    exact ⟨_, Spec.beta_coe hpole hzero, not_isDyadic_of_irrational hirr⟩
  correct := fun ab _ fuel p _ mode => betaRatLimPrecRoundFuel_eq fuel ab.1 ab.2 p mode

/-- **The specification of `betaRatPrecRoundFuel`** (`ZivSpec`): that of
`betaRatLimPrecRoundFuel`, with `NaN` when `a` or `b` is `0`. -/
theorem betaRatPrecRoundFuel_zivSpec :
    ZivSpec (fun ab : AzRat × AzRat => Spec.nanIf ((ab.1.num == 0 || ab.2.num == 0) = true)
        (Spec.beta (((AzRat.toRat ab.1 : ℚ) : ℝ) : EReal) (((AzRat.toRat ab.2 : ℚ) : ℝ) : EReal)))
      (fun fuel ab p mode => betaRatPrecRoundFuel fuel ab.1 ab.2 p mode)
      ({ab | (((AzRat.toRat ab.1 : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat ab.1 : ℚ) : ℝ) = k) ∨
        (((AzRat.toRat ab.2 : ℚ) : ℝ) < 0 ∧ ∃ k : ℤ, ((AzRat.toRat ab.2 : ℚ) : ℝ) = k) ∨
        ((AzRat.toRat ab.1 : ℚ) : ℝ) = 0 ∨ ((AzRat.toRat ab.2 : ℚ) : ℝ) = 0 ∨
        (((AzRat.toRat ab.1 : ℚ) : ℝ) + ((AzRat.toRat ab.2 : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ,
        ((AzRat.toRat ab.1 : ℚ) : ℝ) + ((AzRat.toRat ab.2 : ℚ) : ℝ) = k)} ∪ {ab |
        (ab.1.num == 0 || ab.2.num == 0) = true})
      ({ab | betaRatSpecial ab.1 ab.2 = true ∧ ¬ ((ab.1 + ab.2).den = 1 ∧ ((ab.1 + ab.2).num = 0 ∨
        (ab.1 + ab.2).sign = false))} ∩ {ab | (ab.1.num == 0 || ab.2.num == 0) = false}) :=
  ZivSpec.nanIf (betaRatLimPrecRoundFuel_zivSpec) (fun ab => ab.1.num == 0 || ab.2.num == 0)
    (fun _ h => h) (fun _ h => h)

/-- **`betaRatPrecRoundFuel` is correctly rounded at every argument and every fuel**, and `NaN`
when `a` or `b` is `0`. -/
theorem betaRatPrecRoundFuel_eq (fuel : ℕ) (a b : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaRatPrecRoundFuel fuel a b p mode = roundVal p mode
      (Spec.nanIf ((a.num == 0 || b.num == 0) = true)
        (Spec.beta (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) := by
  unfold betaRatPrecRoundFuel Spec.nanIf
  by_cases h : (a.num == 0 || b.num == 0) = true
  · rw [ite_eq_left h, ite_eq_left h, roundVal_none]
  · rw [ite_eq_right h, ite_eq_right h]
    exact betaRatLimPrecRoundFuel_eq fuel a b p mode

/-- **`betaRatPrecRound` is correctly rounded at every argument**, and `NaN` when `a` or `b` is
`0`: no fuel is involved anywhere. -/
theorem betaRatPrecRound_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatPrecRound a b p mode = roundVal p mode (Spec.nanIf ((a.num == 0 || b.num == 0) = true)
        (Spec.beta (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) :=
  betaRatPrecRoundFuel_eq (gammaFuel p) a b p mode

/-- `betaRatPrecRound_eq` in the form of the functions with fuel: `NaN` when `a` or `b` is `0`. -/
theorem betaRatPrecRound_eq_or (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaRatPrecRound a b p mode = roundVal p mode (Spec.nanIf ((a.num == 0 || b.num == 0) = true)
        (Spec.beta (((AzRat.toRat a : ℚ) : ℝ) : EReal) (((AzRat.toRat b : ℚ) : ℝ) : EReal))) ∨
      betaRatPrecRound a b p mode = (nan, .eq) :=
  eq_or_nanIf (a.num == 0 || b.num == 0) (betaRatLimPrecRound_eq_or a b p mode)

end Azurite.AzBigExpFloat
