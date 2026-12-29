/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.PowBaseM1Rat
public import Azurite.AzBigExpFloat.Equiv.PowBaseM1
public import Azurite.AzBigExpFloat.Equiv.PowBaseRat

@[expose] public section

/-!
# Equivalence: `u^q − 1` for a natural base and a rational exponent

`powBaseM1RatLimPrecRound_eq : powBaseM1RatLimPrecRound u q p mode
  = roundVal p mode (Spec.powBaseM1 u q)` for `p ≠ 0`: `u^q − 1` is correctly rounded in every
mode, with the exact comparison, and without fuel.
-/

namespace Azurite.AzBigExpFloat

/-- **`u^q − 1` is correctly rounded.** -/
theorem powBaseM1RatLimPrecRound_eq (u : UInt64) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    powBaseM1RatLimPrecRound u q p mode
      = roundVal p mode (Spec.powBaseM1 u.toNat ((AzRat.toRat q : ℝ) : EReal)) := by
  unfold powBaseM1RatLimPrecRound
  rw [Spec.powBaseM1_coe]
  by_cases h0 : u.toNat = 0
  · rw [dite_eq_left h0]
    by_cases hq0 : q.num = 0
    · rw [ite_eq_left hq0, (AzRat.toRat_eq_zero_iff q).mpr hq0,
        ite_eq_right (fun h => lt_irrefl _ h.2), Real.rpow_zero, sub_self, EReal.coe_zero,
        roundVal_zero]
    · rw [ite_eq_right hq0]
      by_cases hs : q.sign = true
      · have hpos := toRat_pos_of_sign q hs hq0
        have hposR : (0 : ℝ) < (AzRat.toRat q : ℝ) := by exact_mod_cast hpos
        rw [ite_eq_left hs, ite_eq_right (fun h => lt_asymm hposR h.2), h0, Nat.cast_zero,
          Real.zero_rpow hposR.ne', negOneRound_eq]
        norm_num
      · have hneg := toRat_neg_of_sign q (by simpa using hs) hq0
        rw [ite_eq_right hs, ite_eq_left ⟨h0, hneg⟩]
        simp
  rw [dite_eq_right h0, ite_eq_right (fun h => h0 h.1)]
  by_cases h1 : u.toNat = 1
  · rw [dite_eq_left h1, h1, Nat.cast_one, Real.one_rpow, sub_self, EReal.coe_zero,
      roundVal_zero]
  · rw [dite_eq_right h1]
    by_cases hq0 : q.num = 0
    · rw [dite_eq_left hq0, (AzRat.toRat_eq_zero_iff q).mpr hq0, Real.rpow_zero, sub_self,
        EReal.coe_zero, roundVal_zero]
    · rw [dite_eq_right hq0, dite_eq_right (NeZero.ne p)]
      have hu2 : 2 ≤ (AzNat.ofNat u.toNat).toNat := by rw [AzNat.toNat_ofNat]; omega
      split
      · next r' hT =>
        obtain ⟨c, d, hc, hd, hc0, hc1, hd1, -⟩ := lnBaseBracket_spec
          (w := p + zivGuardBits + 8) (by unfold zivGuardBits; omega) u (by omega)
        rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < u.toNat)), mul_comm]
        exact expM1TinyRat?_eq hc hd (by linarith) hc1 hd1
          (abs_mul_log_nat_lt (u := u.toNat) (by omega) u.toBitVec.isLt
            (abs_toRat_lt_ratTinyExp q)) (eq_some_of_guardedBy hT)
      split
      · next r' hT =>
        have hlog := half_le_log_nat (u := u.toNat) (by omega)
        rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < u.toNat)), mul_comm]
        exact expM1NearNegOne?_eq
          (fun hs => mul_neg_of_neg_of_pos (toRat_neg_of_sign q (by simpa using hs) hq0)
            (by linarith))
          (half_le_abs_mul (ratAbsFloorN_le q) hlog) hT
      split
      · rename_i r n hx
        obtain ⟨hr, hval⟩ := powBaseRatExact?_some q _ hu2 hx
        rw [AzNat.toNat_ofNat] at hval
        obtain ⟨hcs, -, hc2, -⟩ := maxRootBase_spec (AzNat.ofNat u.toNat) hu2
        rw [← hr] at hc2
        have hrR : (0 : ℝ) < (r.toNat : ℝ) ^ n.abs.toNat := by positivity
        rw [hval]
        split_ifs with hc hs
        rotate_left 2
        · exact zivLoopCertified_eq_threshold' p mode _ _
            (not_mem_floatSet_natPow_sub_one p hc2 (Bool.eq_false_iff.mpr hc)) _
            (by unfold powBaseM1RatStart zivGuardBits; omega)
            (fun w hw => by
              obtain ⟨lv, hv, hl, hh, hlo, hhi, -⟩ := powBaseM1RatApprox_spec' (w := w) q hq0 u
                (by omega) (by unfold powBaseM1RatStart at hw; omega)
              rw [hval] at hlo hhi
              exact ⟨lv, hv, hl, hh, hlo, hhi⟩) _
        all_goals rw [toInt_eq_of_sign]
        · rw [ite_eq_left hs, zpow_natCast, subPrecRound_eq_liftVal₂, liftVal₂, toVal_ofAzNat,
            toVal_one',
            Option.bind_some, Option.bind_some, Spec.sub, ← EReal.coe_neg, Spec.add_coe_coe,
            AzNat.toNat_pow, Nat.cast_pow, sub_eq_add_neg]
        · rw [ite_eq_right hs, zpow_neg, zpow_natCast, divPrecRound_eq_liftVal₂, liftVal₂,
            toVal_ofAzInt, toVal_ofAzNat, Option.bind_some, Option.bind_some, AzNat.toNat_pow,
            Nat.cast_pow, Spec.div_coe_coe _ _ hrR.ne', AzInt.toInt_sub, toInt_toAzInt,
            AzNat.toNat_pow]
          have h1' : ((1 : AzInt)).toInt = 1 := rfl
          rw [h1']
          have hval' : ((1 - (r.toNat ^ n.abs.toNat : ℕ) : ℤ) : ℝ) / (r.toNat : ℝ) ^ n.abs.toNat
              = ((r.toNat : ℝ) ^ n.abs.toNat)⁻¹ - 1 := by
            push_cast
            field_simp
          rw [hval']
      · rename_i hx
        exact zivLoopCertified_eq_threshold p mode _
          ((u.toNat : ℝ) ^ (AzRat.toRat q : ℝ) - 1) _
          (by unfold powBaseM1RatStart zivGuardBits; omega)
          (fun w hw => by
            obtain ⟨lv, hv, hl, hh, hlo, hhi, -⟩ := powBaseM1RatApprox_spec (w := w) q hq0 u
              (by omega)
              (AzNat.toNat_ofNat u.toNat ▸
                irrational_sub_one_of_powBaseRatExact?_none q (AzNat.ofNat u.toNat) hu2
                  (by rw [AzNat.toNat_ofNat]; exact u.toBitVec.isLt) hx)
              (by unfold powBaseM1RatStart at hw; omega)
            exact ⟨lv, hv, hl, hh, hlo.le, hhi.le, fun h => absurd h hlo.ne⟩) _

/-- **`u^q − 1` with `0^q − 1 = NaN` for a negative odd integer `q`**, as `0^q` is. -/
theorem powBaseM1RatPrecRound_eq (u : UInt64) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    powBaseM1RatPrecRound u q p mode
      = roundVal p mode (Spec.nanIf
          (u.toNat = 0 ∧ Spec.IsNegOddInt ((AzRat.toRat q : ℝ) : EReal))
          (Spec.powBaseM1 u.toNat ((AzRat.toRat q : ℝ) : EReal))) := by
  rw [powBaseM1RatPrecRound, powBaseM1RatLimPrecRound_eq]
  exact nanIf_roundVal (by rw [Bool.and_eq_true, isNegOddIntegerRat_iff, beq_iff_eq]) p mode _

/-- For a base `u ≠ 0` the two functions agree. -/
theorem powBaseM1RatPrecRound_eq_lim {u : UInt64} (hu : u.toNat ≠ 0) (q : AzRat) (p : ℕ)
    (mode : RoundingMode) : powBaseM1RatPrecRound u q p mode = powBaseM1RatLimPrecRound u q p mode := by
  rw [powBaseM1RatPrecRound, ite_eq_right (by simp [hu])]

end Azurite.AzBigExpFloat
