/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Pow
public import Azurite.AzBigExpFloat.Equiv.PowInt

@[expose] public section

/-!
# Equivalence: `x^y`

`Spec.pow a b` is the specification value of `x^y` on `Option EReal` (`none` is `NaN`): `x^0 = 1`
and `1^y = 1` even for `NaN`, otherwise `NaN` propagates and `Spec.powVal` follows IEEE 754 for
the infinities, `0^y`, the sign of `y` and the integrality of `y` for `(−∞)^y`, the real power
`a^b` for `a > 0` or an integer `b`, and `NaN` for a negative `a` and a non-integer `b`.
`powPrecRound_eq : powPrecRound x y p mode = roundVal p mode (Spec.pow x.toVal y.toVal)` for
`p ≠ 0`: `x^y` is correctly rounded in every mode, with the exact comparison, and without fuel.
-/

namespace Azurite.AzBigExpFloat

namespace Spec

open Classical in
/-- Extended-real `a^b` for `b ≠ 0`, `a ≠ 1`, neither `NaN`. -/
noncomputable def powVal (a b : EReal) : Option EReal :=
  if b = ⊤ then (if a < -1 ∨ 1 < a then some ⊤ else if -1 < a ∧ a < 1 then some 0 else some 1)
  else if b = ⊥ then (if a < -1 ∨ 1 < a then some 0 else if -1 < a ∧ a < 1 then some ⊤ else some 1)
  else if a = ⊤ then (if 0 < b then some ⊤ else some 0)
  else if a = ⊥ then
    (if 0 < b then (if ∃ n : ℤ, Odd n ∧ b = ((n : ℝ) : EReal) then some ⊥ else some ⊤) else some 0)
  else if a = 0 then (if 0 < b then some 0 else some ⊤)
  else if 0 < a ∨ ∃ n : ℤ, b = ((n : ℝ) : EReal) then some ((a.toReal ^ b.toReal : ℝ) : EReal)
  else none

open Classical in
/-- The specification of `x^y`: `x^0 = 1` and `1^y = 1` for every `x`, `y`, even `NaN`;
otherwise `NaN` propagates and `powVal` applies. -/
noncomputable def pow (a b : Option EReal) : Option EReal :=
  if b = some 0 then some 1
  else if a = some 1 then some 1
  else match a, b with
    | some a, some b => powVal a b
    | _, _ => none

theorem pow_some_zero (a : Option EReal) : pow a (some 0) = some 1 := by
  unfold pow; rw [ite_eq_left rfl]

theorem pow_one_left (b : Option EReal) : pow (some 1) b = some 1 := by
  unfold pow; by_cases hb : b = some 0 <;> simp [hb]

theorem pow_none_right {a : Option EReal} (ha : a ≠ some 1) : pow a none = none := by
  unfold pow
  rw [ite_eq_right (by simp), ite_eq_right ha]
  (cases a <;> rfl)

theorem pow_none_left {b : Option EReal} (hb : b ≠ some 0) : pow none b = none := by
  unfold pow
  rw [ite_eq_right hb, ite_eq_right (by simp)]

theorem pow_some_some {a b : EReal} (hb : b ≠ 0) (ha : a ≠ 1) :
    pow (some a) (some b) = powVal a b := by
  unfold pow
  rw [ite_eq_right (by simpa using hb), ite_eq_right (by simpa using ha)]

theorem powVal_top (a : EReal) :
    powVal a ⊤ = if a < -1 ∨ 1 < a then some ⊤ else if -1 < a ∧ a < 1 then some 0 else some 1 := by
  unfold powVal; rw [ite_eq_left rfl]

theorem powVal_bot (a : EReal) :
    powVal a ⊥ = if a < -1 ∨ 1 < a then some 0 else if -1 < a ∧ a < 1 then some ⊤ else some 1 := by
  unfold powVal; rw [ite_eq_right bot_ne_top, ite_eq_left rfl]

open Classical in
theorem powVal_coe (a : EReal) (r : ℝ) :
    powVal a (r : EReal)
      = if a = ⊤ then (if 0 < r then some ⊤ else some 0)
        else if a = ⊥ then
          (if 0 < r then (if ∃ n : ℤ, Odd n ∧ r = n then some ⊥ else some ⊤) else some 0)
        else if a = 0 then (if 0 < r then some 0 else some ⊤)
        else if 0 < a ∨ ∃ n : ℤ, r = n then some ((a.toReal ^ r : ℝ) : EReal)
        else none := by
  unfold powVal
  rw [ite_eq_right (EReal.coe_ne_top r), ite_eq_right (EReal.coe_ne_bot r), EReal.toReal_coe]
  have h0 : (0 : EReal) < (r : EReal) ↔ 0 < r := by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hn : (∃ n : ℤ, Odd n ∧ (r : EReal) = ((n : ℝ) : EReal)) ↔ ∃ n : ℤ, Odd n ∧ r = n := by
    constructor <;> rintro ⟨n, hn, h⟩ <;> exact ⟨n, hn, by exact_mod_cast h⟩
  have hn' : (∃ n : ℤ, (r : EReal) = ((n : ℝ) : EReal)) ↔ ∃ n : ℤ, r = n := by
    constructor <;> rintro ⟨n, h⟩ <;> exact ⟨n, by exact_mod_cast h⟩
  simp only [h0, hn, hn']

end Spec

/-! ### Numerals in `EReal` -/

theorem ereal_not_one_lt_zero : ¬ ((1 : EReal) < 0) := by
  rw [← EReal.coe_one, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num

theorem ereal_not_zero_lt_neg_one : ¬ ((0 : EReal) < -1) := by
  rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num

theorem ereal_neg_one_lt_zero : (-1 : EReal) < 0 := by
  rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num

theorem ereal_zero_lt_one : (0 : EReal) < 1 := by
  rw [← EReal.coe_one, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num

theorem ereal_bot_lt_neg_one : (⊥ : EReal) < -1 := by
  rw [← EReal.coe_one, ← EReal.coe_neg]; exact EReal.bot_lt_coe _

theorem ereal_one_lt_top : (1 : EReal) < ⊤ := by
  rw [← EReal.coe_one]; exact EReal.coe_lt_top _

theorem ereal_not_one_lt_neg_one : ¬ ((1 : EReal) < -1) := by
  rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num

theorem ereal_not_top_lt_neg_one : ¬ ((⊤ : EReal) < -1) := not_lt.mpr le_top

theorem ereal_not_one_lt_bot : ¬ ((1 : EReal) < ⊥) := not_lt.mpr bot_le

theorem ereal_bot_ne_one : (⊥ : EReal) ≠ 1 := by rw [← EReal.coe_one]; exact EReal.bot_ne_coe 1

theorem ereal_top_ne_one : (⊤ : EReal) ≠ 1 := by rw [← EReal.coe_one]; exact EReal.top_ne_coe 1

theorem ereal_bot_ne_zero : (⊥ : EReal) ≠ 0 := EReal.bot_ne_zero

theorem ereal_top_ne_zero : (⊤ : EReal) ≠ 0 := EReal.top_ne_zero

theorem ereal_ite_ne_zero (b : Bool) : (if b then (⊤ : EReal) else ⊥) ≠ 0 := by
  cases b
  · exact ereal_bot_ne_zero
  · exact ereal_top_ne_zero

theorem ereal_ite_ne_one (b : Bool) : (if b then (⊤ : EReal) else ⊥) ≠ 1 := by
  cases b
  · exact ereal_bot_ne_one
  · exact ereal_top_ne_one

namespace Spec

end Spec

/-! ### Helpers -/

/-- `|x| = 1` for a finite float. -/
theorem eqIEEE_abs_one_iff (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    eqIEEE (finite s e q m hv).abs one = true ↔ |finiteVal s e m| = 1 := by
  rw [eqIEEE_iff, toVal_one', toVal_abs, toVal_finite, Option.map_some]
  have hmax : max (finiteVal s e m : EReal) (-(finiteVal s e m : EReal))
      = ((|finiteVal s e m| : ℝ) : EReal) := by
    rw [← EReal.coe_neg, ← EReal.coe_strictMono.monotone.map_max, abs_eq_max_neg]
  rw [hmax]
  constructor
  · rintro ⟨v, h1, h2⟩
    rw [Option.some.injEq] at h1 h2
    exact EReal.coe_eq_coe_iff.mp (h1.trans h2.symm)
  · intro h
    exact ⟨_, rfl, by rw [h]⟩

theorem sign_true_iff (n : AzInt) : n.sign = true ↔ 0 ≤ n.toInt := by
  rw [show n.toInt = if n.sign then (n.abs.toNat : ℤ) else -(n.abs.toNat : ℤ) from rfl]
  cases h : n.sign
  · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_le, Left.neg_neg_iff, Nat.cast_pos]
    rcases Nat.eq_zero_or_pos n.abs.toNat with h0 | h0
    · exfalso
      have hz : n.abs = 0 := AzNat.toNat_injective (by rw [h0, AzNat.toNat_zero])
      have := n.zero_sign hz
      rw [h] at this
      exact Bool.false_ne_true this
    · exact h0
  · simp

/-- `ex.sign && ex != 0` says `0 < ex`. -/
theorem sign_and_ne_zero_iff (n : AzInt) : (n.sign && n != 0) = true ↔ 0 < n.toInt := by
  rw [Bool.and_eq_true, sign_true_iff, bne_iff_ne]
  constructor
  · rintro ⟨h0, hne⟩
    exact lt_of_le_of_ne h0 (fun h => toInt_ne_zero_of_ne_zero hne h.symm)
  · intro h
    refine ⟨h.le, fun h0 => ?_⟩
    rw [h0, AzInt.toInt_zero] at h
    exact lt_irrefl _ h

/-- The value of a finite float of exponent `e`: `|x| < 1` for `e ≤ 0`, `|x| ≥ 1` for `e ≥ 1`. -/
theorem abs_finiteVal_lt_one_iff (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat}
    (hv : FiniteValid q m) : |finiteVal s e m| < 1 ↔ e.toInt ≤ 0 := by
  obtain ⟨h1, h2⟩ := abs_finiteVal_bounds s e hv
  constructor
  · intro h
    by_contra hpos
    push Not at hpos
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (e.toInt - 1) := one_le_zpow₀ (by norm_num) (by omega)
    linarith
  · intro h
    have : (2 : ℝ) ^ e.toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) h
    linarith

theorem finiteVal_false_eq_neg (e : AzInt) (m : AzNat) :
    finiteVal false e m = -finiteVal true e m := by
  show (-1 : ℝ) * (m.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - m.size)
    = -((1 : ℝ) * (m.toNat : ℝ) * (2 : ℝ) ^ (e.toInt - m.size))
  ring

theorem finiteVal_false_neg (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    finiteVal false e m < 0 := by
  rw [finiteVal_false_eq_neg]; linarith [finiteVal_true_pos e hv]

/-- `x^n = ± |x|^n` with the sign `(−1)^n` for a negative `x`. -/
theorem finiteVal_zpow_eq_sign_mul (s : Bool) (e : AzInt) (m : AzNat) (n : AzInt) :
    finiteVal s e m ^ n.toInt
      = powSign (!s && n.abs.isOdd) * finiteVal true e m ^ n.toInt := by
  cases s with
  | true => simp [powSign]
  | false =>
    rw [finiteVal_false_eq_neg, neg_eq_neg_one_mul, mul_zpow]
    simp only [Bool.not_false, Bool.true_and, powSign]
    have hodd : n.abs.isOdd = true ↔ Odd n.toInt := by
      rw [abs_isOdd_iff, toNat_abs_eq_natAbs, Int.natAbs_odd]
    cases h : n.abs.isOdd
    · have : Even n.toInt := by
        rw [← Int.not_odd_iff_even]
        intro ho
        have := hodd.mpr ho
        rw [h] at this
        exact Bool.false_ne_true this
      rw [this.neg_one_zpow]
      simp
    · rw [(hodd.mp h).neg_one_zpow]
      simp

/-- `isInteger y && odd (trunc y)` says `y` is an odd integer. -/
theorem isInteger_and_odd_iff (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    (isInteger (finite s e q m hv) && (truncToAzInt (finite s e q m hv)).abs.isOdd) = true
      ↔ ∃ n : ℤ, Odd n ∧ finiteVal s e m = n := by
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hi, ho⟩
    have ht := truncToAzInt_of_isInteger s e hv hi
    refine ⟨(truncToAzInt (finite s e q m hv)).toInt, ?_, ht.symm⟩
    rwa [abs_isOdd_iff, toNat_abs_eq_natAbs, Int.natAbs_odd] at ho
  · rintro ⟨n, hodd, hn⟩
    have hi : isInteger (finite s e q m hv) = true := (isInteger_finite s e hv).mpr ⟨n, hn⟩
    refine ⟨hi, ?_⟩
    have ht := truncToAzInt_of_isInteger s e hv hi
    rw [hn] at ht
    have : (truncToAzInt (finite s e q m hv)).toInt = n := by exact_mod_cast ht
    rw [abs_isOdd_iff, toNat_abs_eq_natAbs, Int.natAbs_odd, this]
    exact hodd

/-- `isOddInteger y` says `y` is an odd integer. -/
theorem isOddInteger_iff (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    isOddInteger (finite s e q m hv) = true ↔ ∃ n : ℤ, Odd n ∧ finiteVal s e m = n := by
  have hm0 : m ≠ 0 := ne_zero_of_finiteValid 0 hv
  obtain ⟨-, hodd⟩ := splitOdd_spec m hm0
  have hodd0 : (splitOdd m).1 ≠ 0 := by
    intro h0; rw [h0, AzNat.toNat_zero] at hodd; simp at hodd
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (AzInt.mkNorm s (splitOdd m).1).toInt := ⟨_, rfl⟩
  have hNodd : Odd N := by
    have ho : Odd ((splitOdd m).1.toNat : ℤ) := by exact_mod_cast hodd
    cases s
    · rw [hN, AzInt.toInt_mkNorm_false _ hodd0]; exact ho.neg
    · rw [hN, AzInt.toInt_mkNorm_true]; exact ho
  have hval := finiteVal_eq_oddShift s e hv
  rw [← hN] at hval
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = e.toInt - m.size + (splitOdd m).2 := ⟨_, rfl⟩
  rw [← ht] at hval
  have hdec : isOddInteger (finite s e q m hv) = true ↔ t = 0 := by
    simp only [isOddInteger, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg AzInt.toInt h
      rwa [toInt_powExact_t, AzInt.toInt_zero, ← ht] at this
    · intro h
      by_contra hX
      exact toInt_ne_zero_of_ne_zero hX (by rw [toInt_powExact_t, ← ht, h])
  rw [hdec, hval]
  constructor
  · intro h0
    exact ⟨N, hNodd, by rw [h0, zpow_zero, mul_one]⟩
  · rintro ⟨n, hn, hyn⟩
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · -- `N = n 2^k`, `k ≥ 1`: `N` even
      obtain ⟨k, hk⟩ : ∃ k : ℕ, t = -((k + 1 : ℕ) : ℤ) := ⟨(-t - 1).toNat, by omega⟩
      rw [hk, zpow_neg, zpow_natCast] at hyn
      have hZ : N = n * 2 ^ (k + 1) := by
        have : (N : ℝ) = n * 2 ^ (k + 1) := by
          field_simp at hyn
          linarith
        exact_mod_cast this
      rw [hZ] at hNodd
      exact Int.not_odd_iff_even.mpr ⟨n * 2 ^ k, by rw [pow_succ]; ring⟩ hNodd
    · -- `n = N 2^k`, `k ≥ 1`: `n` even
      obtain ⟨k, hk⟩ : ∃ k : ℕ, t = ((k + 1 : ℕ) : ℤ) := ⟨(t - 1).toNat, by omega⟩
      rw [hk, zpow_natCast] at hyn
      have hZ : n = N * 2 ^ (k + 1) := by exact_mod_cast hyn.symm
      rw [hZ] at hn
      exact Int.not_odd_iff_even.mpr ⟨N * 2 ^ k, by rw [pow_succ]; ring⟩ hn

/-! ### The integer-power path -/

/-- `powIntOrZiv` is the correctly rounded `x^n`. -/
theorem powIntOrZiv_eq (sx : Bool) (ex : AzInt) (qx : ℕ) (mx : AzNat) (hvx : FiniteValid qx mx)
    {n : AzInt} (hn : n ≠ 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powIntOrZiv sx ex qx mx hvx n hn p mode
      = roundVal p mode (some ((finiteVal sx ex mx ^ n.toInt : ℝ) : EReal)) := by
  unfold powIntOrZiv
  split_ifs with hc
  · rw [powIntExactPrecRound_eq_liftVal, liftVal, toVal_finite, Option.bind_some, Spec.powInt_coe,
      ite_eq_right (toInt_ne_zero_of_ne_zero hn),
      ite_eq_right (fun h => finiteVal_ne_zero sx ex hvx h.1)]
  · dsimp only
    rw [finiteVal_zpow_eq_sign_mul, ← Real.rpow_intCast]
    exact zivLoopCertified_eq_threshold' p mode _ _
      (by
        rw [Real.rpow_intCast]
        exact not_mem_floatSet_of_not_cheap p ex hvx hn (Bool.eq_false_iff.mpr hc)
          (abs_powSign _))
      _ (by unfold powStart zivGuardBits; omega)
      (fun w hw => by
        obtain ⟨lv, hv, h1, h2, h3, h4, -⟩ :=
          powApprox_spec _ ex hvx (toVal_ofAzInt n) _ (abs_toInt_lt_two_pow_size n) (w := w)
            (by unfold powStart at hw; omega)
        exact ⟨lv, hv, h1, h2, h3, h4⟩) _

/-- **`x^n` is correctly rounded** (the public `powIntLimPrecRound`). -/
theorem powIntLimPrecRound_eq_liftVal (x : AzBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    powIntLimPrecRound x n p mode = liftVal (Spec.powInt n.toInt) x p mode := by
  rw [← powIntExactPrecRound_eq_liftVal]
  cases x with
  | finite s e q m hv =>
    unfold powIntLimPrecRound
    dsimp only
    rw [dite_eq_right (NeZero.ne p)]
    split_ifs with hn
    · simp [powIntExactPrecRound, hn, NeZero.ne p]
    · rw [powIntOrZiv_eq, powIntExactPrecRound_eq_liftVal, liftVal, toVal_finite,
        Option.bind_some, Spec.powInt_coe, ite_eq_right (toInt_ne_zero_of_ne_zero hn),
        ite_eq_right (fun h => finiteVal_ne_zero s e hv h.1)]
  | nan => rfl
  | infinity _ => rfl
  | zero => rfl

/-- `negOnePow y` is the rounding of `(−1)^n` for an integer float `y = n`. -/
theorem negOnePow_eq (sy : Bool) (ey : AzInt) {qy : ℕ} {my : AzNat} (hvy : FiniteValid qy my)
    {n : ℤ} (hn : finiteVal sy ey my = n) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    negOnePow (finite sy ey qy my hvy) p mode
      = roundVal p mode (some (((-1 : ℝ) ^ n : ℝ) : EReal)) := by
  unfold negOnePow
  by_cases ho : isOddInteger (finite sy ey qy my hvy) = true
  · obtain ⟨n', hn', hyn⟩ := (isOddInteger_iff sy ey hvy).mp ho
    have : n' = n := by exact_mod_cast hyn.symm.trans hn
    subst this
    rw [ite_eq_left ho, Odd.neg_one_zpow hn', setPrecRound_eq_roundVal (by
      rw [toVal_neg, toVal_one']; rfl)]
  · have hev : Even n := by
      rw [← Int.not_odd_iff_even]
      exact fun h => ho ((isOddInteger_iff sy ey hvy).mpr ⟨n, h, hn⟩)
    rw [ite_eq_right ho, Even.neg_one_zpow hev, setPrecRound_one_eq, EReal.coe_one]

/-- `powIntOfFloat` is the correctly rounded `x^n` for the integer float `y = n`. -/
theorem powIntOfFloat_eq (sx : Bool) (ex : AzInt) {qx : ℕ} {mx : AzNat} (hvx : FiniteValid qx mx)
    (sy : Bool) (ey : AzInt) {qy : ℕ} {my : AzNat} (hvy : FiniteValid qy my)
    (hi : isInteger (finite sy ey qy my hvy) = true) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hx1 : finiteVal sx ex mx ≠ 1) :
    powIntOfFloat sx ex qx mx hvx sy ey qy my hvy hi p mode
      = roundVal p mode (some ((finiteVal sx ex mx ^ (truncToAzInt (finite sy ey qy my hvy)).toInt
          : ℝ) : EReal)) := by
  unfold powIntOfFloat
  split_ifs with hab
  · have hxm : finiteVal sx ex mx = -1 := by
      rcases abs_eq zero_le_one |>.mp ((eqIEEE_abs_one_iff sx ex hvx).mp hab) with h | h
      · exact absurd h hx1
      · exact h
    rw [hxm]
    exact negOnePow_eq sy ey hvy (truncToAzInt_of_isInteger sy ey hvy hi).symm p mode
  · exact powIntOrZiv_eq sx ex qx mx hvx _ p mode

/-- `natPowOrZiv r n` is the correctly rounded `r^n` for `r ≥ 1`. -/
theorem natPowOrZiv_eq {r : AzNat} (hr : r ≠ 0) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    natPowOrZiv r n p mode = roundVal p mode (some (((r.toNat : ℝ) ^ n.toInt : ℝ) : EReal)) := by
  unfold natPowOrZiv
  split_ifs with hn
  · rw [hn, AzInt.toInt_zero, zpow_zero, setPrecRound_one_eq, EReal.coe_one]
  · have hpos : (0 : ℝ) < r.toNat := by
      exact_mod_cast Nat.pos_of_ne_zero
        (fun h => hr (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero])))
    obtain ⟨ez, qz, mz, hvz, heq, hval⟩ := eq_finite_true_of_toVal_pos (toVal_ofAzNat r) hpos
    rw [heq]
    simp only []
    rw [powIntOrZiv_eq, hval]

/-! ### The main theorem -/

/-- **`x^y` is correctly rounded.** -/
theorem powLimPrecRound_eq (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powLimPrecRound x y p mode = roundVal p mode (Spec.pow x.toVal y.toVal) := by
  have hp := NeZero.ne p
  cases y with
  | zero =>
    simp only [powLimPrecRound, toVal_zero, Spec.pow_some_zero]
    rw [ite_eq_right hp, setPrecRound_one_eq]
  | nan =>
    simp only [powLimPrecRound, toVal_nan]
    by_cases h1 : eqIEEE x one = true
    · rw [ite_eq_left h1, ite_eq_right hp, setPrecRound_one_eq, (eqIEEE_one_iff x).mp h1,
        Spec.pow_one_left]
    · rw [ite_eq_right h1, Spec.pow_none_right (fun h => h1 ((eqIEEE_one_iff x).mpr h)),
        roundVal_none]
  | infinity sy =>
    cases x with
    | nan =>
      simp only [powLimPrecRound, toVal_nan]
      rw [Spec.pow_none_left
        (by rw [toVal_infinity]; exact fun h => ereal_ite_ne_zero sy (Option.some.inj h))]
      rfl
    | zero =>
      simp only [powLimPrecRound, toVal_zero, toVal_infinity]
      rw [Spec.pow_some_some (ereal_ite_ne_zero sy)
        (by simp)]
      cases sy
      · simp [Spec.powVal_bot, ereal_not_one_lt_zero]
      · simp [Spec.powVal_top, ereal_not_one_lt_zero]
    | infinity sx =>
      simp only [powLimPrecRound, toVal_infinity]
      rw [Spec.pow_some_some (ereal_ite_ne_zero sy)
        (ereal_ite_ne_one sx)]
      cases sy <;> cases sx <;> simp [Spec.powVal_bot, Spec.powVal_top, ereal_bot_lt_neg_one,
        ereal_one_lt_top]
    | finite sx ex qx mx hvx =>
      simp only [powLimPrecRound, toVal_finite, toVal_infinity]
      set xv := finiteVal sx ex mx with hxv
      by_cases h1 : eqIEEE (finite sx ex qx mx hvx).abs one = true
      · rw [ite_eq_left h1, ite_eq_right hp, setPrecRound_one_eq]
        have habs := (eqIEEE_abs_one_iff sx ex hvx).mp h1
        rw [← hxv] at habs
        rcases abs_eq (zero_le_one) |>.mp habs with h | h
        · rw [h, EReal.coe_one, Spec.pow_one_left]
        · rw [h, Spec.pow_some_some (ereal_ite_ne_zero sy)
            (by rw [← EReal.coe_one, Ne, EReal.coe_eq_coe_iff]; norm_num)]
          cases sy
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Spec.powVal_bot]
            simp [ereal_not_one_lt_neg_one]
          · simp only [↓reduceIte]
            rw [Spec.powVal_top]
            simp [ereal_not_one_lt_neg_one]
      · rw [ite_eq_right h1]
        have hne : |xv| ≠ 1 :=
          fun h => h1 ((eqIEEE_abs_one_iff sx ex hvx).mpr (by rw [← hxv]; exact h))
        have hx1 : (xv : EReal) ≠ 1 := by
          intro h
          rw [← EReal.coe_one, EReal.coe_eq_coe_iff] at h
          exact hne (by rw [h, abs_one])
        rw [Spec.pow_some_some (ereal_ite_ne_zero sy) hx1]
        by_cases hpos : (ex.sign && ex != 0) = true
        · rw [ite_eq_left hpos]
          have hgt : 1 < |xv| := by
            have h0 := (sign_and_ne_zero_iff ex).mp hpos
            have := (abs_finiteVal_lt_one_iff sx ex hvx).not.mpr (by omega)
            rw [← hxv] at this
            exact lt_of_le_of_ne (not_lt.mp this) (Ne.symm hne)
          have hcase : (xv : EReal) < -1 ∨ 1 < (xv : EReal) := by
            rcases lt_abs.mp hgt with h | h
            · right; exact_mod_cast h
            · left
              rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
          cases sy
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Spec.powVal_bot, ite_eq_left hcase]; simp
          · simp only [↓reduceIte]
            rw [Spec.powVal_top, ite_eq_left hcase]; simp
        · rw [ite_eq_right hpos]
          have hlt : |xv| < 1 := by
            have h0 : ¬ 0 < ex.toInt := fun h => hpos ((sign_and_ne_zero_iff ex).mpr h)
            have := (abs_finiteVal_lt_one_iff sx ex hvx).mpr (by omega)
            rwa [← hxv] at this
          have hnot : ¬ ((xv : EReal) < -1 ∨ 1 < (xv : EReal)) := by
            rintro (h | h)
            · rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at h
              linarith [neg_abs_le xv]
            · rw [← EReal.coe_one, EReal.coe_lt_coe_iff] at h
              linarith [le_abs_self xv]
          have hin : -1 < (xv : EReal) ∧ (xv : EReal) < 1 := by
            obtain ⟨h1', h2'⟩ := abs_lt.mp hlt
            exact ⟨by rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; exact h1',
              by rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; exact h2'⟩
          cases sy
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Spec.powVal_bot, ite_eq_right hnot, ite_eq_left hin]; simp
          · simp only [↓reduceIte]
            rw [Spec.powVal_top, ite_eq_right hnot, ite_eq_left hin]; simp
  | finite sy ey qy my hvy =>
    set yv := finiteVal sy ey my with hyv
    have hy0 : yv ≠ 0 := finiteVal_ne_zero sy ey hvy
    have hy0' : ((yv : ℝ) : EReal) ≠ 0 := by rw [← EReal.coe_zero]; exact_mod_cast hy0
    have hyb : ((yv : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    have hyt : ((yv : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
    have hsy : sy = true ↔ 0 < yv := by
      cases sy
      · simp only [Bool.false_eq_true, false_iff, not_lt]
        exact (finiteVal_false_neg ey hvy).le
      · simp only [true_iff]
        exact finiteVal_true_pos ey hvy
    cases x with
    | nan =>
      simp only [powLimPrecRound, toVal_nan, toVal_finite]
      rw [Spec.pow_none_left (by simpa using hy0'), roundVal_none]
    | zero =>
      simp only [powLimPrecRound, toVal_zero, toVal_finite]
      rw [Spec.pow_some_some hy0' (by simp), Spec.powVal_coe]
      simp only [EReal.zero_ne_top, EReal.zero_ne_bot, ↓reduceIte]
      cases sy
      · have : ¬ 0 < yv := fun h => Bool.false_ne_true (hsy.mpr h)
        rw [ite_eq_right this]; simp
      · rw [ite_eq_left (hsy.mp rfl)]; simp
    | infinity sx =>
      simp only [powLimPrecRound, toVal_infinity, toVal_finite]
      rw [Spec.pow_some_some hy0' (ereal_ite_ne_one sx),
        Spec.powVal_coe]
      cases sx
      · simp only [Bool.false_eq_true, ↓reduceIte, bot_ne_top]
        cases sy
        · have : ¬ 0 < yv := fun h => Bool.false_ne_true (hsy.mpr h)
          simp only [Bool.false_eq_true, ↓reduceIte, this]
          simp
        · have hpos : 0 < yv := hsy.mp rfl
          simp only [↓reduceIte, hpos]
          by_cases hodd : isOddInteger (finite true ey qy my hvy) = true
          · rw [ite_eq_left hodd, ite_eq_left ((isOddInteger_iff true ey hvy).mp hodd)]; simp
          · rw [ite_eq_right hodd,
              ite_eq_right (fun h => hodd ((isOddInteger_iff true ey hvy).mpr h))]
            simp
      · simp only [↓reduceIte]
        cases sy
        · have : ¬ 0 < yv := fun h => Bool.false_ne_true (hsy.mpr h)
          simp only [Bool.false_eq_true, ↓reduceIte, this]
          simp
        · have hpos : 0 < yv := hsy.mp rfl
          simp only [↓reduceIte, hpos]
          simp
    | finite sx ex qx mx hvx =>
      set xv := finiteVal sx ex mx with hxv
      have hx0 : xv ≠ 0 := finiteVal_ne_zero sx ex hvx
      simp only [powLimPrecRound, toVal_finite]
      rw [dite_eq_right hp]
      by_cases h1 : eqIEEE (finite sx ex qx mx hvx) one = true
      · rw [ite_eq_left h1, setPrecRound_one_eq]
        have := (eqIEEE_one_iff _).mp h1
        rw [toVal_finite, ← hxv] at this
        rw [this, Spec.pow_one_left]
      · rw [ite_eq_right h1]
        have hx1 : ((xv : ℝ) : EReal) ≠ 1 :=
          fun h => h1 ((eqIEEE_one_iff _).mpr (by rw [toVal_finite, ← hxv, h]))
        rw [Spec.pow_some_some hy0' hx1, Spec.powVal_coe, ite_eq_right (EReal.coe_ne_top _),
          ite_eq_right (EReal.coe_ne_bot _),
          ite_eq_right (by rw [← EReal.coe_zero]; exact_mod_cast hx0),
          EReal.toReal_coe]
        have hxpos : (0 : EReal) < (xv : EReal) ↔ 0 < xv := by
          rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
        by_cases hi : isInteger (finite sy ey qy my hvy) = true
        · rw [dite_eq_left hi, powIntOfFloat_eq sx ex hvx sy ey hvy hi p mode
            (fun h => hx1 (by rw [hxv, h]; rfl))]
          have ht := truncToAzInt_of_isInteger sy ey hvy hi
          rw [← hyv] at ht
          rw [ite_eq_left (Or.inr ⟨_, ht.symm⟩), ← ht, Real.rpow_intCast]
        · rw [dite_eq_right hi]
          have hni : ¬ ∃ n : ℤ, yv = n := fun h => hi ((isInteger_finite sy ey hvy).mpr h)
          by_cases hsx : sx = false
          · rw [dite_eq_left hsx]
            have hneg : ¬ (0 < xv) := by
              rw [hxv, hsx]; exact not_lt.mpr (finiteVal_false_neg ex hvx).le
            rw [ite_eq_right (by rintro (h | h); exact hneg (hxpos.mp h); exact hni h),
              roundVal_none]
          · rw [dite_eq_right hsx]
            have hsx' : sx = true := by cases sx <;> simp_all
            subst hsx'
            have hxp : 0 < xv := finiteVal_true_pos ex hvx
            rw [ite_eq_left (Or.inl (hxpos.mpr hxp))]
            split
            · next r hT =>
              refine expNearOne?_rpow_eq hxp (fun h => hx1 (by rw [h]; rfl))
                ((abs_log_finiteVal_le ex hvx).trans
                  (by rw [abs_toInt_cast]; push_cast; exact le_rfl))
                (abs_finiteVal_bounds sy ey hvy).2 (finiteVal_ne_zero sy ey hvy)
                (finiteVal_sign_iff sy ey hvy)
                (lt_eq_true_iff toVal_one' (toVal_finite true ex qx mx hvx)) hT
            split
            · rename_i z N hex
              obtain ⟨zv, hzv, hzpos, hval, hN0⟩ :=
                powExact?_some ex hvx sy ey hvy (Bool.eq_false_iff.mpr hi) hex
              obtain ⟨ez, qz, mz, hvz, rfl, hzval⟩ := eq_finite_true_of_toVal_pos hzv hzpos
              simp only []
              rw [dite_eq_right (fun h => hN0 (by rw [h, AzInt.toInt_zero])), powIntOrZiv_eq, hzval,
                ← hval]
            · rename_i hex
              exact zivLoopCertified_eq_threshold' p mode _ _
                (by
                  have := not_mem_floatSet_of_irrational p
                    (irrational_of_powExact?_none ex hvx sy ey hvy (Bool.eq_false_iff.mpr hi)
                      hex)
                  rwa [← hxv, ← hyv] at this)
                _ (by unfold powStart zivGuardBits; omega)
                (fun w hw => by
                  obtain ⟨lv, hv, h1', h2', h3', h4', -⟩ :=
                    powApprox_spec false ex hvx (toVal_finite sy ey qy my hvy) ey
                      (abs_finiteVal_bounds sy ey hvy).2 (w := w) (by unfold powStart at hw; omega)
                  simp only [powSign, Bool.false_eq_true, ↓reduceIte, one_mul] at h3' h4'
                  exact ⟨lv, hv, h1', h2', h3', h4'⟩) _


/-! ### `0^y = NaN` for a negative odd integer `y`, and `NaN^0 = 1`

Malachite's `BigExponentFloat` rules: with no negative zero, `0^y` for a negative odd integer
`y` has the two one-sided limits `±∞`, so it is `NaN`. The `…LimPrecRound` functions give `+∞`
there (the value `AzFloat` uses at `+0`). -/

namespace Spec

open Classical in
/-- `NaN` when `P` holds, `v` otherwise. -/
noncomputable def nanIf (P : Prop) (v : Option EReal) : Option EReal := if P then none else v

/-- A negative odd integer. -/
def IsNegOddInt (b : EReal) : Prop := ∃ k : ℤ, Odd k ∧ k < 0 ∧ b = ((k : ℝ) : EReal)

/-- `x^n` with Malachite's `BigExponentFloat` rules: `NaN^0 = 1`, and `0^n = NaN` for a negative
odd `n`. -/
noncomputable def powIntOpt (n : ℤ) : Option EReal → Option EReal
  | none => if n = 0 then some 1 else none
  | some a => nanIf (a = 0 ∧ n < 0 ∧ Odd n) (powInt n a)

end Spec

/-- `NaN` on a decided condition is `NaN` on the specification. -/
theorem nanIf_roundVal {c : Bool} {P : Prop} (h : c = true ↔ P) (p : ℕ) [NeZero p]
    (mode : RoundingMode) (v : Option EReal) :
    (if c = true then ((nan, .eq) : AzBigExpFloat × Ordering) else roundVal p mode v)
      = roundVal p mode (Spec.nanIf P v) := by
  unfold Spec.nanIf
  by_cases hc : c = true
  · rw [ite_eq_left hc, ite_eq_left (h.mp hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (fun hp => hc (h.mpr hp))]

theorem not_isNegOddInt_zero : ¬ Spec.IsNegOddInt 0 := by
  rintro ⟨k, hk, -, h⟩
  have : (k : ℝ) = 0 := by exact_mod_cast (EReal.coe_eq_zero.mp h.symm)
  have hk0 : k = 0 := by exact_mod_cast this
  rw [hk0] at hk
  exact (Int.not_even_iff_odd.mpr hk) ⟨0, rfl⟩

/-- `isNegOddInteger y` says the value of `y` is a negative odd integer. -/
theorem isNegOddInteger_iff (y : AzBigExpFloat) :
    isNegOddInteger y = true ↔ ∃ b, y.toVal = some b ∧ Spec.IsNegOddInt b := by
  cases y with
  | nan => simp [isNegOddInteger, isOddInteger, toVal]
  | infinity s =>
    simp only [isNegOddInteger, isOddInteger, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨b, hb, k, -, -, hk⟩
    cases s <;> simp [toVal] at hb <;> rw [← hb] at hk
    · exact EReal.bot_ne_coe _ hk
    · exact EReal.top_ne_coe _ hk
  | zero =>
    simp only [isNegOddInteger, isOddInteger, Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨b, hb, hn⟩
    simp only [toVal_zero, Option.some.injEq] at hb
    exact not_isNegOddInt_zero (hb ▸ hn)
  | finite s e q m hv =>
    simp only [isNegOddInteger, Bool.and_eq_true, isOddInteger_iff, toVal_finite,
      Option.some.injEq, exists_eq_left', isNegative]
    constructor
    · rintro ⟨⟨k, hk, hkv⟩, hs⟩
      cases s
      · refine ⟨k, hk, ?_, by rw [hkv]⟩
        have := finiteVal_false_neg e hv
        rw [hkv] at this
        exact_mod_cast this
      · simp at hs
    · rintro ⟨k, hk, hk0, hkv⟩
      have hkv' : finiteVal s e m = k := by exact_mod_cast hkv
      refine ⟨⟨k, hk, hkv'⟩, ?_⟩
      cases s
      · rfl
      · have := finiteVal_true_pos e hv
        rw [hkv'] at this
        have : (0 : ℤ) < k := by exact_mod_cast this
        omega

/-- `n` is negative and odd. -/
theorem negOdd_iff (n : AzInt) :
    (!n.sign && n.abs.isOdd) = true ↔ n.toInt < 0 ∧ Odd n.toInt := by
  rw [Bool.and_eq_true, Bool.not_eq_true', abs_isOdd_iff, toNat_abs_eq_natAbs, Int.natAbs_odd]
  constructor
  · rintro ⟨hs, ho⟩
    refine ⟨?_, ho⟩
    have hv : n.toInt = -(n.abs.toNat : ℤ) := by unfold AzInt.toInt; simp [hs]
    have h0 : n.toInt ≠ 0 := fun h => by rw [h] at ho; exact (Int.not_even_iff_odd.mpr ho) ⟨0, rfl⟩
    omega
  · rintro ⟨hneg, ho⟩
    refine ⟨?_, ho⟩
    by_contra hs
    simp only [Bool.not_eq_false] at hs
    have hv : n.toInt = (n.abs.toNat : ℤ) := by unfold AzInt.toInt; simp [hs]
    omega

/-- **`x^n` as Malachite's `BigExponentFloat`**: `NaN^0 = 1`, and `0^n = NaN` for a negative odd
`n`. -/
theorem powIntPrecRound_eq (x : AzBigExpFloat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    powIntPrecRound x n p mode = roundVal p mode (Spec.powIntOpt n.toInt x.toVal) := by
  unfold powIntPrecRound
  cases hxv : x.toVal with
  | none =>
    have hx : x = nan := by cases x <;> simp_all [toVal]
    subst hx
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left (by rfl), powIntLimPrecRound_eq_liftVal, liftVal, toVal_one',
        Option.bind_some]
      simp [Spec.powIntOpt, Spec.powInt, AzInt.toInt]
      rfl
    · have hn' : n.toInt ≠ 0 := fun h =>
        hn (AzInt.toInt_injective (h.trans AzInt.toInt_zero.symm))
      rw [ite_eq_right (by simp [isNaN, hn]), ite_eq_right (by simp [isZero]),
        powIntLimPrecRound_eq_liftVal, liftVal, hxv]
      simp [Spec.powIntOpt, hn']
  | some a =>
    have hnan : x.isNaN = false := by cases x <;> simp_all [toVal, isNaN]
    rw [ite_eq_right (by simp [hnan])]
    have hc : (x.isZero && !n.sign && n.abs.isOdd) = true ↔
        (a = 0 ∧ n.toInt < 0 ∧ Odd n.toInt) := by
      rw [Bool.and_assoc, Bool.and_eq_true, isZero_iff_toVal, hxv, Option.some.injEq, negOdd_iff]
    rw [powIntLimPrecRound_eq_liftVal, liftVal, hxv, Option.bind_some]
    exact nanIf_roundVal hc p mode _

/-- **`x^y` as Malachite's `BigExponentFloat`**: `0^y = NaN` for a negative odd integer `y`. -/
theorem powPrecRound_eq (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    powPrecRound x y p mode
      = roundVal p mode (Spec.nanIf (x.toVal = some 0 ∧ ∃ b, y.toVal = some b ∧ Spec.IsNegOddInt b)
          (Spec.pow x.toVal y.toVal)) := by
  rw [powPrecRound, powLimPrecRound_eq]
  exact nanIf_roundVal (by rw [Bool.and_eq_true, isZero_iff_toVal, isNegOddInteger_iff]) p mode _

end Azurite.AzBigExpFloat
