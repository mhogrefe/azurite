/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.LogBase
public import Azurite.AzBigExpFloat.Equiv.LogBaseFloat
public import Azurite.AzBigExpFloat.Equiv.LogBasePow2
public import Azurite.AzBigExpFloat.Equiv.LogBasePow2Rat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatBase
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatFloat
public import Azurite.AzBigExpFloat.Equiv.LogBaseRatRat
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.Gudermannian

@[expose] public section

/-!
# The bases of the complex logarithms

A `LogBaseKind` is one of the four kinds of bases of the real logarithms: a 64-bit natural number, a power of two, a float, and a rational number.  Its
value is `β`, and it is a base (`ok`) if `β > 0` and `β ≠ 1`.  For a base

* `ofFloat x` and `ofRat q` are `log_β x` and `log_β q`, correctly rounded, by the real functions of that kind (`ofFloat_eq`, `ofRat_eq`);
* `ln` is `ln β`, correctly rounded (`ln_eq`), and `below` tells whether `β < 1` (`below_iff`).

`limit` tells whether `β` is `0` or `∞`, where the logarithms are `0`, as for the real functions.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- A base of logarithms. -/
inductive LogBaseKind where
  /-- A natural number. -/
  | nat (b : UInt64)
  /-- The number `2^k`. -/
  | pow2 (k : AzInt)
  /-- A float. -/
  | float (b : AzBigExpFloat)
  /-- A rational number. -/
  | rat (b : AzRat)

namespace LogBaseKind

/-- Is `β > 0`, finite and not `1`? -/
def ok : LogBaseKind → Bool
  | nat b => decide (2 ≤ b.toNat)
  | pow2 k => decide (k ≠ 0)
  | float b => b.isFinite && lt .zero b && !eqIEEE b .one
  | rat b => b.sign && decide (b.num ≠ 0) && decide (b ≠ 1)

/-- Is `β` equal to `0` or `∞`? -/
def limit : LogBaseKind → Bool
  | float b => b.isZero || (b.isInfinite && !b.isNegative)
  | rat b => decide (b.num = 0)
  | _ => false

/-- `log_β x` for a float `x`. -/
def ofFloat (B : LogBaseKind) (x : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match B with
  | nat b => AzBigExpFloat.logBasePrecRound x b p mode
  | pow2 k => AzBigExpFloat.logBasePow2PrecRound x k p mode
  | float b => AzBigExpFloat.logBaseFloatPrecRound x b p mode
  | rat b => AzBigExpFloat.logBaseRatBasePrecRound x b p mode

/-- `log_β q` for a rational `q`. -/
def ofRat (B : LogBaseKind) (q : AzRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match B with
  | nat b => AzBigExpFloat.logBaseRatPrecRound q b p mode
  | pow2 k => AzBigExpFloat.logBasePow2RatPrecRound q k p mode
  | float b => AzBigExpFloat.logBaseRatFloatPrecRound q b p mode
  | rat b => AzBigExpFloat.logBaseRatRatPrecRound q b p mode

/-- `ln β`. -/
def ln (B : LogBaseKind) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match B with
  | nat b => AzBigExpFloat.lnPrecRound (.ofAzNat b.toAzNat) p mode
  | pow2 k => AzBigExpFloat.lnPrecRound (.powerOf2 k) p mode
  | float b => AzBigExpFloat.lnPrecRound b p mode
  | rat b => AzBigExpFloat.lnRatPrecRound b p mode

/-- Is `β < 1`? -/
def below : LogBaseKind → Bool
  | nat _ => false
  | pow2 k => !k.sign
  | float b => lt b .one
  | rat b => decide (b < 1)

/-- The value `β` of a finite base. -/
noncomputable def val : LogBaseKind → ℝ
  | nat b => b.toNat
  | pow2 k => 2 ^ k.toInt
  | float b => fval b
  | rat b => (AzRat.toRat b : ℚ)

variable {B : LogBaseKind}

theorem float_ok {b : AzBigExpFloat} (h : (float b).ok = true) : b.isFinite = true ∧ 0 < fval b ∧ fval b ≠ 1 := by
  unfold ok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb := toVal_of_isFinite h1
  refine ⟨h1, (lt_eq_true_iff toVal_zero_real hb).mp h2, fun h => ?_⟩
  unfold eqIEEE at h3
  rw [partialCompare_eq, hb, toVal_one', h] at h3
  simp at h3

theorem rat_ok {b : AzRat} (h : (rat b).ok = true) : 0 < AzRat.toRat b ∧ AzRat.toRat b ≠ 1 := by
  unfold ok at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
  exact ⟨toRat_pos_of_sign b h.1.1 h.1.2, fun h' => h.2 (AzRat.toRat_injective (h'.trans AzRat.toRat_one.symm))⟩

/-- The value of a base is rational, positive and not `1`. -/
theorem val_spec (h : B.ok = true) : ∃ q : ℚ, B.val = q ∧ 0 < q ∧ q ≠ 1 := by
  cases B with
  | nat b =>
    have h2 : 2 ≤ b.toNat := of_decide_eq_true h
    exact ⟨b.toNat, by unfold val; push_cast; rfl, by exact_mod_cast (by omega : 0 < b.toNat), by exact_mod_cast (by omega : b.toNat ≠ 1)⟩
  | pow2 k =>
    have hk : k ≠ 0 := of_decide_eq_true h
    have hk' : k.toInt ≠ 0 := toInt_ne_zero_of_ne_zero hk
    exact ⟨2 ^ k.toInt, by unfold val; push_cast; rfl, by positivity, fun h1 => hk' ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h1)⟩
  | float b =>
    obtain ⟨h1, h2, h3⟩ := float_ok h
    obtain ⟨q, hq⟩ := exists_rat_fval h1
    exact ⟨q, hq, by rw [hq] at h2; exact_mod_cast h2, by rw [hq] at h3; exact_mod_cast h3⟩
  | rat b => exact ⟨_, rfl, rat_ok h⟩

theorem val_pos (h : B.ok = true) : 0 < B.val ∧ B.val ≠ 1 := by
  obtain ⟨q, h1, h2, h3⟩ := val_spec h
  rw [h1]; exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem log_val_ne_zero (h : B.ok = true) : Real.log B.val ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (val_pos h).1 (val_pos h).2

section

variable (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem logb_two_div (k : ℤ) (r : ℝ) : Real.logb 2 r / k = Real.log r / Real.log (2 ^ k : ℝ) := by
  unfold Real.logb
  rw [Real.log_zpow, div_div, mul_comm]

theorem logBaseFloatStrict_coe {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≠ 1) :
    Spec.logBaseFloatStrict (a : EReal) (b : EReal) = some ((Real.log a / Real.log b : ℝ) : EReal) := by
  have h1 : (b : EReal) ≠ 1 := by exact_mod_cast hb1
  have h2 : ¬((a : EReal) < 0 ∨ (b : EReal) < 0) := by push Not; exact ⟨by exact_mod_cast ha.le, by exact_mod_cast hb.le⟩
  have h3 : ¬((b : EReal) = ⊤ ∨ (b : EReal) = 0) := by push Not; exact ⟨EReal.coe_ne_top _, by exact_mod_cast hb.ne'⟩
  unfold Spec.logBaseFloatStrict Spec.logBaseFloat
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right (EReal.coe_ne_top _),
    ite_eq_right (by exact_mod_cast ha.ne'), EReal.toReal_coe, EReal.toReal_coe]

/-- **`ofFloat` is `log_β x`.** -/
theorem ofFloat_eq (h : B.ok = true) {x : AzBigExpFloat} {v : ℝ} (hx : x.toVal = some (v : EReal)) (hv : 0 < v) :
    B.ofFloat x p mode = roundVal p mode (some ((Real.log v / Real.log B.val : ℝ) : EReal)) := by
  cases B with
  | nat b =>
    have h2 : 2 ≤ b.toNat := of_decide_eq_true h
    unfold ofFloat val
    dsimp only
    rw [logBasePrecRound_eq_liftVal x b h2, liftVal, hx, Option.bind_some, Spec.logBase_coe _ h2 _ hv]
  | pow2 k =>
    unfold ofFloat val
    dsimp only
    rw [logBasePow2PrecRound_eq_liftVal x k (of_decide_eq_true h), liftVal, hx, Option.bind_some, Spec.logBasePow2_coe _ _ hv, logb_two_div]
  | float b =>
    obtain ⟨h1, h2, h3⟩ := float_ok h
    unfold ofFloat val
    dsimp only
    rw [logBaseFloatPrecRound_eq_liftVal₂, liftVal₂, hx, toVal_of_isFinite h1, Option.bind_some, Option.bind_some, logBaseFloatStrict_coe hv h2 h3]
  | rat b =>
    obtain ⟨h1, h2⟩ := rat_ok h
    unfold ofFloat val
    dsimp only
    rw [logBaseRatBasePrecRound_eq, hx, Option.bind_some, logBaseFloatStrict_coe hv (by exact_mod_cast h1) (by exact_mod_cast h2)]

/-- **`ofRat` is `log_β q`.** -/
theorem ofRat_eq (h : B.ok = true) {q : AzRat} (hq : 0 < (AzRat.toRat q : ℝ)) :
    B.ofRat q p mode = roundVal p mode (some ((Real.log (AzRat.toRat q : ℝ) / Real.log B.val : ℝ) : EReal)) := by
  cases B with
  | nat b =>
    have h2 : 2 ≤ b.toNat := of_decide_eq_true h
    unfold ofRat val
    dsimp only
    rw [logBaseRatPrecRound_eq q b h2, Spec.logBase_coe _ h2 _ hq]
  | pow2 k =>
    unfold ofRat val
    dsimp only
    rw [logBasePow2RatPrecRound_eq q k (of_decide_eq_true h), Spec.logBasePow2_coe _ _ hq, logb_two_div]
  | float b =>
    obtain ⟨h1, h2, h3⟩ := float_ok h
    unfold ofRat val
    dsimp only
    rw [logBaseRatFloatPrecRound_eq, toVal_of_isFinite h1, Option.bind_some, logBaseFloatStrict_coe hq h2 h3]
  | rat b =>
    obtain ⟨h1, h2⟩ := rat_ok h
    unfold ofRat val
    dsimp only
    rw [logBaseRatRatPrecRound_eq, logBaseFloatStrict_coe hq (by exact_mod_cast h1) (by exact_mod_cast h2)]

/-- **`ln` is `ln β`.** -/
theorem ln_eq (h : B.ok = true) : B.ln p mode = roundVal p mode (some ((Real.log B.val : ℝ) : EReal)) := by
  have key : ∀ {x : AzBigExpFloat} {v : ℝ}, x.toVal = some (v : EReal) → 0 < v →
      AzBigExpFloat.lnPrecRound x p mode = roundVal p mode (some ((Real.log v : ℝ) : EReal)) := fun {x v} hx hv => by
    rw [lnPrecRound_eq_liftVal, liftVal, hx, Option.bind_some, Spec.log_coe _ hv]
  have h0 := (val_pos h).1
  cases B with
  | nat b =>
    refine key ?_ h0
    rw [toVal_ofAzNat, UInt64.toNat_toAzNat]; rfl
  | pow2 k => exact key (toVal_powerOf2 k) h0
  | float b => exact key (toVal_of_isFinite (float_ok h).1) h0
  | rat b =>
    show AzBigExpFloat.lnRatPrecRound b p mode = _
    have h1 : (0 : ℝ) < ((AzRat.toRat b : ℚ) : ℝ) := h0
    rw [lnRatPrecRound_eq, Spec.log_coe _ h1]; rfl

end

/-- **`below` is `β < 1`.** -/
theorem below_iff (h : B.ok = true) : B.below = true ↔ B.val < 1 := by
  cases B with
  | nat b =>
    have h2 : 2 ≤ b.toNat := of_decide_eq_true h
    have : (2 : ℝ) ≤ b.toNat := by exact_mod_cast h2
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h' => by unfold val at h'; linarith⟩
  | pow2 k =>
    have hk : k ≠ 0 := of_decide_eq_true h
    unfold val
    rw [zpow_lt_one_iff_right₀ (by norm_num), show (pow2 k).below = !k.sign from rfl, sign_eq_decide_pos_toInt k hk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (toInt_ne_zero_of_ne_zero hk), le_of_lt⟩
  | float b => exact lt_eq_true_iff (toVal_of_isFinite (float_ok h).1) toVal_one'
  | rat b =>
    have h1 : (rat b).below = true ↔ b < 1 := decide_eq_true_iff
    rw [h1, AzRat.lt_iff_toRat_lt, AzRat.toRat_one]
    exact (Rat.cast_lt (K := ℝ)).symm.trans (by rw [Rat.cast_one]; rfl)

end LogBaseKind

end Azurite.AzComplexBigExpFloat
