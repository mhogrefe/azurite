/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.ToString
public import Azurite.AzBigExpFloat.Equiv.Div
public import Azurite.AzBigExpFloat.Equiv.Precision
public import Azurite.AzBigExpFloat.Equiv.Rounding
public import Azurite.AzBigExpFloat.Equiv.OfSci
public import Azurite.AzBigExpFloat.Equiv.Mul
public import Azurite.AzBigExpFloat.Equiv.Compare
public import Azurite.AzRat.Equiv.Order
public import Azurite.AzRat.Equiv.Round
public import Azurite.AzRat.Equiv.Add
public import Azurite.AzRat.Equiv.Sub
public import Azurite.AzRat.Equiv.Conversion
public import Azurite.AzRat.Equiv.LogBase
public import Azurite.Rounding.IntNearest
public import Azurite.AzNat.Equiv.Conversion
public import Azurite.AzNat.Equiv.Mul.Dispatch
public import Azurite.AzNat.Equiv.OfLimbDigits
public import Azurite.AzNat.Equiv.Pow
public import Azurite.AzRat.Equiv.Mul
public import Azurite.AzRat.Equiv.FromSci
public import Azurite.AzRat.Equiv.Pow
public import Azurite.AzRat.Equiv.Unary
public import Azurite.AzRat.Equiv.ToSci
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Correctness of the decimal output

* `SciNumber.toRat_toAzRat`: the computable rational of a well-formed `SciNumber` is its
  specified `value`.
* `searchLeast_pred`, `searchLeast_min`: the binary search returns a precision satisfying the
  predicate, and the least one when the predicate is monotone.
* `toDecimalString_spec`: for a finite nonzero float, the printed string is the `toSci`
  rendering (with the `.0` convention) of a `SciNumber` at the found precision `p`; and whenever
  the round-trip predicate holds at `p` — which it does as soon as it holds at the search's
  upper bound — that number's value converts back to the float at its precision.  The
  mathematical fact that `⌈P · log₁₀ 2⌉ + 2` digits always suffice is not formalized; the
  function checks it at run time and would widen the bound otherwise.
* Huge exponents: `bigSciNumber_eq` (the bracketed digits are `toSciNumber`'s),
  `decimalSciAt_eq` and `decimalRoundTripsAt_eq` (the computed decimal and round-trip test are
  the exact ones, so the statements above hold for every exponent).
-/

namespace Azurite

namespace SciNumber

/-- The digits, read back as an `AzNat`, spell the mantissa. -/
theorem toNat_ofLimbDigits_mantissa (x : SciNumber) (hb : 2 ≤ x.base.toNat)
    (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat) :
    (AzNat.ofLimbDigits x.base x.digits.reverse).toNat = x.mantissa := by
  rw [AzNat.toNat_ofLimbDigits x.base hb _ (fun v hv => by
    rw [Array.toList_reverse, List.map_reverse, List.mem_reverse, List.mem_map] at hv
    obtain ⟨d, hd', rfl⟩ := hv
    exact hd d (Array.mem_toList_iff.mp hd')),
    AzRat.mantissa_eq_ofDigits, Array.toList_reverse, List.map_reverse]

/-- The computable rational agrees with the specified value. -/
theorem toRat_toAzRat (x : SciNumber) (hb : 2 ≤ x.base.toNat)
    (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat) : AzRat.toRat x.toAzRat = x.value := by
  unfold toAzRat value
  have hm := toNat_ofLimbDigits_mantissa x hb hd
  have hv : AzRat.toRat ((AzNat.ofLimbDigits x.base x.digits.reverse).toAzRat *
      x.base.toAzRat.zpow (-x.scale)) = (x.mantissa : ℚ) * (x.base.toNat : ℚ) ^ (-x.scale) := by
    rw [AzRat.toRat_mul, AzRat.toRat_toAzRat, AzRat.toRat_zpow, UInt64.toRat_toAzRat, hm]
  cases x.negative
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hv]
  · simp only [↓reduceIte, AzRat.toRat_neg, hv]
    ring

/-- The value of a well-formed `SciNumber` is its `fraction`, whose denominator is nonzero. -/
theorem value_eq_fraction (x : SciNumber) (hb : 2 ≤ x.base.toNat)
    (hd : ∀ d ∈ x.digits, d.toNat < x.base.toNat) :
    ((x.value : ℚ) : ℝ) = (if !x.negative then 1 else -1) *
        ((x.fraction.1.toNat : ℝ) / (x.fraction.2.toNat : ℝ)) ∧
      x.fraction.2 ≠ 0 := by
  have hm := toNat_ofLimbDigits_mantissa x hb hd
  have hb0 : (0 : ℝ) < x.base.toNat := by exact_mod_cast (show 0 < x.base.toNat by omega)
  have hsign : ((if x.negative then (-1 : ℚ) else 1 : ℚ) : ℝ)
      = (if !x.negative then 1 else -1) := by
    cases x.negative <;> simp
  unfold fraction value
  by_cases hsc : x.scale < 0
  · rw [ite_eq_left hsc]
    have hk : ((-x.scale).toNat : ℤ) = -x.scale := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, one_ne_zero⟩
    have hz : (x.base.toNat : ℝ) ^ (-x.scale) = (x.base.toNat : ℝ) ^ ((-x.scale).toNat) := by
      rw [← zpow_natCast, hk]
    simp only [AzNat.toNat_mul, AzNat.toNat_pow, UInt64.toNat_toAzNat, AzNat.toNat_one, hm]
    push_cast
    rw [hz, hsign]
    ring
  · rw [ite_eq_right hsc]
    have hk : (x.scale.toNat : ℤ) = x.scale := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_⟩
    · have hz : (x.base.toNat : ℝ) ^ (-x.scale) = ((x.base.toNat : ℝ) ^ x.scale.toNat)⁻¹ := by
        rw [zpow_neg, ← zpow_natCast, hk]
      simp only [AzNat.toNat_pow, UInt64.toNat_toAzNat, hm]
      push_cast
      rw [hz, hsign]
      ring
    · intro h
      have := congrArg AzNat.toNat h
      rw [AzNat.toNat_pow, UInt64.toNat_toAzNat, AzNat.toNat_zero] at this
      exact pow_ne_zero _ (by omega) this

end SciNumber

namespace AzBigExpFloat

/-! ### The search -/

theorem searchLeast_pred (pred : Nat → Bool) :
    ∀ (n lo hi : Nat), hi - lo = n → pred hi = true → pred (searchLeast pred lo hi) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn h
    rw [searchLeast]
    dsimp only
    split_ifs with hlt hmid
    · exact ih _ (by omega) lo _ rfl hmid
    · exact ih _ (by omega) _ hi rfl h
    · exact h

theorem le_searchLeast (pred : Nat → Bool) :
    ∀ (n lo hi : Nat), hi - lo = n → lo ≤ hi →
      lo ≤ searchLeast pred lo hi ∧ searchLeast pred lo hi ≤ hi := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlo
    rw [searchLeast]
    dsimp only
    split_ifs with hlt hmid
    · have := ih _ (by omega) lo ((lo + hi) / 2) rfl (by omega)
      omega
    · have := ih _ (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega)
      omega
    · omega

/-- With a monotone predicate, the search returns the least satisfying value at or above `lo`. -/
theorem searchLeast_min (pred : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → pred a = true → pred b = true) :
    ∀ (n lo hi : Nat), hi - lo = n → lo ≤ hi → ∀ q, lo ≤ q → pred q = true →
      searchLeast pred lo hi ≤ q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi hn hlo q hq hpq
    rw [searchLeast]
    dsimp only
    split_ifs with hlt hmid
    · exact ih _ (by omega) lo ((lo + hi) / 2) rfl (by omega) q hq hpq
    · have hq' : (lo + hi) / 2 + 1 ≤ q := by
        by_contra h
        push Not at h
        have := hmono q ((lo + hi) / 2) (by omega) hpq
        rw [this] at hmid
        exact absurd hmid (by decide)
      exact ih _ (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega) q hq' hpq
    · have := le_searchLeast pred (hi - hi) hi hi rfl le_rfl
      omega

theorem searchLeastFromTop_pred (pred : Nat → Bool) :
    ∀ (hi step : Nat), pred hi = true → pred (searchLeastFromTop pred step hi) = true := by
  intro hi
  induction hi using Nat.strong_induction_on with
  | _ hi ih =>
    intro step h
    unfold searchLeastFromTop
    split_ifs with h1 h2
    · exact ih (hi - (step + 1)) (by omega) _ h2
    · exact searchLeast_pred _ _ _ _ rfl h
    · exact searchLeast_pred _ _ _ _ rfl h

theorem le_searchLeastFromTop (pred : Nat → Bool) :
    ∀ (hi step : Nat), 1 ≤ hi →
      1 ≤ searchLeastFromTop pred step hi ∧ searchLeastFromTop pred step hi ≤ hi := by
  intro hi
  induction hi using Nat.strong_induction_on with
  | _ hi ih =>
    intro step h1
    unfold searchLeastFromTop
    split_ifs with hlt hp
    · have := ih (hi - (step + 1)) (by omega) (2 * step + 1) (by omega); omega
    · have := le_searchLeast pred _ (hi - step) hi rfl (by omega); omega
    · exact le_searchLeast pred _ 1 hi rfl h1

theorem searchLeastFromTop_min (pred : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → pred a = true → pred b = true) :
    ∀ (hi step : Nat), 1 ≤ hi → ∀ q, 1 ≤ q → pred q = true →
      searchLeastFromTop pred step hi ≤ q := by
  intro hi
  induction hi using Nat.strong_induction_on with
  | _ hi ih =>
    intro step h1 q hq hpq
    unfold searchLeastFromTop
    split_ifs with hlt hp
    · exact ih (hi - (step + 1)) (by omega) _ (by omega) q hq hpq
    · have hq' : hi - step ≤ q := by
        by_contra hcon
        push Not at hcon
        exact absurd (hmono q (hi - (step + 1)) (by omega) hpq) hp
      exact searchLeast_min pred hmono _ (hi - step) hi rfl (by omega) q hq' hpq
    · exact searchLeast_min pred hmono _ 1 hi rfl h1 q hq hpq

theorem expandUntil_pred (pred : Nat → Bool) (p fuel : Nat) (h : pred p = true) :
    expandUntil pred p fuel = p := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [expandUntil, h]

theorem le_expandUntil (pred : Nat → Bool) (p fuel : Nat) : p ≤ expandUntil pred p fuel := by
  induction fuel generalizing p with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold expandUntil
    split_ifs
    · exact le_rfl
    · exact le_trans (by omega) (ih (2 * p))

/-! ### The predicate -/

theorem decimalRoundTrips_iff (x : AzBigExpFloat) (q : AzRat) (P p : Nat) :
    decimalRoundTrips x q P p = true ↔
      ∃ sn, q.toSciNumber (decimalOptions p) = some sn ∧ ofAzRat sn.toAzRat P = x := by
  unfold decimalRoundTrips
  cases h : q.toSciNumber (decimalOptions p) with
  | none => simp
  | some sn =>
    obtain ⟨hbase, hd, -⟩ := AzRat.toSciNumber_wellFormed q _ sn h
    have hb : 2 ≤ sn.base.toNat := by rw [hbase]; show 2 ≤ (10 : UInt64).toNat; decide
    have hd' : ∀ d ∈ sn.digits, d.toNat < sn.base.toNat := by rw [hbase]; exact hd
    obtain ⟨hval, hden⟩ := SciNumber.value_eq_fraction sn hb hd'
    have hq : (AzRat.toRat sn.toAzRat : ℝ) = (if !sn.negative then 1 else -1) *
        ((sn.fraction.1.toNat : ℝ) / (sn.fraction.2.toNat : ℝ)) := by
      rw [SciNumber.toRat_toAzRat sn hb hd']; exact hval
    simp only
    rw [fst_ofFractionRound _ _ _ hden P .Nearest sn.toAzRat hq]
    simp [ofAzRat, beq_iff_eq]

/-- The round-trip predicate is monotone: a `(p+1)`-digit nearest rounding is at least as
close as the `p`-digit one, so it stays inside the float's rounding interval.  (Stated as the
hypothesis the search needs; its proof is a property of `precisionSet` not yet formalized.) -/
def DecimalMonotone (x : AzBigExpFloat) (q : AzRat) (P : Nat) : Prop :=
  ∀ a b, a ≤ b → decimalRoundTrips x q P a = true → decimalRoundTrips x q P b = true

/-! ### The rendering -/

theorem decimalOptions_valid (p : ℕ) (hp : 0 < p) : (decimalOptions p).valid = true := by
  unfold decimalOptions SciOptions.valid SciSizeOptions.valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨by decide, by decide⟩, by decide⟩, hp.ne'⟩

/-! ### Exponents of any size -/

/-- `toSciNumber` at `p` decimal digits, unfolded to the rounded integer and its tail. -/
theorem toSciNumber_decimal (q : AzRat) (p : ℕ) (hp : 0 < p) (hq : q.num ≠ 0) :
    q.toSciNumber (decimalOptions p) =
      sciOfRounded (decimalOptions p) (!q.sign)
        (AzRat.scaledRound q 10 ((p : ℤ) - 1 - AzRat.floorLogBaseAbs 10 q) .Nearest).1
        ((p : ℤ) - 1 - AzRat.floorLogBaseAbs 10 q) := by
  unfold AzRat.toSciNumber
  rw [decimalOptions_valid p hp]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hq]
  rfl

/-- The sign recorded for a zero rounded integer is irrelevant when it is nonzero. -/
theorem sciOfRounded_neg0 (o : SciOptions) (a b : Bool) (r : AzInt) (sc : ℤ) (hr : r.abs ≠ 0) :
    sciOfRounded o a r sc = sciOfRounded o b r sc := by
  unfold sciOfRounded
  simp only [hr, ↓reduceIte]

open RoundingTarget in
/-- **The bracket of `|x| · 10^s`** encloses it. -/
theorem absScaleBracket_spec (x : AzBigExpFloat) (v : ℝ) (hx : x.toVal = some (v : EReal))
    (s : AzInt) (w : ℕ) [NeZero w] :
    ∃ lv hv : ℝ, (absScaleBracket x s w).1.toVal = some (lv : EReal) ∧
      (absScaleBracket x s w).2.toVal = some (hv : EReal) ∧
      lv ≤ |v| * 10 ^ s.toInt ∧ |v| * 10 ^ s.toInt ≤ hv := by
  set T : ℝ := 10 ^ s.toInt with hT
  have hpow : ∀ mode, powIntLimPrecRound (ofAzNat (AzNat.ofNat 10)) s w mode
      = roundVal w mode (some (T : EReal)) := by
    intro mode
    rw [powIntLimPrecRound_eq_liftVal, liftVal, toVal_ofAzNat, AzNat.toNat_ofNat, Option.bind_some,
      Spec.powInt_coe]
    by_cases h0 : s.toInt = 0
    · rw [ite_eq_left h0, hT, h0, zpow_zero, EReal.coe_one]
    · rw [ite_eq_right h0, ite_eq_right (fun h => by norm_num at h)]
      norm_num [hT]
  obtain ⟨tl, htl, htlr⟩ := roundVal_real w .Floor T
  obtain ⟨th, hth, hthr⟩ := roundVal_real w .Ceiling T
  rw [← hpow] at htl hth
  have habs : x.abs.toVal = some ((|v| : ℝ) : EReal) := by
    rw [toVal_abs, hx, Option.map_some, Option.some.injEq, ← EReal.coe_neg]
    rcases le_total v (-v) with h | h
    · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), abs_of_nonpos (by linarith)]
    · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), abs_of_nonneg (by linarith)]
  have hmul : ∀ (mode : RoundingMode) (t : ℝ) (y : AzBigExpFloat), y.toVal = some (t : EReal) →
      mulPrecRound x.abs y w mode = roundVal w mode (some ((|v| * t : ℝ) : EReal)) := by
    intro mode t y hy
    rw [mulPrecRound_eq_liftVal₂, liftVal₂, habs, Option.bind_some, hy, Option.bind_some,
      Spec.mul_coe_coe]
  obtain ⟨lv, hlv, hlvr⟩ := roundVal_real w .Floor (|v| * tl)
  obtain ⟨hv, hhv, hhvr⟩ := roundVal_real w .Ceiling (|v| * th)
  rw [← hmul .Floor tl _ htl] at hlv
  rw [← hmul .Ceiling th _ hth] at hhv
  have fl : ∀ y : ℝ, (RoundingTarget.round (floatSet w) .Floor y).val ≤ (y : EReal) :=
    fun y => (isGreatest_roundFloor (floatSet w) y).1.2
  have cl : ∀ y : ℝ, (y : EReal) ≤ (RoundingTarget.round (floatSet w) .Ceiling y).val :=
    fun y => (isLeast_roundCeiling (floatSet w) y).1.2
  have htlT : tl ≤ T := EReal.coe_le_coe_iff.mp (htlr ▸ fl T)
  have hTth : T ≤ th := EReal.coe_le_coe_iff.mp (hthr ▸ cl T)
  have hlvN : lv ≤ |v| * tl := EReal.coe_le_coe_iff.mp (hlvr ▸ fl (|v| * tl))
  have hNhv : |v| * th ≤ hv := EReal.coe_le_coe_iff.mp (hhvr ▸ cl (|v| * th))
  have h1 : |v| * tl ≤ |v| * T := mul_le_mul_of_nonneg_left htlT (abs_nonneg v)
  have h2 : |v| * T ≤ |v| * th := mul_le_mul_of_nonneg_left hTth (abs_nonneg v)
  exact ⟨lv, hv, hlv, hhv, by linarith, by linarith⟩

/-- What `decideDigits` checks. -/
theorem decideDigits_spec (a c : AzRat) (p : ℕ) (k : AzInt) (h : decideDigits a c p = some k) :
    (10 : ℚ) ^ (p - 1) ≤ AzRat.toRat a ∧ AzRat.toRat c < 10 ^ p ∧
      (k.toInt : ℚ) - 1 / 2 < AzRat.toRat a ∧ AzRat.toRat c < k.toInt + 1 / 2 := by
  unfold decideDigits at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  cases h
  rw [AzRat.le_iff_toRat_le, AzRat.toRat_toAzRat, AzNat.toNat_pow, AzNat.toNat_ofNat] at h1
  rw [AzRat.lt_iff_toRat_lt, AzRat.toRat_toAzRat, AzNat.toNat_pow, AzNat.toNat_ofNat] at h2
  rw [AzRat.lt_iff_toRat_lt] at h3 h4
  simp only [AzRat.toRat_add, AzRat.toRat_sub, AzRat.toRat_one, AzRat.toRat_toAzRat_int] at h3 h4
  push_cast at h1 h2
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- **The checked digits**: the scaled value `t = |x| · 10^(p−1−L)` has `p` digits before the
point and `k` is its nearest integer, at distance below `1/2`. -/
theorem bigDecimalDigits_spec (x : AzBigExpFloat) (v : ℝ) (hx : x.toVal = some (v : EReal))
    (p : ℕ) (L : ℤ) (k : AzInt) (h : bigDecimalDigits? x p = some (L, k)) :
    (10 : ℝ) ^ (p - 1) ≤ |v| * 10 ^ ((p : ℤ) - 1 - L) ∧ |v| * 10 ^ ((p : ℤ) - 1 - L) < 10 ^ p ∧
      |(|v| * 10 ^ ((p : ℤ) - 1 - L)) - k.toInt| < 1 / 2 := by
  cases x with
  | finite s0 e0 P0 m0 hv0 =>
    simp only [bigDecimalDigits?] at h
    split at h
    · rename_i L' w _
      split_ifs at h with hw
      have : NeZero w := ⟨hw⟩
      split at h
      · rename_i a c ha hc
        obtain ⟨k', hk', hLk⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hLk
        obtain ⟨rfl, rfl⟩ := hLk
        obtain ⟨lv, hv, hl, hh, h1, h2⟩ :=
          absScaleBracket_spec (finite s0 e0 P0 m0 hv0) v hx (AzInt.ofInt ((p : ℤ) - 1 - L')) w
        rw [AzInt.toInt_ofInt] at h1 h2
        have hla := toVal_of_toAzRat? _ a ha
        have hca := toVal_of_toAzRat? _ c hc
        rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hla
        rw [hh, Option.some.injEq, EReal.coe_eq_coe_iff] at hca
        obtain ⟨d1, d2, d3, d4⟩ := decideDigits_spec a c p k' hk'
        have e1 : (10 : ℝ) ^ (p - 1) ≤ (AzRat.toRat a : ℝ) := by exact_mod_cast d1
        have e2 : (AzRat.toRat c : ℝ) < 10 ^ p := by exact_mod_cast d2
        have e3 : (k'.toInt : ℝ) - 1 / 2 < (AzRat.toRat a : ℝ) := by
          have h' := (Rat.cast_lt (K := ℝ)).mpr d3; push_cast at h'; linarith
        have e4 : (AzRat.toRat c : ℝ) < k'.toInt + 1 / 2 := by
          have h' := (Rat.cast_lt (K := ℝ)).mpr d4; push_cast at h'; linarith
        rw [← hla] at e1 e3
        rw [← hca] at e2 e4
        exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · simp at h
    · simp at h
  | nan => simp [bigDecimalDigits?] at h
  | infinity _ => simp [bigDecimalDigits?] at h
  | zero => simp [bigDecimalDigits?] at h

/-- `⌊log₁₀ r⌋ = L` from `10^(p−1) ≤ r · 10^(p−1−L) < 10^p`. -/
theorem int_log_ten_eq (r : ℝ) (hr : 0 < r) (p : ℕ) (hp : 0 < p) (L : ℤ)
    (h1 : (10 : ℝ) ^ (p - 1) ≤ r * 10 ^ ((p : ℤ) - 1 - L))
    (h2 : r * 10 ^ ((p : ℤ) - 1 - L) < 10 ^ p) : Int.log 10 r = L := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hz1 : (10 : ℝ) ^ (p - 1) = 10 ^ ((p : ℤ) - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have hz2 : (10 : ℝ) ^ p = 10 ^ ((p : ℤ)) := (zpow_natCast _ _).symm
  have hpos : (0 : ℝ) < 10 ^ ((p : ℤ) - 1 - L) := zpow_pos h10 _
  have hlo : (10 : ℝ) ^ L ≤ r := by
    have : (10 : ℝ) ^ L * 10 ^ ((p : ℤ) - 1 - L) = 10 ^ ((p : ℤ) - 1) := by
      rw [← zpow_add₀ h10.ne']; congr 1; ring
    rw [hz1, ← this] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have hhi : r < (10 : ℝ) ^ (L + 1) := by
    have : (10 : ℝ) ^ (L + 1) * 10 ^ ((p : ℤ) - 1 - L) = 10 ^ ((p : ℤ)) := by
      rw [← zpow_add₀ h10.ne']; congr 1; ring
    rw [hz2, ← this] at h2
    exact lt_of_mul_lt_mul_right h2 hpos.le
  have hb : 1 < (10 : ℕ) := by norm_num
  apply le_antisymm
  · have := (Int.lt_zpow_iff_log_lt hb hr).mp (by exact_mod_cast hhi)
    omega
  · exact (Int.zpow_le_iff_le_log hb hr).mp (by exact_mod_cast hlo)

/-- An `AzInt` with a nonzero value has a nonzero magnitude. -/
theorem abs_ne_zero_of_toInt_ne_zero (z : AzInt) (h : z.toInt ≠ 0) : z.abs ≠ 0 := by
  intro h0
  apply h
  unfold AzInt.toInt
  rw [h0, AzNat.toNat_zero]
  split_ifs <;> rfl

/-- **The digits found for a huge exponent are `toSciNumber`'s.** -/
theorem bigSciNumber_eq (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q) (p : ℕ)
    (sn : SciNumber) (h : bigSciNumber? x p = some sn) :
    q.toSciNumber (decimalOptions p) = some sn := by
  unfold bigSciNumber? at h
  split_ifs at h with hp0
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  split at h
  · rename_i s L k hs hd
    have hxv := toVal_of_toAzRat? x q hq
    obtain ⟨b1, b2, b3⟩ := bigDecimalDigits_spec x _ hxv p L k hd
    set v : ℝ := (AzRat.toRat q : ℝ) with hvdef
    -- the sign of the value is `s`
    have hsign : (s = true → 0 < v) ∧ (s = false → v < 0) := by
      cases x with
      | finite s' e P m hvm =>
        simp only [sign?, Option.some.injEq] at hs
        subst hs
        rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hxv
        rw [← hxv]
        cases s'
        · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
          rw [finiteVal_false]; linarith [finiteVal_true_pos e hvm]
        · exact ⟨fun _ => finiteVal_true_pos e hvm, fun h => absurd h (by simp)⟩
      | _ => simp [bigDecimalDigits?] at hd
    have hv0 : v ≠ 0 := by
      cases s
      · exact (hsign.2 rfl).ne
      · exact (hsign.1 rfl).ne'
    have hqn : q.num ≠ 0 := fun h0 => hv0 ((AzRat.toRat_eq_zero_iff q).mpr h0)
    have h10 : (10 : UInt64).toNat = 10 := rfl
    -- the decimal exponent
    have hL : AzRat.floorLogBaseAbs 10 q = L := by
      rw [AzRat.floorLogBaseAbs_eq 10 (by rw [h10]; norm_num) q hqn, h10]
      exact int_log_ten_eq |v| (abs_pos.mpr hv0) p hp L b1 b2
    -- the rounded integer
    set r : AzInt := if s then k else -k with hrdef
    have hrv : |v * 10 ^ ((p : ℤ) - 1 - L) - (r.toInt : ℝ)| < 1 / 2 := by
      cases s
      · have hvn := hsign.2 rfl
        rw [abs_of_neg hvn] at b3
        simp only [hrdef, Bool.false_eq_true, ↓reduceIte, AzInt.toInt_neg, Int.cast_neg]
        rw [show v * 10 ^ ((p : ℤ) - 1 - L) - -(k.toInt : ℝ)
            = -(-v * 10 ^ ((p : ℤ) - 1 - L) - k.toInt) by ring, abs_neg]
        exact b3
      · have hvp := hsign.1 rfl
        rw [abs_of_pos hvp] at b3
        simpa [hrdef] using b3
    have hr : (AzRat.scaledRound q 10 ((p : ℤ) - 1 - L) .Nearest).1 = r := by
      apply AzInt.toInt_injective
      have h1 := AzRat.toInt_scaledRound q 10 (by rw [h10]; norm_num) ((p : ℤ) - 1 - L) .Nearest
      rw [h10, ← RoundingTarget.toInt_spec,
        RoundingTarget.toInt_round_nearest_eq_of_abs_lt (by push_cast; exact hrv)] at h1
      exact_mod_cast EReal.coe_eq_coe_iff.mp h1
    have hk0 : r.toInt ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, sub_zero] at hrv
      have hp1 : (1 : ℝ) ≤ 10 ^ (p - 1) := one_le_pow₀ (by norm_num)
      have : |v * 10 ^ ((p : ℤ) - 1 - L)| = |v| * 10 ^ ((p : ℤ) - 1 - L) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 10) _)]
      linarith
    rw [toSciNumber_decimal q p hp hqn, hL, hr,
      sciOfRounded_neg0 _ _ _ _ _ (abs_ne_zero_of_toInt_ne_zero r hk0)]
    exact h
  · simp at h

/-- The decimal computed at `p` digits is `toSciNumber`'s, for every exponent. -/
theorem decimalSciAt_eq (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q) (p : ℕ) :
    decimalSciAt x p = q.toSciNumber (decimalOptions p) := by
  unfold decimalSciAt
  split
  · rename_i sn hsn
    split_ifs at hsn
    exact (bigSciNumber_eq x q hq p sn hsn).symm
  · rw [hq]; rfl

/-- The huge-exponent round-trip test agrees with the exact one. -/
theorem sciRoundTrips_eq (x : AzBigExpFloat) (sn : SciNumber) (P : ℕ) (hP : 0 < P)
    (hd : ∀ d ∈ sn.digits, d.toNat < sn.base.toNat) (hb : 2 ≤ sn.base.toNat) :
    sciRoundTrips x sn P =
      ((ofFractionRound (!sn.negative) sn.fraction.1 sn.fraction.2 P .Nearest).1 == x) := by
  have : NeZero P := ⟨hP.ne'⟩
  unfold sciRoundTrips
  simp only
  split_ifs with hbig
  · obtain ⟨hbig1, hb10⟩ := Bool.and_eq_true_iff.mp hbig
    have hb10' : sn.base = 10 := by simpa using hb10
    obtain ⟨hval, hden⟩ := SciNumber.value_eq_fraction sn hb hd
    have hq : (AzRat.toRat sn.toAzRat : ℝ) = (if !sn.negative then 1 else -1) *
        ((sn.fraction.1.toNat : ℝ) / (sn.fraction.2.toNat : ℝ)) := by
      rw [SciNumber.toRat_toAzRat sn hb hd]; exact hval
    rw [fst_ofFractionRound _ _ _ hden P .Nearest sn.toAzRat hq, ofAzRatRound_eq_ofEReal,
      ofSciRound_eq, fst_roundVal, ofVal_some]
    congr 3
    rw [SciNumber.toRat_toAzRat sn hb hd, SciNumber.toNat_ofLimbDigits_mantissa sn hb hd]
    unfold SciNumber.value
    rw [hb10']
    cases sn.negative <;> simp
  · rfl

/-- **The computed round-trip test is the exact one** at every digit count. -/
theorem decimalRoundTripsAt_eq (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q)
    (P : ℕ) (hP : 0 < P) : decimalRoundTripsAt x P = decimalRoundTrips x q P := by
  funext p
  unfold decimalRoundTripsAt decimalRoundTrips
  rw [decimalSciAt_eq x q hq p]
  cases h : q.toSciNumber (decimalOptions p) with
  | none => rfl
  | some sn =>
    obtain ⟨hbase, hd, -⟩ := AzRat.toSciNumber_wellFormed q _ sn h
    have hb : 2 ≤ sn.base.toNat := by rw [hbase]; show 2 ≤ (10 : UInt64).toNat; decide
    have hd' : ∀ d ∈ sn.digits, d.toNat < sn.base.toNat := by rw [hbase]; exact hd
    exact sciRoundTrips_eq x sn P hP hd' hb

/-- If the round-trip predicate holds at the search's upper bound, it holds at the precision
found. -/
theorem decimalRoundTrips_shortest (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q)
    (P : ℕ)
    (hP : x.precision? = some P)
    (hhi : decimalRoundTrips x q P (P * 30103 / 100000 + 2) = true) :
    decimalRoundTrips x q P (shortestDecimalPrecision x) = true := by
  unfold shortestDecimalPrecision
  rw [hP]
  simp only
  rw [decimalRoundTripsAt_eq x q hq P (pos_of_precision?_eq_some x P hP),
    expandUntil_pred _ _ _ hhi]
  exact searchLeastFromTop_pred _ _ _ hhi

theorem shortestDecimalPrecision_pos (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q)
    (P : ℕ) (hP : x.precision? = some P) : 0 < shortestDecimalPrecision x := by
  unfold shortestDecimalPrecision
  rw [hP]
  simp only
  rw [decimalRoundTripsAt_eq x q hq P (pos_of_precision?_eq_some x P hP)]
  have h1 : 1 ≤ expandUntil (decimalRoundTrips x q P) (P * 30103 / 100000 + 2) 64 :=
    le_trans (by omega) (le_expandUntil _ _ _)
  exact (le_searchLeastFromTop _ _ _ h1).1

/-- For a finite nonzero float the output is the `toSci` rendering of a `SciNumber` at the found
precision, and if the round-trip predicate holds there (as it does whenever it holds at the
search's upper bound, `decimalRoundTrips_shortest`), that number's value converts back to the
float. -/
theorem toDecimalString_spec (x : AzBigExpFloat) (q : AzRat) (hq : x.toAzRat? = some q) (P : ℕ)
    (hP : x.precision? = some P) :
    ∃ sn : SciNumber,
      q.toSciNumber (decimalOptions (shortestDecimalPrecision x)) = some sn ∧
      toDecimalString x = String.ofList (ensurePoint (sn.toString {}).toList) ∧
      (decimalRoundTrips x q P (shortestDecimalPrecision x) = true →
        ofAzRat sn.toAzRat P = x) := by
  have hpos := shortestDecimalPrecision_pos x q hq P hP
  have hvalid := decimalOptions_valid _ hpos
  have : Fact (1 < (decimalOptions (shortestDecimalPrecision x)).base.toNat) :=
    ⟨by show (1 : ℕ) < (10 : UInt64).toNat; decide⟩
  have : NeZero (shortestDecimalPrecision x) := ⟨hpos.ne'⟩
  obtain ⟨sn, hsn, -⟩ := AzRat.toSciNumber_value_precision q
    (decimalOptions (shortestDecimalPrecision x)) hvalid (shortestDecimalPrecision x) rfl
  refine ⟨sn, hsn, ?_, ?_⟩
  · cases x with
    | nan => simp [precision?] at hP
    | infinity _ => simp [precision?] at hP
    | zero => simp [precision?] at hP
    | finite s e p m hv =>
      show (toDecimalAt (finite s e p m hv) (shortestDecimalPrecision (finite s e p m hv))).getD ""
        = _
      unfold toDecimalAt
      rw [decimalSciAt_eq _ q hq, hsn]
      rfl
  · intro hrt
    rw [decimalRoundTrips_iff] at hrt
    obtain ⟨sn', hsn', h⟩ := hrt
    rw [hsn] at hsn'
    cases hsn'
    exact h

end AzBigExpFloat

end Azurite
