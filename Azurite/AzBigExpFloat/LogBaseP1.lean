/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.LogBaseBracket
public import Azurite.AzBigExpFloat.Equiv.LogBaseExact
public import Azurite.AzBigExpFloat.LnP1
public import Azurite.AzNat.LogBase2

@[expose] public section

/-!
## `log_b (1 + x)`

`logBaseP1PrecRound x b p mode` is `log_b (1 + x)` for a 64-bit natural base `b ≥ 2` (the
natural-base analogue of C23's `log2P1`), correctly rounded to precision `p` in `mode`, with the
comparison against the exact value; `logBaseP1 x b` rounds to nearest.  The working precision
starts at `lnP1Start e p` as `lnP1` does, so that tiny `x` are resolved.  Exact
cases first: for a power-of-two base `b = 2^k`, `1 + x = 2^j` (`onePlusPow2Exponent?`) gives the
rational `j / k`; otherwise `1 + x = c^r` for the primitive root `c` of `b = c^s` and a positive
integer `x` (`logBaseP1Exact?`) gives `r / s`; both are rounded once (`ofAzRatRound`).  Every
other `x > −1` has an irrational `log_b (1 + x)` and the certified Ziv loop runs on
`logBaseP1Approx`, the `ln (1 + x)` bracket of `lnP1` divided by the bracket of `ln b`.  Special
values as for `lnP1`: `NaN ↦ NaN`, `+∞ ↦ +∞`, `−∞ ↦ NaN`, `0 ↦ 0` exactly, `−1 ↦ −∞`, `NaN`
below `−1` and for the bases `0` and `1`.  The specification `logBaseP1PrecRound_eq_liftVal` is
in `Equiv/LogBaseP1.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The finite case of `logBaseP1PrecRound` for `x > −1`: the exact branches or the Ziv loop. -/
def logBaseP1Finite (b : UInt64) (A : AzBigExpFloat → Nat → Roundable × Roundable)
    (hA : ∀ (p : Nat) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {xv : ℝ},
      x.toVal = some (xv : EReal) → -1 < xv → 2 ≤ b.toNat →
      Irrational (Real.log (1 + xv) / Real.log b.toNat) → ∀ w₀ : Nat, 0 < w₀ →
      ∃ f : Nat, (roundingPossible (A x (w₀ * 2 ^ f)).1 (A x (w₀ * 2 ^ f)).2 p mode).isSome = true)
    (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (hgt : -1 < finiteVal s e m) (hb : 2 ≤ b.toNat) (p : Nat) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match hk : (AzNat.ofNat b.toNat).checkedLogBase2 with
  | some k =>
    match h : onePlusPow2Exponent? (finite s e q m hv) (lnP1Start e p)
      with
    | some j => ofAzRatRound (AzRat.ofAzInts j (AzNat.ofNat k).toAzInt) p mode
    | none =>
      match log2P1Pow2Fast? (finite s e q m hv) (AzNat.ofNat k).toAzInt p mode with
      | some r => r
      | none =>
      zivLoopCertified (A (finite s e q m hv)) p mode
        (lnP1Start e p)
        (hA p mode (toVal_finite s e q m hv) hgt hb
          (irrational_log_div_log_one_add_of_pow2 s e hv hgt b hb hk
            (by have := lnP1Start_ge e p; omega) h)
          _ (by have := lnP1Start_ge e p; omega))
  | none =>
    match hx : logBaseP1Exact? (finite s e q m hv) (AzNat.ofNat b.toNat) with
    | some r => ofAzRatRound r p mode
    | none =>
      zivLoopCertified (A (finite s e q m hv)) p mode
        (lnP1Start e p)
        (hA p mode (toVal_finite s e q m hv) hgt hb
          (AzNat.toNat_ofNat b.toNat ▸
            irrational_of_logBaseP1Exact?_none s e hv (AzNat.ofNat b.toNat)
              (by rw [AzNat.toNat_ofNat]; exact hb)
              (by rw [AzNat.toNat_ofNat]; exact b.toBitVec.isLt)
              ((AzNat.checkedLogBase2_eq_none_iff _).mp hk) hgt hx)
          _ (by have := lnP1Start_ge e p; omega))

/-- `log_b (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` or `b < 2`). -/
def logBaseP1PrecRoundCore (b : UInt64) (A : AzBigExpFloat → Nat → Roundable × Roundable)
    (hA : ∀ (p : Nat) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {xv : ℝ},
      x.toVal = some (xv : EReal) → -1 < xv → 2 ≤ b.toNat →
      Irrational (Real.log (1 + xv) / Real.log b.toNat) → ∀ w₀ : Nat, 0 < w₀ →
      ∃ f : Nat, (roundingPossible (A x (w₀ * 2 ^ f)).1 (A x (w₀ * 2 ^ f)).2 p mode).isSome = true)
    (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hb : b.toNat < 2 then (nan, .eq)
  else
    match x with
    | nan => (nan, .eq)
    | infinity s => if s then (infinity true, .eq) else (nan, .eq)
    | zero => (zero, .eq)
    | finite true e q m hv =>
      if hp : p = 0 then (nan, .eq)
      else
        haveI : NeZero p := ⟨hp⟩
        logBaseP1Finite b A hA true e hv (by linarith [finiteVal_true_pos e hv]) (not_lt.mp hb)
          p mode
    | finite false e q m hv =>
      if hneg : e.sign = true ∧ e.abs ≠ 0 then
        if eqIEEE (finite false e q m hv) (-one) then (infinity false, .eq) else (nan, .eq)
      else if hp : p = 0 then (nan, .eq)
      else
        haveI : NeZero p := ⟨hp⟩
        logBaseP1Finite b A hA false e hv (finiteVal_false_gt_neg_one e hv hneg) (not_lt.mp hb)
          p mode

/-- `log_b (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` or `b < 2`). -/
def logBaseP1PrecRound (x : AzBigExpFloat) (b : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  logBaseP1PrecRoundCore b (fun x w => logBaseP1Approx x b w)
    (@fun p _ mode _ _ hx hx1 hb hirr w₀ hw₀ =>
      logBaseP1Approx_isSome_exists p mode hx hx1 b hb hirr w₀ hw₀)
    x p mode

/-- `log_b (1 + x)` rounded to nearest at the precision of `x`. -/
def logBaseP1 (x : AzBigExpFloat) (b : UInt64) : AzBigExpFloat :=
  (logBaseP1PrecRound x b (x.precision?.getD 1) .Nearest).1

/-- `logBaseP1PrecRound x cb.base p mode` with the constants `cb`; the same result
(`logBaseP1PrecRoundWith_eq_logBaseP1PrecRound`). -/
def logBaseP1PrecRoundWith (cb : LogBaseConsts) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  logBaseP1PrecRoundCore cb.base (logBaseP1ApproxWith cb)
    (@fun p _ mode _ _ hx hx1 hb hirr w₀ hw₀ =>
      logBaseP1ApproxWith_isSome_exists cb p mode hx hx1 hb hirr w₀ hw₀)
    x p mode

/-- `log_{cb.base} (1 + x)` rounded to nearest at the precision of `x`, with the constants `cb`. -/
def logBaseP1With (cb : LogBaseConsts) (x : AzBigExpFloat) : AzBigExpFloat :=
  (logBaseP1PrecRoundWith cb x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
