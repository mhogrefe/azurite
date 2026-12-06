/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.LogBaseFloat
public import Azurite.AzBigExpFloat.LnP1
import all Init.Data.Nat.Power2.Basic

@[expose] public section

/-!
## `log_b (1 + x)` in a float base

`logBaseFloatP1PrecRound x b p mode` is `log_b (1 + x) = ln (1 + x) / ln b` for floats `x` and
`b`, correctly rounded to precision `p` in `mode`, with the comparison against the exact value;
`logBaseFloatP1 x b` rounds to nearest at the precision of `x`.  The working precision starts at
`lnP1Start e p` as `lnP1` does.  For finite `x > −1` (so `1 + x > 0`, and
`1 + x ≠ 1`) and a positive finite base `b ≠ 1`, the odd part and dyadic exponent of `1 + x`
are computed directly from those of `x` (`onePlusDyadic`) and the common-root test
`logBaseFloatExact?` decides exactness (`logBaseFloatP1Exact?`, which first runs the cheap
test `onePlusSkip` so that a huge or tiny `x` never has `1 + x` built in full); otherwise the
certified Ziv loop runs on
`logBaseFloatP1Approx`, the `ln (1 + x)` bracket of `lnP1` divided by the clamped `ln b`
bracket.  The special values are those of `logBaseFloatPrecRound` at `1 + x`: `x = ∞`, `x = 0`
and `x = −1` delegate to it at `∞`, `1` and `0`; `NaN` for `NaN`, `−∞` and `x < −1`; `b = 1`
gives `+∞` for `x > 0` and `−∞` for `−1 < x < 0`.  The specification
`logBaseFloatP1PrecRound_eq_liftVal₂` is in `Equiv/LogBaseFloatP1.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The general case: finite `x > −1` and a positive finite base `b ≠ 1`. -/
def logBaseFloatP1Finite (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (hgt : -1 < finiteVal s e m) (eb : AzInt) {qb : ℕ} {mb : AzNat} (hvb : FiniteValid qb mb)
    (hb1 : finiteVal true eb mb ≠ 1) (p : Nat) [NeZero p] (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match (if mb.isPowerOfTwo then log2P1Pow2Fast? (finite s e q m hv) (eb - 1) p mode
    else none) with
  | some r => r
  | none =>
  match hx : logBaseFloatP1Exact? s (dyadicExp e m) (oddPart m) (dyadicExp eb mb)
      (oddPart mb) with
  | some r => ofAzRatRound r p mode
  | none =>
    zivLoopCertified (logBaseFloatP1Approx (finite s e q m hv) (finite true eb qb mb hvb) eb)
      p mode (lnP1Start e p)
      (logBaseFloatP1Approx_isSome_exists p mode (toVal_finite s e q m hv) hgt eb hvb hb1
        (irrational_of_logBaseFloatP1Exact?_none s e hv hgt eb hvb hb1 hx)
        _ (by have := lnP1Start_ge e p; omega))

/-- Finite `x > −1`: dispatch on the base. -/
def logBaseFloatP1Pos (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (hgt : -1 < finiteVal s e m) (b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match b with
  | nan => (nan, .eq)
  | infinity false => (nan, .eq)
  | finite false _ _ _ _ => (nan, .eq)
  | infinity true => (zero, .eq)
  | zero => (zero, .eq)
  | finite true eb qb mb hvb =>
    if hb1 : eqIEEE (finite true eb qb mb hvb) one = true then (infinity s, .eq)
    else if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      logBaseFloatP1Finite s e hv hgt eb hvb (finiteVal_ne_one_of_not_eqIEEE eb hvb hb1) p mode

/-- `log_b (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0`); for `b = 1` the one-sided limit `±∞`, as for Malachite's `Float`. -/
def logBaseFloatP1LimPrecRound (x b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity false => (nan, .eq)
  | infinity true => logBaseFloatLimPrecRound (infinity true) b p mode
  | zero => logBaseFloatLimPrecRound one b p mode
  | finite true e q m hv =>
    logBaseFloatP1Pos true e hv (by linarith [finiteVal_true_pos e hv]) b p mode
  | finite false e q m hv =>
    if hneg : e.sign = true ∧ e.abs ≠ 0 then
      if eqIEEE (finite false e q m hv) (-one) then logBaseFloatLimPrecRound zero b p mode
      else (nan, .eq)
    else logBaseFloatP1Pos false e hv (finiteVal_false_gt_neg_one e hv hneg) b p mode

/-- `log_b (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact value
(Malachite's `log_base_big_exponent_float_base_1_plus_x_prec_round`): `NaN` for `b = 1`. -/
def logBaseFloatP1PrecRound (x b : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  baseOneToNaN b (logBaseFloatP1LimPrecRound x b p mode)

/-- `log_b (1 + x)` rounded to nearest at the precision of `x`. -/
def logBaseFloatP1 (x b : AzBigExpFloat) : AzBigExpFloat :=
  (logBaseFloatP1PrecRound x b (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
