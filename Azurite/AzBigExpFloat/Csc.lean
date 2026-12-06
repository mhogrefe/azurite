/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.CscBracket
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The cosecant

`csc x = 1 / sin x`, correctly rounded to precision `p` in every mode with the comparison against
the exact value:

* `cscPrecRound x p mode`, `csc x` — a float `x`;
* `cscRatPrecRound q p mode`, `cscRat q p` — an `AzRat` `q`;
* `cscWithPeriodPrecRound x u p mode`, `cscWithPeriod x u` — `csc (2π x / u)` for a float `x`
  and a `UInt64` period `u`; `cscRatWithPeriodPrecRound q u p mode`, `cscRatWithPeriod q u p`
  for an `AzRat` `q`;
* `cscPiPrecRound`, `cscPi`, `cscPiRatPrecRound`, `cscPiRat` — `csc (π x)`, the period-`2` cases.

Each is a certified Ziv loop (`zivLoopCertified`, no fuel) on the reciprocal of a sine bracket
(`AzBigExpFloat/CscBracket.lean`), preceded by a tiny-argument test (`cscTinyCore?`:
`1/a < csc a ≤ 1/a + a`), since next to `0` the cosecant is large and the sine bracket would
need about `|e|` extra bits.

**Poles.**  `cscLimPrecRound 0 = +∞` (the zero of AzBigExpFloat is unsigned), exactly, at
every precision, and `cscPrecRound` gives `NaN` at every pole.  With a period, the argument is
reduced exactly to `r ∈ [0, 1)` and `cscPeriodCore` decides by the reduced denominator of `r`
(Niven's theorem for the sine):

* `1, 2` (`x/u` a multiple of `1/2`): a pole; the result is exactly `±∞` **with the sign of
  `x`** — the sine there is a zero carrying that sign, and the cosecant is its reciprocal, which
  keeps the function odd;
* `4`: exactly `±1`; `12`: exactly `±2`;
* otherwise the value is irrational and the loop runs.

A nonzero float or rational is never a pole of `csc` itself (`sin x` is irrational).

Special values: `u = 0` gives `NaN`; `csc NaN = csc (±∞) = NaN`; `p = 0` gives `NaN` unless the
argument is `0`.
-/

namespace Azurite.AzBigExpFloat

/-- `csc x` rounded to precision `p` with `mode`, and the comparison with the exact value
(`+∞` for `x = 0`; `(nan, .eq)` for `p = 0` otherwise). -/
def cscLimPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity _ => (nan, .eq)
  | zero => (infinity true, .eq)
  | finite s e q m hv =>
    if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match cscTiny? s (finite s e q m hv) e p mode with
      | some r => r
      | none =>
        zivLoopCertified (cscApprox (!s) (finite s e q m hv) e) p mode
            (p + zivGuardBits + tinyExtra e)
          (cscApprox_isSome_exists p mode (!s) (toVal_finite s e q m hv)
            (finiteVal_ne_zero s e hv) (abs_finiteVal_bounds s e hv).2
                (p + zivGuardBits + tinyExtra e)
            (by unfold zivGuardBits; omega))

/-- `cscLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_prec_round`). -/
def cscPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscLimPrecRound x p mode)

/-- `csc x` rounded to nearest at the precision of `x`. -/
def csc (x : AzBigExpFloat) : AzBigExpFloat := (cscPrecRound x (x.precision?.getD 1) .Nearest).1

/-- `csc q` for an `AzRat` `q`, rounded to precision `p` with `mode`, and the comparison with
the exact value (`+∞` for `q = 0`; `(nan, .eq)` for `p = 0` otherwise). -/
def cscRatLimPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h0 : q.num = 0 then (infinity true, .eq)
  else if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    match cscTinyRat? q p mode with
    | some r => r
    | none =>
      zivLoopCertified (cscRatApprox q) p mode (p + zivGuardBits + ratTinyExtra q)
        (cscRatApprox_isSome_exists p mode q h0 (p + zivGuardBits + ratTinyExtra q)
          (by unfold zivGuardBits; omega))

/-- `cscRatLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_rational_prec_round`). -/
def cscRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscRatLimPrecRound q p mode)

/-- `csc q` rounded to nearest at precision `p`. -/
def cscRat (q : AzRat) (p : Nat) : AzBigExpFloat := (cscRatPrecRound q p .Nearest).1

/-- `± csc (2πr)` for a reduced rational `r ∈ [0, 1)` (`neg`: the sign is negative), rounded to
precision `p` with `mode`: the signed infinity for the denominators `1, 2` (the poles), `±1` for
`4`, `±2` for `12`, and otherwise the certified Ziv loop. -/
def cscPeriodCore (neg : Bool) (r : AzRat)
    (hr : 0 ≤ ((AzRat.toRat r : ℚ) : ℝ) ∧ ((AzRat.toRat r : ℚ) : ℝ) < 1) (p : Nat) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h1 : r.den = AzNat.ofNat 1 then (infinity (!neg), .eq)
  else if h2 : r.den = AzNat.ofNat 2 then (infinity (!neg), .eq)
  else if h4 : r.den = AzNat.ofNat 4 then
    setPrecRound (signedPow2 (neg != decide (r.num = AzNat.ofNat 1)) 0) p mode
  else if h12 : r.den = AzNat.ofNat 12 then
    setPrecRound (signedPow2
      (neg != decide (r.num = AzNat.ofNat 1 ∨ r.num = AzNat.ofNat 5)) 1) p mode
  else
    zivLoopCertified (cscPeriodApprox neg r) p mode (p + zivGuardBits + ratTinyExtra r)
      (cscPeriodApprox_isSome_exists p mode neg r hr.1 hr.2 h1 h2 h4 h12
          (p + zivGuardBits + ratTinyExtra r)
        (by unfold zivGuardBits; omega))

/-- `csc (2π x / u)` rounded to precision `p` with `mode`, and the comparison with the exact
value (`(nan, .eq)` for `u = 0`; `+∞` for `x = 0`; `(nan, .eq)` for `p = 0` otherwise); `±∞`
with the sign of `x` at the poles. -/
def cscWithPeriodLimPrecRound (x : AzBigExpFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hu : u.toNat = 0 then (nan, .eq)
  else
    match x with
    | nan => (nan, .eq)
    | infinity _ => (nan, .eq)
    | zero => (infinity true, .eq)
    | finite s e _ m _ =>
      if hp : p = 0 then (nan, .eq)
      else
        haveI : NeZero p := ⟨hp⟩
        have hun : AzNat.ofNat u.toNat ≠ 0 := fun h => hu (by
          rw [← AzNat.toNat_ofNat u.toNat, h, AzNat.toNat_zero])
        match cscPeriodTiny? (!s) m (AzNat.ofNat u.toNat) (e - (AzNat.ofNat m.size).toAzInt)
          (e + AzInt.ofInt 3) p mode with
        | some r => r
        | none =>
          cscPeriodCore (!s)
            (periodFrac m (e - (AzNat.ofNat m.size).toAzInt) (AzNat.ofNat u.toNat)) (by
              obtain ⟨_, _, hr0, hr1⟩ :=
                periodFrac_spec m (e - (AzNat.ofNat m.size).toAzInt) hun
              exact ⟨hr0, hr1⟩) p mode

/-- `cscWithPeriodLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_with_period_prec_round`). -/
def cscWithPeriodPrecRound (x : AzBigExpFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscWithPeriodLimPrecRound x u p mode)

/-- `csc (2π x / u)` rounded to nearest at the precision of `x`. -/
def cscWithPeriod (x : AzBigExpFloat) (u : UInt64) : AzBigExpFloat :=
  (cscWithPeriodPrecRound x u (x.precision?.getD 1) .Nearest).1

/-- `csc (2π q / u)` for an `AzRat` `q`, rounded to precision `p` with `mode`, and the
comparison with the exact value (`(nan, .eq)` for `u = 0`; `+∞` for `q = 0`; `(nan, .eq)` for
`p = 0` otherwise); `±∞` with the sign of `q` at the poles. -/
def cscRatWithPeriodLimPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hu : u.toNat = 0 then (nan, .eq)
  else if h0 : q.num = 0 then (infinity true, .eq)
  else if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    have hun : AzNat.ofNat u.toNat ≠ 0 := fun h => hu (by
      rw [← AzNat.toNat_ofNat u.toNat, h, AzNat.toNat_zero])
    match cscPeriodTiny? (!q.sign) q.num (q.den * AzNat.ofNat u.toNat) (AzInt.ofInt 0)
      (ratExpBound q + AzInt.ofInt 2) p mode with
    | some r => r
    | none =>
      cscPeriodCore (!q.sign) (periodFracRat q (AzNat.ofNat u.toNat)) (by
        obtain ⟨_, _, hr0, hr1⟩ := periodFracRat_spec q hun
        exact ⟨hr0, hr1⟩) p mode

/-- `cscRatWithPeriodLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_with_period_rational_prec_round`). -/
def cscRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscRatWithPeriodLimPrecRound q u p mode)

/-- `csc (2π q / u)` rounded to nearest at precision `p`. -/
def cscRatWithPeriod (q : AzRat) (u : UInt64) (p : Nat) : AzBigExpFloat :=
  (cscRatWithPeriodPrecRound q u p .Nearest).1

/-- `csc (π x)` rounded to precision `p` with `mode`, and the comparison with the exact value;
`±∞` with the sign of `x` at the integers (`+∞` at `0`). -/
def cscPiLimPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  cscWithPeriodLimPrecRound x 2 p mode

/-- `cscPiLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_pi_prec_round`). -/
def cscPiPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscPiLimPrecRound x p mode)

/-- `csc (π x)` rounded to nearest at the precision of `x`. -/
def cscPi (x : AzBigExpFloat) : AzBigExpFloat := (cscPiPrecRound x (x.precision?.getD 1) .Nearest).1

/-- `csc (π q)` for an `AzRat` `q`, rounded to precision `p` with `mode`, and the comparison with
the exact value; `±∞` with the sign of `q` at the integers (`+∞` at `0`). -/
def cscPiRatLimPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  cscRatWithPeriodLimPrecRound q 2 p mode

/-- `cscPiRatLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`csc_pi_rational_prec_round`). -/
def cscPiRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cscPiRatLimPrecRound q p mode)

/-- `csc (π q)` rounded to nearest at precision `p`. -/
def cscPiRat (q : AzRat) (p : Nat) : AzBigExpFloat := (cscPiRatPrecRound q p .Nearest).1

end Azurite.AzBigExpFloat
