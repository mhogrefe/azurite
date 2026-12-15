/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Hypot
public import Azurite.AzBigExpFloat.SqrtRat
public import Azurite.AzRat.Construct
public import Azurite.AzInt.DivMod

@[expose] public section

/-!
# Hypotenuse with rational arguments

* `hypotRatPrecRound a b p mode`: `√(a² + b²)` for rationals `a = ±n₁/d₁`, `b = ±n₂/d₂`, as the
  correctly rounded square root of the unreduced fraction
  `(n₁² d₂² + n₂² d₁²) / (d₁² d₂²)` (`sqrtRatCore`).
* `hypotFloatRatPrecRound x q p mode` (and `hypotRatFloatPrecRound q x`, the same with the
  arguments swapped): for a finite float `x = ±c · 2^w` the value is the square root of the
  fraction `(c² d² 2^(2w) + n²) / d²`, with the power of two moved to the denominator when
  `w < 0`. Two shortcuts keep the exact fraction short whatever the exponent of `x`:
  - *far above*: when `|q| < 2^(e_b)` with `2(e_x − e_b) ≥ T + 2` (`T = max(prec x, p)`), the
    result is rounded as the far-case representative of `AzBigExpFloat.hypotPrecRound`;
  - *far below* (`hypotFarBelow`): with `q = ±n/d`, `f = |n| − |d|` (so `|q| > 2^(f−1)`) and
    `b = min(0, f − p − 1) − |d|`, when `2e_x − f ≤ b` no rounding boundary lies in
    `(|q|, |q| + 2^b)` while `√(x² + q²)` lies there (the perturbation is `< 2^(2e_x − f)`). The
    result is then that of `x′ = 2^(k−1)`, `k = ⌊(f + b)/2⌋`, whose exact fraction has
    `O(p + |n| + |d|)` bits. (Adopted from Malachite's `hypot_float_rational_prec_round`.)

Special values of the float: `NaN` gives `NaN`, `±∞` gives `+∞`.
Correctness: `Equiv/HypotRat.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `√(a² + b²)` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def hypotRatPrecRound (a b : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if a.num = 0 ∧ b.num = 0 then (zero, .eq)
  else
    sqrtRatCore
      (AzNat.square a.num * AzNat.square b.den + AzNat.square b.num * AzNat.square a.den)
      (AzNat.square a.den * AzNat.square b.den) p mode

/-- `√(a² + b²)` rounded to nearest at precision `p`. -/
def hypotRat (a b : AzRat) (p : Nat) : AzBigExpFloat := (hypotRatPrecRound a b p .Nearest).1

/-- `√((c · 2^w)² + (n/d)²)` for `c, n ≠ 0`, as the square root of an exact fraction. -/
def hypotFloatRatExact (c : AzNat) (w : AzInt) (n d : AzNat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  let k := 2 * w.abs.toNat
  let cd := AzNat.square c * AzNat.square d
  if w.sign then
    sqrtRatCore (cd.shiftLeft k + AzNat.square n) (AzNat.square d) p mode
  else
    sqrtRatCore (cd + (AzNat.square n).shiftLeft k) ((AzNat.square d).shiftLeft k) p mode

/-- The data of the far-below shortcut for `q = ±n/d` at precision `p`: `f = |n| − |d|` and
`b = min(0, f − p − 1) − |d|`. -/
def hypotFarBelowData (n d : AzNat) (p : Nat) : AzInt × AzInt :=
  let f := (AzNat.ofNat n.size).toAzInt - (AzNat.ofNat d.size).toAzInt
  let t := f - (AzNat.ofNat (p + 1)).toAzInt
  let m0 := if t ≤ (AzNat.ofNat 0).toAzInt then t else (AzNat.ofNat 0).toAzInt
  (f, m0 - (AzNat.ofNat d.size).toAzInt)

/-- `√(x² + q²)` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def hypotFloatRatPrecRound (x : AzBigExpFloat) (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity _ => (infinity true, .eq)
  | zero => hypotRatPrecRound 0 q p mode
  | finite s e q' m hv =>
    if q.num = 0 then hypotPrecRound (finite s e q' m hv) zero p mode
    else
      let c := coreSignificand q' m
      let eb : AzInt :=
        (AzNat.ofNat q.num.size).toAzInt - (AzNat.ofNat q.den.size).toAzInt +
          (AzNat.ofNat 1).toAzInt
      let T := max c.size p
      if (AzNat.ofNat (T + 2)).toAzInt ≤ (e - eb) + (e - eb) then
        roundScaled true ((c.shiftLeft (T - c.size + 3)).addUInt64 1)
          (e - (AzNat.ofNat (T + 3)).toAzInt) p mode
      else
        let fb := hypotFarBelowData q.num q.den p
        if (e + e) - fb.1 ≤ fb.2 then
          hypotFloatRatExact (AzNat.ofNat 1)
            ((fb.1 + fb.2).ediv (AzNat.ofNat 2).toAzInt - (AzNat.ofNat 1).toAzInt) q.num q.den p
            mode
        else hypotFloatRatExact c (e - (AzNat.ofNat q').toAzInt) q.num q.den p mode

/-- `√(x² + q²)` rounded to nearest at precision `p`. -/
def hypotFloatRat (x : AzBigExpFloat) (q : AzRat) (p : Nat) : AzBigExpFloat :=
  (hypotFloatRatPrecRound x q p .Nearest).1

/-- `√(q² + x²)` rounded to precision `p` with `mode` (`hypotFloatRatPrecRound` swapped). -/
def hypotRatFloatPrecRound (q : AzRat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  hypotFloatRatPrecRound x q p mode

/-- `√(q² + x²)` rounded to nearest at precision `p`. -/
def hypotRatFloat (q : AzRat) (x : AzBigExpFloat) (p : Nat) : AzBigExpFloat :=
  (hypotRatFloatPrecRound q x p .Nearest).1

end Azurite.AzBigExpFloat
