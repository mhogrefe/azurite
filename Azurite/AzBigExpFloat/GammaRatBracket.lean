/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaBracket
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzRat.Sub
public import Azurite.AzRat.Instances
public import Azurite.AzRat.Round
public import Azurite.AzRat.Unary
public import Azurite.AzRat.Mul
public import Azurite.AzRat.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The brackets of `Γ(q)` and `1/Γ(q)` for a rational `q`

The pieces of `AzBigExpFloat/GammaBracket.lean` with the argument entering by enclosures of
rationals: the roundings of `q` (or of `1 − q`, an exact rational, for `q < 0`) for the bracket
of `ln Γ`, and those of `|q − k|`, `k` the integer nearest to `q`, for the sine of the
reflection formula.  `AzBigExpFloat/GammaRat.lean` runs Ziv's loop on `gammaRatApprox`.

`gammaRatSpecial q` recognizes the denominators `2, 3, 4, 6`, where `Γ(q)` is irrational
(`Azurite.Chudnovsky.irrational_gamma_of_den`, by Chudnovsky's theorem) and the loop needs no
fuel.

The proofs are in `Equiv/GammaRatBracket.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- An exponent `e` with `|q| < 2^e`, from the rounding of `q` away from zero. -/
def gammaRatExp (q : AzRat) : AzInt :=
  expOf (ofAzRatRound q 32 (if q.sign then .Ceiling else .Floor)).1

/-- `(neg, S)` with `S` a positive enclosure of `|sin (π q)|` and `neg` the sign of
`sin (π q)` (`true`: negative); `none` when `q` is an integer or the enclosure is not
positive. -/
def gammaRatSinEncl (q : AzRat) (W w : Nat) : Option (Bool × Encl) :=
  let k := (q.round .Nearest).1
  let d := q - k.toAzRat
  if d.num = 0 then none
  else gammaSinOfFrac (!d.sign) k (lnGammaRatEncl (if d.sign then d else -d) W) W w

/-- The sign and a positive enclosure of `|sin (π q)|` for a small rational `q ≠ 0`, from
`sinOfEnclSmall` at the enclosure of `π |q|`; `none` when that enclosure does not lie in
`(0, 1)` or the result has no positive lower end. -/
def gammaRatSinEnclTiny (q : AzRat) (W : Nat) : Option (Bool × Encl) :=
  if q.num = 0 then none
  else
    let Y := Encl.mul W (lnGammaRatEncl (if q.sign then q else -q) W) (Encl.pi W)
    if (lt zero Y.1 && lt Y.2 one) = true then
      let S := sinOfEnclSmall Y W
      if lt zero S.1 then some (!q.sign, S) else none
    else none

/-- `gammaRatSinEncl` with a shortcut for a tiny `q`, `|q| < 2^e` with `e ≤ −(w/2 + 4)`:
`gammaRatSinEnclTiny`, at a cost independent of the size of `q` (as `gammaSinEnclFast` for a
float).  Beyond that, or if the shortcut does not answer, `gammaRatSinEncl`. -/
def gammaRatSinEnclFast (q : AzRat) (e : AzInt) (W w : Nat) : Option (Bool × Encl) :=
  if (e.sign = false ∧ w / 2 + 4 ≤ e.abs.toNat) then
    match gammaRatSinEnclTiny q W with
    | some r => some r
    | none => gammaRatSinEncl q W w
  else gammaRatSinEncl q W w

/-- `gammaCore` for a rational `q ≠ 0` that is positive (`pos`) or negative and not an
integer, with `|q| < 2^e`. -/
def gammaRatCore (recip : Bool) (q : AzRat) (e : AzInt) (pos : Bool) (w : Nat) :
    Option (Bool × Encl) :=
  if pos then
    let wL := w + gammaLnBits e
    (gammaExpEncl recip (lnGammaBracketEncl (lnGammaRatEncl q wL) e wL) w).map
      fun b => (false, b)
  else
    let e' := (if e.sign then e else 0) + 1
    let wL := w + gammaLnBits e'
    gammaReflect recip
      (gammaExpEncl false (lnGammaBracketEncl (lnGammaRatEncl (1 - q) wL) e' wL) w)
      (gammaRatSinEncl q (w + 16) w) w

/-- The bracket of `Γ(q)` or `1/Γ(q)` as a pair of `Roundable`s. -/
def gammaRatApprox (recip : Bool) (q : AzRat) (e : AzInt) (pos : Bool) (w : Nat) :
    Roundable × Roundable :=
  gammaApproxOf (gammaRatCore recip q e pos w) w

/-- Is the denominator of `q` one of `2, 3, 4, 6`?  Then `Γ(q)` is irrational. -/
def gammaRatSpecial (q : AzRat) : Bool :=
  decide (q.den = AzNat.ofNat 2) || decide (q.den = AzNat.ofNat 3)
    || decide (q.den = AzNat.ofNat 4) || decide (q.den = AzNat.ofNat 6)

/-- Is `q` a positive integer at most `bound`? -/
def gammaRatSmallInt (q : AzRat) (bound : Nat) : Bool :=
  decide (q.den = 1) && q.sign && decide (q.num ≤ AzNat.ofNat bound)

end Azurite.AzBigExpFloat
