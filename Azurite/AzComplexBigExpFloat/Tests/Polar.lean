/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Polar
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the absolute value, the argument and the polar form on `AzComplexBigExpFloat`

The values of ordinary arguments are tested in `AzComplexFloat/Tests/Polar.lean`.  Here the angle is like
`e = 2^(−2·10^22)`, so that `r cos θ` is extremely close to `r`, and `r sin θ` to `r θ`; and special values.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def p2 (k : Int) : AzBigExpFloat := .powerOf2 (AzInt.ofInt k)
private def K : Int := 2 * 10 ^ 22
private def e : AzBigExpFloat := p2 (-K)
private def n (k : Int) : AzBigExpFloat := .ofAzInt (AzInt.ofInt k)

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none
private def nearRe (f : RoundingMode → Rounded) := near fun m => ((f m).1.re, (f m).2.1)
private def nearIm (f : RoundingMode → Rounded) := near fun m => ((f m).1.im, (f m).2.2)
private def f (r θ : AzBigExpFloat) (m : RoundingMode) : Rounded := fromPolarFormPrecRound r θ 10 10 m m
private def fT (r θ : AzBigExpFloat) (u : UInt64) (m : RoundingMode) : Rounded :=
  fromPolarFormWithPeriodPrecRound r θ u 10 10 m m

/-! ## Tiny angles -/

-- `3 e^(ie) = 3 − 3e²/2 + (3e − e³/2) i`
#guard nearRe (f (n 3) e) (n 3) == some .lt
#guard nearIm (f (n 3) e) (.exactMul (n 3) e) == some .lt
#guard nearRe (f (n (-3)) e) (n (-3)) == some .gt
#guard nearIm (f (n (-3)) e) (.exactMul (n (-3)) e) == some .gt
#guard nearIm (f (n 3) (-e)) (.exactMul (n (-3)) e) == some .gt
#guard nearRe (f (p2 K) (p2 (-K))) (p2 K) == some .lt
#guard nearIm (f (p2 K) (p2 (-K))) .one == some .lt
-- `2054` is halfway between two numbers of 10 bits, and the result is rounded to the smaller one, which is odd
#guard (f (n 2054) e .Nearest).1.re.eqIEEE (n 2052)
-- in turns the real part is close to `r`, and the imaginary part is `2π r e`
#guard nearRe (fT (n 3) e 1) (n 3) == some .lt
#guard nearRe (fT (n (-3)) (-e) 360) (n (-3)) == some .gt
#guard (fT .one e 7 .Nearest).1.im == (AzBigExpFloat.sinWithPeriodPrecRound e 7 10 .Nearest).1
#guard (fT .one e 7 .Nearest).1.im.exponent? == some (AzInt.ofInt (-K))
-- for rationals, `r θ` may be short although `r` and `θ` are not
#guard
  let r := AzRat.ofAzNats (AzNat.ofNat 1) (AzNat.ofNat 3)
  let θ := AzRat.ofAzNats (AzNat.ofNat 3) (AzNat.ofNat (2 ^ 20000))
  nearIm (fun m => fromPolarFormRatPrecRound r θ 10 10 m m) (p2 (-20000)) == some .lt

/-! ## Rational cosines and sines -/

#guard nearRe (fT (n 3) .one 6) (.exactMul (n 3) (p2 (-1))) == some .eq
#guard nearIm (fT (n 3) (n (-1)) 12) (.exactMul (n (-3)) (p2 (-1))) == some .eq
#guard nearRe (fT (n 3) (n 45) 180) .zero == some .eq
#guard nearIm (fT (n 3) (n 45) 180) (n 3) == some .eq
#guard nearRe (fun m => fromPolarFormPiPrecRound (n 3) .one 10 10 m m) (n (-3)) == some .eq
#guard nearIm (fun m => fromPolarFormPiPrecRound (n 3) .one 10 10 m m) .zero == some .eq

/-! ## Special values -/

private def s (r θ : AzBigExpFloat) : String := toString (f r θ .Nearest).1
private def inf : AzBigExpFloat := .infinity true
#guard s .zero .nan == "0.0"
#guard s .zero inf == "0.0"
#guard s inf .nan == "Infinity+NaN*i"
#guard s (-inf) inf == "-Infinity+NaN*i"
#guard s .one .nan == "NaN+NaN*i"
#guard s inf .zero == "Infinity"
#guard s .nan .zero == "NaN"
#guard s inf (n 2) == "-Infinity+Infinity*i"
#guard s (-inf) (n (-2)) == "Infinity+Infinity*i"
#guard s .nan (n 2) == "NaN+NaN*i"
#guard toString (fT inf .one 4 .Nearest).1 == "Infinity*i"
#guard toString (fT .nan .one 4 .Nearest).1 == "NaN*i"
#guard toString (fT .one .one 0 .Nearest).1 == "NaN+NaN*i"
#guard toString (fromPolarFormPrecRound .one .one 0 10 .Nearest .Nearest).1 == "NaN+NaN*i"

#guard (absPrecRound ⟨n 3, n (-4)⟩ 10 .Nearest).1.eqIEEE (n 5)
#guard absPrecRound ⟨.nan, .infinity false⟩ 10 .Nearest == (.infinity true, .eq)
#guard (absPrecRound ⟨.nan, .one⟩ 10 .Nearest).1 == .nan
#guard (near (fun m => absPrecRound ⟨.one, e⟩ 10 m) .one) == some .gt
#guard toString (polarFormPiPrecRound ⟨n (-2), .zero⟩ 10 10 .Nearest .Nearest).2.1 == "1.0"
#guard toString (polarFormWithPeriodPrecRound ⟨n (-2), n (-2)⟩ 360 10 10 .Nearest .Nearest).2.1 == "-135.0"
