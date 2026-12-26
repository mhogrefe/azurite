/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Ln
import Azurite.AzComplexBigExpFloat.GaussianRat
import Azurite.AzComplexBigExpFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for `ln z` and `ln(1 + z)` on `AzComplexBigExpFloat`

The values of ordinary arguments are tested in `AzComplexFloat/Tests/Ln.lean`.  Here the argument has parts
like `e = 2^(−10^22)`, and the result is extremely close to a number `t` with few bits; the comparison with
`t` was found by hand from the series.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def e : AzBigExpFloat := .powerOf2 (-AzInt.ofInt (10 ^ 22))
private def E : AzBigExpFloat := .powerOf2 (AzInt.ofInt (10 ^ 22))
private def u : AzBigExpFloat := .one
private def mul (x y : AzBigExpFloat) : AzBigExpFloat := .exactMul x y
private def half (x : AzBigExpFloat) : AzBigExpFloat := x >>> (1 : Nat)

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none
private def re (f : Nat → Nat → RoundingMode → RoundingMode → Rounded) (m : RoundingMode) :
    AzBigExpFloat × Ordering := let r := f 10 10 m m; (r.1.re, r.2.1)
private def im (f : Nat → Nat → RoundingMode → RoundingMode → Rounded) (m : RoundingMode) :
    AzBigExpFloat × Ordering := let r := f 10 10 m m; (r.1.im, r.2.2)

/-! ## `ln(1 + z)` -/

#guard near (re (lnP1PrecRound ⟨.zero, e⟩)) (half (mul e e)) == some .lt
#guard near (im (lnP1PrecRound ⟨.zero, e⟩)) e == some .lt
#guard near (re (lnP1PrecRound ⟨e, e⟩)) e == some .lt
#guard near (im (lnP1PrecRound ⟨e, e⟩)) e == some .lt
#guard near (re (lnP1PrecRound ⟨-half (mul e e), e⟩)) (mul (half e) (mul (half e) (mul e (half e)))) == some .lt
#guard near (im (lnP1PrecRound ⟨-half (mul e e), e⟩)) e == some .gt
#guard near (im (lnP1PrecRound ⟨u, e⟩)) (half e) == some .lt
#guard near (im (lnP1PrecRound ⟨u, -e⟩)) (-half e) == some .gt
#guard near (im (lnP1PrecRound ⟨E, u⟩)) e == some .lt
#guard near (re (lnP1PrecRound ⟨-u, u⟩)) .zero == some .eq
#guard near (re (lnP1PrecRound ⟨-.two, e⟩)) (half (mul e e)) == some .lt
#guard near (re (lnP1PrecRound ⟨-u, .exactAdd u (.powerOf2 (AzInt.ofInt (-10000)))⟩))
  (.powerOf2 (AzInt.ofInt (-10000))) == some .lt

/-! ## `ln z` -/

#guard near (re (lnPrecRound ⟨u, e⟩)) (half (mul e e)) == some .lt
#guard near (im (lnPrecRound ⟨u, e⟩)) e == some .lt
#guard near (re (lnPrecRound ⟨e, u⟩)) (half (mul e e)) == some .lt
#guard near (re (lnPrecRound ⟨-u, e⟩)) (half (mul e e)) == some .lt
#guard near (re (lnPrecRound ⟨e, -u⟩)) (half (mul e e)) == some .lt

/-! ## Special values, and agreement with Gaussian rationals -/

#guard toString (lnPrecRound zero 10 10 .Nearest .Nearest).1 == "-Infinity"
#guard toString (lnP1PrecRound ⟨-u, .zero⟩ 10 10 .Nearest .Nearest).1 == "-Infinity"
#guard toString (lnPrecRound ⟨.nan, .infinity true⟩ 10 10 .Nearest .Nearest).1 == "Infinity+NaN*i"
#guard toString (lnPrecRound ⟨-u, .zero⟩ 10 10 .Nearest .Nearest).1 == "3.14i"
#guard toString (lnP1PrecRound ⟨-.two, .zero⟩ 10 10 .Nearest .Nearest).1 == "3.14i"
#guard toString (lnPrecRound ⟨u, u⟩ 0 10 .Nearest .Nearest).1 == "NaN+NaN*i"

private def agree (s : String) : Bool :=
  let w := (AzGaussianRat.parse s).get!
  let z := (ofAzGaussianRat? w).get!
  [RoundingMode.Nearest, .Floor, .Ceiling].all fun m =>
    lnGaussianRatPrecRound w 30 70 m m == lnPrecRound z 30 70 m m &&
      lnP1GaussianRatPrecRound w 30 70 m m == lnP1PrecRound z 30 70 m m

#guard ["1", "i", "-1", "3/4-i/2", "-5/8+3i", "-1+i", "-2", "-1/1024+i/1024", "1000000-i/1048576",
  "-1/2097152+i/1024"].all agree
