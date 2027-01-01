/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Sqrt
import Azurite.AzComplexBigExpFloat.GaussianRat
import Azurite.AzComplexBigExpFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for the square root on `AzComplexBigExpFloat`

The values of ordinary arguments are tested in `AzComplexFloat/Tests/Sqrt.lean`.  Here the argument has parts
like `e = 2^(−2·10^22)`, and the result is extremely close to a number `t` with few bits, or equal to it; the
comparison with `t` was found by hand from the series.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def p2 (k : Int) : AzBigExpFloat := .powerOf2 (AzInt.ofInt k)
private def K : Int := 2 * 10 ^ 22
private def e : AzBigExpFloat := p2 (-K)
private def E : AzBigExpFloat := p2 K
private def u : AzBigExpFloat := .one
private def add (x y : AzBigExpFloat) : AzBigExpFloat := .exactAdd x y

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none
private def check (a b tr ti : AzBigExpFloat) (r i : Ordering) : Bool :=
  let f := sqrtPrecRound ⟨a, b⟩ 10 10
  near (fun m => let r := f m m; (r.1.re, r.2.1)) tr == some r &&
    near (fun m => let r := f m m; (r.1.im, r.2.2)) ti == some i

-- `√(1 + ei) = 1 + e²/8 + (e/2 − e³/16) i`
#guard check u e u (p2 (-K - 1)) .gt .lt
#guard check u (-e) u (-p2 (-K - 1)) .gt .gt
-- `√(−1 + ei) = e/2 − e³/16 + (1 + e²/8) i`
#guard check (-u) e (p2 (-K - 1)) u .lt .gt
#guard check (-u) (-e) (p2 (-K - 1)) (-u) .lt .lt
-- `√(e + 2i) = 1 + e/4 + (1 − e/4) i`
#guard check e .two u u .gt .lt
#guard check (-e) .two u u .lt .gt
-- `√(E + i) = √E + 1/(8 E^(3/2)) + (1/(2√E) − …) i`
#guard check E u (p2 (K / 2)) (p2 (-(K / 2) - 1)) .gt .lt
-- exactly `√(2^40 − 1 + 2^21 i) = 2^20 + i`
#guard check (add (p2 40) (-u)) (p2 21) (p2 20) u .eq .eq
-- `√(2ei) = √e (1 + i)`
#guard check .zero (p2 (-K + 1)) (p2 (-(K / 2))) (p2 (-(K / 2))) .eq .eq
-- `√(−3 + 4i + e) = 1 + 2i + e (1 − 2i)/10`
#guard check (add (-.ofAzNat (AzNat.ofNat 3)) (p2 (-10000))) (p2 2) u .two .gt .lt
#guard check (-.ofAzNat (AzNat.ofNat 3)) (p2 2) u .two .eq .eq

/-! ## Special values, and agreement with Gaussian rationals -/

#guard toString (sqrtPrecRound zero 10 10 .Nearest .Nearest).1 == "0.0"
#guard toString (sqrtPrecRound ⟨.nan, .infinity false⟩ 10 10 .Nearest .Nearest).1 == "Infinity-Infinity*i"
#guard toString (sqrtPrecRound ⟨.infinity true, u⟩ 10 10 .Nearest .Nearest).1 == "Infinity"
#guard toString (sqrtPrecRound ⟨.infinity false, -u⟩ 10 10 .Nearest .Nearest).1 == "-Infinity*i"
#guard toString (sqrtPrecRound ⟨.infinity false, .zero⟩ 10 10 .Nearest .Nearest).1 == "Infinity*i"
#guard toString (sqrtPrecRound ⟨.infinity false, .nan⟩ 10 10 .Nearest .Nearest).1 == "NaN+Infinity*i"
#guard toString (sqrtPrecRound ⟨u, .nan⟩ 10 10 .Nearest .Nearest).1 == "NaN+NaN*i"
#guard toString (sqrtPrecRound ⟨u, u⟩ 0 10 .Nearest .Nearest).1 == "NaN+NaN*i"

private def agree (s : String) : Bool :=
  let w := (AzGaussianRat.parse s).get!
  let z := (ofAzGaussianRat? w).get!
  [RoundingMode.Nearest, .Floor, .Ceiling].all fun m =>
    sqrtGaussianRatPrecRound w 30 70 m m == sqrtPrecRound z 30 70 m m

#guard ["0", "1", "i", "-1", "3/4-i/2", "-5/8+3i", "-3/4+i", "-2", "-1/1024+i/1024", "1000000-i/1048576",
  "9/16", "-1/2097152+i/1024"].all agree
