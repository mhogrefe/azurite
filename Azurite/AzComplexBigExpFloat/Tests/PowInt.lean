/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.PowInt
import Azurite.AzComplexBigExpFloat.GaussianRat
import Azurite.AzComplexBigExpFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for integer powers on `AzComplexBigExpFloat`

The parts of the base are like `e = 2^(−10^22)`, so that a part of the power is extremely close to a number `t`
with few bits; the comparisons with `t` are those of the first terms of the binomial sum.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def e : AzBigExpFloat := .powerOf2 (AzInt.ofInt (-10 ^ 22))
private def n (k : Int) : AzBigExpFloat := .ofAzInt (AzInt.ofInt k)
private def mul (x y : AzBigExpFloat) : AzBigExpFloat := .exactMul x y
private def half : AzBigExpFloat := .powerOf2 (AzInt.ofInt (-1))

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none
private def check (a b : AzBigExpFloat) (k : Int) (tr ti : AzBigExpFloat) (r i : Ordering) : Bool :=
  let f := fun m => powIntSumPrecRound ⟨a, b⟩ (AzInt.ofInt k) 10 10 m m
  near (fun m => let r := f m; (r.1.re, r.2.1)) tr == some r &&
    near (fun m => let r := f m; (r.1.im, r.2.2)) ti == some i

-- `(3 + ei)² = 9 − e² + 6e i`
#guard check (n 3) e 2 (n 9) (mul (n 6) e) .lt .eq
-- `(3 + ei)³ = 27 − 9e² + (27e − e³) i`
#guard check (n 3) e 3 (n 27) (mul (n 27) e) .lt .lt
-- `(2 + ei)^(−1) = 1/2 − e²/8 + (−e/4 + e³/16) i`
#guard check (n 2) e (-1) half (mul (n (-1)) (mul e (mul half half))) .lt .gt
-- `(1 + ei)^100 = 1 − C(100, 2) e² + (100e − …) i`
#guard check (n 1) e 100 (n 1) (mul (n 100) e) .lt .lt
#guard check (n 1) e (-100) (n 1) (mul (n (-100)) e) .lt .gt
-- `(e + i)⁴ = 1 − 6e² + … + (−4e + 4e³) i`
#guard check e (n 1) 4 (n 1) (mul (n (-4)) e) .lt .gt
-- diagonals and axes
#guard check (n 1) (n 1) 4 (n (-4)) .zero .eq .eq
#guard check (n 1) (n 1) (-4) (mul (n (-1)) (mul half half)) .zero .eq .eq
#guard check .zero (n 2) 3 .zero (n (-8)) .eq .eq
#guard check (n (-2)) .zero (-1) (mul (n (-1)) half) .zero .eq .eq

/-! ## Agreement with exact powers of Gaussian rationals -/

private def agree (s : String) (k : Nat) : Bool :=
  let w := (AzGaussianRat.parse s).get!
  let z := (ofAzGaussianRat? w).get!
  let p := (List.range k).foldl (fun x _ => x * w) (AzGaussianRat.parse "1").get!
  let q := (AzGaussianRat.parse "1").get! / p
  [RoundingMode.Nearest, .Floor, .Ceiling, .Down, .Up].all fun m =>
    powIntSumPrecRound z (AzInt.ofInt k) 7 40 m m == ofAzGaussianRatRound p 7 40 m m &&
    powIntSumPrecRound z (AzInt.ofInt (-k)) 7 40 m m == ofAzGaussianRatRound q 7 40 m m

#guard ["1", "i", "-i", "1+2i", "-3/4+5i/8", "-7i", "-3", "1000001/1024-i/1048576", "1-i"].all fun s =>
  [0, 1, 2, 3, 4, 5, 8, 13, 30].all (agree s)

#guard toString (powIntSumPrecRound zero (AzInt.ofInt (-1)) 10 10 .Nearest .Nearest).1 == "NaN+NaN*i"
#guard toString (powIntSumPrecRound zero (AzInt.ofInt 0) 10 10 .Nearest .Nearest).1 == "1.0"
#guard toString (powIntSumPrecRound zero (AzInt.ofInt 5) 10 10 .Nearest .Nearest).1 == "0.0"
