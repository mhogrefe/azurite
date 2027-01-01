/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.GaussianRatPow
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `z ^ w` for a Gaussian rational `z` on `AzComplexFloat`

The signs of zero parts, a sample of 216 cases whose 144 zero parts were compared with the signs of nearby powers computed by
mpmath, with each zero of the exponent replaced by tiny numbers of several sizes (2026-12-26); special values and results out of
range.  The finite values are tested in `AzComplexBigExpFloat/Tests/GaussianRatPow.lean`.
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "/" with
    | [a, b] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt a.toInt!)) >>> (Nat.log2 b.toNat!))
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

private def sign (x : AzFloat) : String :=
  if x.isZero then (if x.negZero then "-0" else "+0")
  else match x.signBit? with | some true => "+" | some false => "-" | none => "nan"

private def pow (l : String) : Option AzComplexFloat :=
  match l.splitOn " " with
  | [a, b, u, v] =>
    some (AzComplexFloat.gaussianRatPowPrecRound (.ofParts (q a) (q b)) ⟨f u, f v⟩ 20 20 .Nearest .Nearest).1
  | _ => none

/-- `a b u v = x y`: the signs of the parts of `(a + bi) ^ (u + vi)`. -/
private def signs (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] => (pow z).any fun t => s!"{sign t.re} {sign t.im}" == r
  | _ => false

/-- `a b u v = x y`: the parts of `(a + bi) ^ (u + vi)` with 20 bits. -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] => (pow z).any fun t => s!"{t.re} {t.im}" == r
  | _ => false

/-! ## Signs of zeros -/

#guard signs "-2 0 2 0 = + +0"
#guard signs "-2 0 2 -0 = + -0"
#guard signs "0 2 -0 0 = + +0"
#guard signs "0 1 -0 1 = + -0"
#guard signs "0 -1 1 0 = +0 -"
#guard signs "-1 0 -0 -0 = + -0"
#guard signs "-3 -3 0 -0 = + -0"
#guard signs "-1 0 1/2 0 = +0 +"
#guard signs "3/5 4/5 1 -0 = + +"
#guard signs "-1 0 2 -0 = + +0"
#guard signs "0 1 0 -0 = + +0"
#guard signs "0 -1 -3/2 0 = - +"
#guard signs "0 1 1/2 0 = + +"
#guard signs "3/5 4/5 0 1 = + +0"
#guard signs "1 0 0 0 = + +0"
#guard signs "-2 0 -0 -2 = + -"
#guard signs "0 -1 2 0 = - +0"
#guard signs "-2 0 1 -0 = - +0"
#guard signs "0 1 0 -2 = + +0"
#guard signs "2 0 1 0 = + +0"
#guard signs "0 2 0 1 = + +"
#guard signs "0 1 2 -0 = - +0"
#guard signs "2 0 -3/2 -0 = + -0"
#guard signs "2 0 1/2 0 = + +0"
#guard signs "1 0 -3/2 0 = + +0"
#guard signs "0 -1 0 -0 = + -0"
#guard signs "3/5 4/5 -0 -2 = + -0"
#guard signs "-1 0 1/2 -0 = +0 +"
#guard signs "2 0 -1 -0 = + -0"
#guard signs "1/2 0 -0 -0 = + +0"
#guard signs "1/2 0 -0 1 = + -"
#guard signs "1/2 0 -1 -0 = + +0"
#guard signs "-1 0 2 0 = + +0"
#guard signs "-2 0 -0 1 = + +"
#guard signs "0 2 -0 -2 = + -"
#guard signs "-1 0 -3/2 -0 = +0 +"
#guard signs "-1 0 0 -2 = + +0"
#guard signs "-1 0 0 0 = + +0"

/-! ## Values -/

#guard power "-2 0 2 -0 = 4.0 -0.0"
#guard power "-1 0 1/2 0 = 0.0 1.0"
#guard power "0 0 -1 0 = Infinity -0.0"
#guard power "0 0 2 1 = 0.0 0.0"
#guard power "2 0 inf 0 = Infinity 0.0"
#guard power "2 0 inf 1 = Infinity Infinity"
#guard power "1/2 0 inf 3 = -0.0 -0.0"
#guard power "3/5 4/5 1 -inf = Infinity Infinity"
#guard power "2 0 nan 0 = NaN 0.0"
#guard power "5 1 0 0 = 1.0 0.0"
#guard power "1 0 nan inf = 1.0 0.0"
