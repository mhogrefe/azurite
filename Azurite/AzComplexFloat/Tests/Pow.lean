/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Pow
import Azurite.AzComplexFloat.ToString

/-!
# Tests for `z ^ w` on `AzComplexFloat`

The special values, and the signs of zero parts, a sample of the cases that were compared with the signs of nearby powers
computed by mpmath, with each zero replaced by tiny numbers of several sizes (2026-12-26).
-/

open Azurite

private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "/" with
    | [a, b] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt a.toInt!)) >>> (Nat.log2 b.toNat!))
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

/-- `a b u v = x y`: the parts of `(a + bi) ^ (u + vi)` with 10 bits. -/
private def special (l : String) : Bool :=
  match l.splitOn " " with
  | [a, b, u, v, _, x, y] =>
    let r := (AzComplexFloat.powPrecRound ⟨f a, f b⟩ ⟨f u, f v⟩ 10 10 .Nearest .Nearest).1
    toString r.re == x && toString r.im == y
  | _ => false

#guard special "nan 3 0 0 = 1.0 0.0"
#guard special "1 0 nan inf = 1.0 0.0"
#guard special "0 0 2 1 = 0.0 0.0"
#guard special "-0 0 -1 0 = -Infinity 0.0"
#guard special "0 0 -1 0 = Infinity -0.0"
#guard special "-0 0 1 0 = -0.0 0.0"
#guard special "0 -0 1 0 = 0.0 -0.0"
#guard special "0 0 -1 1 = Infinity NaN"
#guard special "0 0 0 1 = NaN NaN"
#guard special "2 0 inf 0 = Infinity 0.0"
#guard special "2 0 inf 1 = Infinity Infinity"
#guard special "2 1 inf 1 = Infinity NaN"
#guard special "2 1 -inf 1 = 0.0 0.0"
#guard special "1/2 1/4 inf 3 = 0.0 0.0"
#guard special "1/2 0 -inf 1 = Infinity -Infinity"
#guard special "1/2 1/2 -inf 1 = Infinity NaN"
#guard special "0 1 inf 0 = NaN NaN"
#guard special "0 1 1 inf = 0.0 0.0"
#guard special "0 1 1 -inf = 0.0 Infinity"
#guard special "0 1 2 -inf = -Infinity 0.0"
#guard special "0 1 1 nan = 0.0 NaN"
#guard special "2 1 1 -inf = Infinity NaN"
#guard special "2 0 1 inf = NaN NaN"
#guard special "2 0 nan 0 = NaN 0.0"
#guard special "2 0 nan 1 = NaN NaN"
#guard special "inf 5 1 0 = Infinity 0.0"
#guard special "inf 5 1 -0 = Infinity 0.0"
#guard special "inf -5 1 0 = Infinity 0.0"
#guard special "inf -5 1 -0 = Infinity -0.0"
#guard special "-inf 3 1/2 0 = 0.0 Infinity"
#guard special "-inf -3 1/2 0 = 0.0 -Infinity"
#guard special "inf inf 1 0 = Infinity Infinity"
#guard special "-inf inf 1 0 = -Infinity Infinity"
#guard special "nan inf 1 0 = Infinity NaN"
#guard special "inf 2 inf 0 = Infinity 0.0"
#guard special "inf 2 1 1 = Infinity NaN"
#guard special "inf 2 -1 3 = 0.0 0.0"
#guard special "inf 2 0 1 = NaN NaN"
#guard special "nan 2 1 1 = NaN NaN"
#guard special "-2 0 1/2 0 = 0.0 1.414"
#guard special "-2 -0 1/2 0 = 0.0 -1.414"
#guard special "-1 0 0 1 = 0.0432 0.0"
#guard special "-1 -0 0 1 = 23.16 -0.0"

private def sign (x : AzFloat) : String :=
  if x.isZero then (if x.negZero then "-0" else "+0")
  else match x.signBit? with | some true => "+" | some false => "-" | none => "nan"
private def gi (s t : String) : AzGaussianInt := ⟨AzInt.ofInt s.toInt!, AzInt.ofInt t.toInt!⟩

/-- `k a b u v x y`: the signs of the parts of `(a + bi) ^ (u + vi)`, for two floats (`F`), for a Gaussian integer as the
base (`A`) or as the exponent (`B`). -/
private def signs (l : String) : Bool :=
  match l.splitOn " " with
  | [k, a, b, u, v, x, y] =>
    let z : AzComplexFloat := ⟨f a, f b⟩
    let w : AzComplexFloat := ⟨f u, f v⟩
    let r := (match k with
      | "F" => AzComplexFloat.powPrecRound z w 4 4 .Nearest .Nearest
      | "A" => AzComplexFloat.gaussianIntPowPrecRound (gi a b) w 4 4 .Nearest .Nearest
      | _ => AzComplexFloat.powGaussianIntPrecRound z (gi u v) 4 4 .Nearest .Nearest).1
    sign r.re == x && sign r.im == y
  | _ => false

#guard signs "F -2 0 -0 -0 + -0"
#guard signs "F -1 0 -1 1 - -0"
#guard signs "F 0 1 -3 -0 -0 +"
#guard signs "F -0 -1/2 1 0 -0 -"
#guard signs "F 1 -0 1 0 + -0"
#guard signs "F 1 -0 2 1 + -0"
#guard signs "F -0 1 -1 -2 -0 -"
#guard signs "F 1 1 -0 -0 + -0"
#guard signs "F -2 -2 2 0 -0 +"
#guard signs "F -0 -1 1 -2 -0 -"
#guard signs "F 1 -0 1 1 + -0"
#guard signs "F -0 1 -0 -2 + -0"
#guard signs "F -1 2 0 -0 + +0"
#guard signs "F 1 0 1/2 -2 + +0"
#guard signs "F 1 -1 0 0 + +0"
#guard signs "F 0 1 2 1 - +0"
#guard signs "F 0 1 1 1 +0 +"
#guard signs "F 1 -0 -3 -2 + +0"
#guard signs "F 2 0 1 -0 + +0"
#guard signs "F 1 -1 -0 -0 + +0"
#guard signs "A -2 0 1/2 0 -0 +"
#guard signs "A 2 2 2 0 -0 +"
#guard signs "A 1 -1 2 -0 -0 -"
#guard signs "A 0 2 1 0 -0 +"
#guard signs "A -2 0 -1/2 -0 -0 -"
#guard signs "A -1 0 -0 -0 + -0"
#guard signs "A -1 2 -0 -0 + -0"
#guard signs "A -2 2 2 -0 -0 -"
#guard signs "A 0 2 -1 -0 -0 -"
#guard signs "A -2 1 -0 -0 + -0"
#guard signs "A 0 -2 -1 0 -0 +"
#guard signs "A 0 -2 0 -0 + -0"
#guard signs "A 0 1 -3 0 +0 +"
#guard signs "A 2 -1 -0 -0 + +0"
#guard signs "A 1 0 -1 0 + +0"
#guard signs "A -1 0 -1 1 - +0"
#guard signs "A 1 0 1 -2 + +0"
#guard signs "A 0 1 -1 -0 +0 -"
#guard signs "A 1 1 -0 0 + +0"
#guard signs "A -1 1 0 0 + +0"
#guard signs "B -0 1 2 0 - -0"
#guard signs "B -1 0 -3 0 - -0"
#guard signs "B -0 1/2 2 0 - -0"
#guard signs "B -1 0 2 0 + -0"
#guard signs "B 1/2 0 -3 0 + -0"
#guard signs "B 0 -1 -3 1 -0 -"
#guard signs "B -0 -1/2 -1 0 -0 +"
#guard signs "B -1 -0 1 -2 - -0"
#guard signs "B -1 0 -1 1 - -0"
#guard signs "B 2 0 -1 0 + -0"
#guard signs "B -0 1 1 0 -0 +"
#guard signs "B -1 0 -1 0 - -0"
#guard signs "B 1/2 0 0 0 + +0"
#guard signs "B 1 -0 -3 1 + +0"
#guard signs "B 1/2 -0 -1 0 + +0"
#guard signs "B 1 -0 -3 0 + +0"
#guard signs "B -1/2 -0 2 0 + +0"
#guard signs "B 2 0 0 0 + +0"
#guard signs "B -0 -1 -3 0 +0 -"
#guard signs "B -0 1/2 -3 0 +0 +"

/-! ## Bases with one infinite part -/

#guard signs "B inf 5 1 0 + +0"
#guard signs "B inf -5 1 0 + -0"
#guard signs "B inf 5 -1 0 +0 -0"
#guard signs "B inf -5 -1 0 +0 +0"
#guard signs "B inf 0 1 0 + +0"
#guard signs "B inf -0 1 0 + -0"
#guard signs "B -inf 5 1 0 - +0"
#guard signs "B -inf -5 1 0 - -0"
#guard signs "B -inf 5 2 0 + -0"
#guard signs "B -inf -5 2 0 + +0"
#guard signs "B 5 inf 1 0 +0 +"
#guard signs "B -5 inf 1 0 -0 +"
#guard signs "B 5 -inf 1 0 +0 -"
#guard signs "B -5 -inf 1 0 -0 -"
#guard signs "B -0 inf 1 0 -0 +"
#guard signs "B 5 inf 2 0 - +0"
#guard signs "B -5 inf 2 0 - -0"
#guard signs "B inf inf 2 0 +0 +"

/-! ## Exact zeros of Gaussian integers -/

#guard signs "A -2 0 2 0 + +0"
#guard signs "A -2 0 2 -0 + -0"
#guard toString (AzComplexFloat.gaussianIntPowGaussianIntPrecRound (gi "0" "0") (gi "-1" "0") 9 9 .Nearest .Nearest).1.re
  == "Infinity"
#guard sign (AzComplexFloat.gaussianIntPowGaussianIntPrecRound (gi "0" "0") (gi "-1" "0") 9 9 .Nearest .Nearest).1.im
  == "+0"
