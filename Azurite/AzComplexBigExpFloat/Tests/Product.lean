/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.Product
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the product of a list on `AzComplexBigExpFloat`

Factors `1 + 2^(−k) i` with exponents up to `10^23`, 20 factors whose parts have extremely different exponents, infinities and `NaN`s.
A program with exact arithmetic confirmed the results for 6,250 random operands, precisions and rounding modes (2026-12-28).
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

/-- The significand `m` and the exponent `e` of `m · 2^(e − size m)`, and the precision. -/
private def ex : AzBigExpFloat → String
  | .finite s e q m _ => s!"{if s then "" else "-"}{m.toNat}@{e.toInt}:{q}"
  | .zero => "0"
  | x => s!"{x}"

private def pairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

/-- `b p p' m m' a₀ b₀ a₁ b₁ … = x y s t`: the parts of the product of the `aₖ + bₖ i` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | _ :: p :: p' :: m :: m' :: l =>
      let t := AzComplexBigExpFloat.productPrecRound ((pairs l).map fun (a, b) => ⟨f a, f b⟩) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "b 53 53 N N = 9223372036854775808@1:53 0 e e"
#guard value "b 2 3 F U 5 7 = 9223372036854775808@3:2 16140901064495857664@3:3 l e"
#guard value "b 53 53 N N 1 2 3 4 5 6 7 8 = -13600870874658897920@10:53 -9727775195120271360@10:53 e e"
#guard value "b 5 5 N N 1 1 1 1 1 1 1 1 = -9223372036854775808@3:5 0 e e"
#guard value "b 5 5 N N 3 4 3 -4 = 14411518807585587200@5:5 0 e e"
#guard value "b 53 53 N N 1 1@-10000000000000000000000 1 1@-100000000000000000000000 = 9223372036854775808@1:53 9223372036854775808@-9999999999999999999999:53 g l"
#guard value "b 53 53 F C 1 1@-10000000000000000000000 1 1@-100000000000000000000000 = 18446744073709549568@0:53 9223372036854777856@-9999999999999999999999:53 l g"
#guard value "b 53 53 N N 1 1@-10000000000000000000000 1 -1@-10000000000000000000000 = 9223372036854775808@1:53 0 l e"
#guard value "b 1 1 F C 1 1@-10000000000000000000000 1 1@-10000000000000000000000 1 1@-10000000000000000000000 1 1@-10000000000000000000000 = 9223372036854775808@0:1 9223372036854775808@-9999999999999999999997:1 l g"
#guard value "b 53 53 N N 3@10000000000000000000000 5@-10000000000000000000000 7@-10000000000000000000000 -1@10000000000000000000000 1 1 = 13835058055282163712@20000000000000000000002:53 -13835058055282163712@20000000000000000000002:53 l l"
#guard value "b 53 53 N N 1 1@-343 1 1@-2401 1 1@-16807 1 1@-117649 1 1@-823543 1 1@-5764801 1 1@-40353607 1 1@-282475249 1 1@-1977326743 1 1@-13841287201 1 1@-96889010407 1 1@-678223072849 1 1@-4747561509943 1 1@-33232930569601 1 1@-232630513987207 1 1@-1628413597910449 1 1@-11398895185373143 1 1@-79792266297612001 1 1@-558545864083284007 1 1@-3909821048582988049 = 9223372036854775808@1:53 9223372036854775808@-342:53 g l"
#guard value "b 5 5 N N 0 0 1 2 = 0 0 e e"
#guard value "b 5 5 N N inf nan = Infinity NaN e e"
#guard value "b 2 5 F N 7 nan = 13835058055282163712@3:2 NaN l e"
#guard value "b 5 5 N N inf 0 1 1 1 -1 = Infinity NaN e e"
#guard value "b 5 5 N N 1 1 1 -1 inf 0 = Infinity NaN e e"
#guard value "b 5 5 N N 2 1 1 3 inf inf = -Infinity NaN e e"
#guard value "b 5 5 N N 0 0 inf 1 = NaN NaN e e"
#guard value "b 5 5 N N 1 1 nan 0 2 1 = NaN NaN e e"
