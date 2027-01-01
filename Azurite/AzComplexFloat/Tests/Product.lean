/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Product
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the product of a list on `AzComplexFloat`

Signs of zeros, results at the ends of the exponent range although the partial products are beyond them, infinities and `NaN`s.
The special values and signs of zeros agreed with those of the operations done one by one in 131,220 cases (2026-12-28); since 2026-12-29 only the last
multiplication uses the rounding modes of the caller, and the earlier ones round to nearest.
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

private def pairs {α : Type} : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairs l
  | _ => []

/-- `f p p' m m' a₀ b₀ a₁ b₁ … = x y s t`: the parts of the product of the `aₖ + bₖ i` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [e, r] =>
    match e.splitOn " " with
    | _ :: p :: p' :: m :: m' :: l =>
      let t := AzComplexFloat.productPrecRound ((pairs l).map fun (a, b) => ⟨f a, f b⟩) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "f 5 5 N N = 1.0 0.0 e e"
#guard value "f 5 5 N N -0 -0 = -0.0 -0.0 e e"
#guard value "f 5 5 N N -1 0 1 0 = -1.0 0.0 e e"
#guard value "f 5 5 N N -1 0 1 -0 -0 1 = 0.0 -1.0 e e"
#guard value "f 5 5 F F 1 1 1 -1 = 2.0 -0.0 e e"
#guard value "f 5 5 N N 1 1 1 -1 = 2.0 0.0 e e"
#guard value "f 5 5 F F 1 1 1 -1 -1 -0 2 0 = -4.0 -0.0 e e"
#guard value "f 5 5 N N 1@1000000000 0 1@1000000000 0 1@-1000000000 0 1@-1000000000 0 = 1.0 0.0 e e"
#guard value "f 5 5 D N 1@1000000000 1 1@1000000000 1 = 2.03e323228496 9.2e301029995 l e"
#guard value "f 5 5 U N 1@-1000000000 0 0 1@-1000000000 = 0.0 0.0 e l"
#guard value "f 53 53 N N 1 2 3 4 5 6 7 8 = -755.0 -5.4e2 e e"
#guard value "f 5 5 N N inf 0 0 1 = NaN Infinity e e"
#guard value "f 5 5 N N 1 -1 -inf inf 2 0 = NaN Infinity e e"
#guard value "f 5 5 N N nan 1 1 1 = NaN NaN e e"

/-! ## Only the last multiplication uses the rounding modes -/

#guard value "f 5 5 F F 1 1 1 -1 1 0 = 2.0 0.0 e e"
#guard value "f 5 5 F F 1 1 1 -1 1 0 3 0 = 6.0 0.0 e e"
#guard value "f 5 5 F F 1 1 1 1 1 0 = -0.0 2.0 e e"
#guard value "f 5 5 F F 1 0 1 1 1 -1 = 2.0 -0.0 e e"
#guard value "f 5 5 C F 1 1 1 1 2 0 = 0.0 4.0 e e"
