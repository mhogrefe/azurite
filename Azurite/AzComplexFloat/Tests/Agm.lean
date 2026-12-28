/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Agm
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex AGM on `AzComplexFloat`

Signs of zeros, the branch cut, infinities and `NaN`s, which agreed with a model of the special values for all combinations of `±0`, `1`, `−2`,
`±∞` and `NaN` (2026-12-27), and numbers near the ends of the exponent range.  Other finite values are tested in
`AzComplexBigExpFloat/Tests/Agm.lean`.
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

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

/-- `T a b c d p p' m m' = x y s t`: the parts of `AGM(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`); `T` is `f` for floats and `r` for Gaussian rationals. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [T, a, b, c, d, p, p', m, m'] =>
      let t := if T == "f" then AzComplexFloat.agmPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')
        else AzComplexFloat.agmGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Floats -/

#guard value "f 1 0 0 1 20 20 N N = 0.599071 0.599071 g g"
#guard value "f 1 -0 -2 -0 20 20 N N = -0.422966 0.661266 g g"
#guard value "f 1 -0 -2 0 20 20 N N = -0.422966 -0.661266 g l"
#guard value "f 1 0 -2 0 20 20 N N = -0.422966 -0.661266 g l"
#guard value "f 1 -0 2 -0 20 20 N N = 1.45679 -0.0 l e"
#guard value "f 1 0 2 -0 20 20 N N = 1.45679 0.0 l e"
#guard value "f -0 1 -0 3 20 20 N N = -0.0 1.863617 e g"
#guard value "f -0 -1 -0 -3 20 20 N N = -0.0 -1.863617 e l"
#guard value "f 1 2 1 -2 20 20 N N = 1.556087 0.0 g e"
#guard value "f -1 2 -1 -2 20 20 N N = -1.556087 0.0 l e"
#guard value "f -1 2 1 2 20 20 N N = 0.0 2.116386 e l"
#guard value "f -0 -0 3 4 20 20 N N = 0.0 0.0 e e"
#guard value "f -0 -0 -3 -4 20 20 N N = -0.0 -0.0 e e"
#guard value "f 0 0 -3 -4 20 20 N N = 0.0 0.0 e e"
#guard value "f 1 2 -1 -2 20 20 N N = 0.0 0.0 e e"
#guard value "f 0 0 -0 -0 20 20 N N = 0.0 0.0 e e"
#guard value "f -0 -0 -0 -0 20 20 N N = -0.0 -0.0 e e"
#guard value "f inf 0 1 0 20 20 N N = Infinity 0.0 e e"
#guard value "f inf -0 1 -0 20 20 N N = Infinity -0.0 e e"
#guard value "f -inf 0 -1 0 20 20 N N = -Infinity 0.0 e e"
#guard value "f -inf 0 1 0 20 20 N N = NaN NaN e e"
#guard value "f inf 0 inf 0 20 20 N N = Infinity 0.0 e e"
#guard value "f inf 0 -inf 0 20 20 N N = NaN NaN e e"
#guard value "f inf 0 0 0 20 20 N N = NaN NaN e e"
#guard value "f 0 inf 0 1 20 20 N N = 0.0 Infinity e e"
#guard value "f -0 -inf -0 -1 20 20 N N = -0.0 -Infinity e e"
#guard value "f -0 -inf 0 -inf 20 20 N N = 0.0 -Infinity e e"
#guard value "f inf 1 1 0 20 20 N N = NaN NaN e e"
#guard value "f inf inf inf inf 20 20 N N = NaN NaN e e"
#guard value "f inf 0 0 1 20 20 N N = NaN NaN e e"
#guard value "f nan 0 0 0 20 20 N N = NaN NaN e e"
#guard value "f 1 0 0 nan 20 20 N N = NaN NaN e e"
#guard value "f 1@1073741822 1@1073741822 0 1@1073741822 20 20 N N = 5.017236e323228495 1.100872e323228496 l l"
#guard value "f 1@-1073741823 0 0 1@-1073741823 20 20 N N = 2.85465e-323228497 2.85465e-323228497 g g"
#guard value "f 1@1073741822 0 -1@-1073741823 0 20 20 N N = 1.107287e323228487 2.336978e323228478 g g"

/-! ## Gaussian rationals -/

#guard value "r 1/3 0 -2/3 0 20 20 N N = -0.1409888 -0.220422 l g"
#guard value "r 0 0 1 1 20 20 N N = 0.0 0.0 e e"
#guard value "r 1/3 1/2 1/3 -1/2 20 20 N N = 0.4572916 0.0 g e"
#guard value "r 1/3 1/2 2/7 -1/5 20 20 N N = 0.3782825 0.1208307 g l"
