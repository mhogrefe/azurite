/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Gudermannian
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex Gudermannian function on `AzComplexFloat`

Signs of zeros, both sides of the cuts, infinities and `NaN`s, which agreed with a model of the special values (2026-12-27), and numbers near the
ends of the exponent range.  Other finite values are tested in `AzComplexBigExpFloat/Tests/Gudermannian.lean`.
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

/-- `F T a b p p' m m' = x y s t`: the parts of `gd (a + bi)`, or `gd⁻¹ (a + bi)` if `F` is `inv`, with `p` and `p'` bits and the modes `m` and
`m'`, and the comparisons with the exact values (`e`, `l` or `g`); `T` is `f` for a float and `r` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [F, T, a, b, p, p', m, m'] =>
      let t := if T == "f" then
          (if F == "gd" then AzComplexFloat.gdPrecRound else AzComplexFloat.gdInvPrecRound) ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
        else (if F == "gd" then AzComplexFloat.gdGaussianRatPrecRound else AzComplexFloat.gdInvGaussianRatPrecRound) (.ofParts (q a) (q b)) p.toNat! p'.toNat!
          (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## `gd` -/

#guard value "gd f 0 0 20 20 F C = 0.0 0.0 e e"
#guard value "gd f -0 -0 20 20 F C = -0.0 -0.0 e e"
#guard value "gd f 0 2 20 20 F C = 3.14159 1.523453 l g"
#guard value "gd f -0 2 20 20 F C = -3.141594 1.523453 l g"
#guard value "gd f -0 -2 20 20 F C = -3.141594 -1.52345 l g"
#guard value "gd f 0 1 20 20 F C = 0.0 1.226192 e g"
#guard value "gd f -0 1 20 20 F C = -0.0 1.226192 e g"
#guard value "gd f 1 -0 20 20 F C = 0.865769 -0.0 l e"
#guard value "gd f 1 0 20 20 F C = 0.865769 0.0 l e"
#guard value "gd f 2 0 20 20 F C = 1.30176 0.0 l e"
#guard value "gd f 2 -0 20 20 F C = 1.30176 -0.0 l e"
#guard value "gd f -2 -0 20 20 F C = -1.301762 -0.0 l e"
#guard value "gd f 0 -1 20 20 F C = 0.0 -1.22619 e g"
#guard value "gd f 1 2 20 20 F C = 1.911123 0.676554 l g"
#guard value "gd f -1 -2 20 20 F C = -1.911125 -0.676553 l g"
#guard value "gd f inf 1 20 20 F C = 1.570795 0.0 l e"
#guard value "gd f inf -1 20 20 F C = 1.570795 -0.0 l e"
#guard value "gd f inf 4 20 20 F C = 1.570795 -0.0 l e"
#guard value "gd f -inf -0 20 20 F C = -1.570797 -0.0 l e"
#guard value "gd f inf inf 20 20 F C = 1.570795 0.0 l e"
#guard value "gd f inf -inf 20 20 F C = 1.570795 -0.0 l e"
#guard value "gd f -inf nan 20 20 F C = -1.570797 0.0 l e"
#guard value "gd f nan 0 20 20 F C = NaN 0.0 e e"
#guard value "gd f nan -0 20 20 F C = NaN -0.0 e e"
#guard value "gd f nan 1 20 20 F C = NaN NaN e e"
#guard value "gd f 0 inf 20 20 F C = NaN NaN e e"
#guard value "gd f 0 nan 20 20 F C = NaN NaN e e"
#guard value "gd f -0 nan 20 20 F C = NaN NaN e e"
#guard value "gd f 1 inf 20 20 F C = NaN NaN e e"
#guard value "gd f 1 -inf 20 20 F C = NaN NaN e e"
#guard value "gd f 4 inf 20 20 F C = NaN NaN e e"
#guard value "gd f nan inf 20 20 F C = NaN NaN e e"
#guard value "gd f nan nan 20 20 F C = NaN NaN e e"
#guard value "gd f 1@1073741822 1 20 20 F C = 1.570795 2.382565e-323228497 l g"
#guard value "gd f 1@1073741822 -1 20 20 F C = 1.570795 -0.0 l g"
#guard value "gd f 1@-1073741823 3@-1073741823 20 20 F C = 4.76513e-323228497 1.42954e-323228496 l g"
#guard value "gd r 0 2 20 20 N N = 3.141594 1.523453 g g"
#guard value "gd r 1/3 1/2 20 20 N N = 0.3691664 0.4896903 g g"

/-! ## `gd⁻¹` -/

#guard value "inv f 0 0 20 20 F C = 0.0 0.0 e e"
#guard value "inv f -0 -0 20 20 F C = -0.0 -0.0 e e"
#guard value "inv f 0 2 20 20 F C = 0.0 1.301762 e g"
#guard value "inv f -0 2 20 20 F C = -0.0 1.301762 e g"
#guard value "inv f -0 -2 20 20 F C = -0.0 -1.30176 e g"
#guard value "inv f 0 1 20 20 F C = 0.0 0.86577 e g"
#guard value "inv f -0 1 20 20 F C = -0.0 0.86577 e g"
#guard value "inv f 1 -0 20 20 F C = 1.22619 -0.0 l e"
#guard value "inv f 1 0 20 20 F C = 1.22619 0.0 l e"
#guard value "inv f 2 0 20 20 F C = 1.52345 3.141594 l g"
#guard value "inv f 2 -0 20 20 F C = 1.52345 -3.14159 l g"
#guard value "inv f -2 -0 20 20 F C = -1.523453 -3.14159 l g"
#guard value "inv f 0 -1 20 20 F C = 0.0 -0.865769 e g"
#guard value "inv f 1 2 20 20 F C = 0.2275105 1.422913 l g"
#guard value "inv f -1 -2 20 20 F C = -0.2275107 -1.42291 l g"
#guard value "inv f inf 1 20 20 F C = NaN NaN e e"
#guard value "inv f inf -1 20 20 F C = NaN NaN e e"
#guard value "inv f inf 4 20 20 F C = NaN NaN e e"
#guard value "inv f -inf -0 20 20 F C = NaN NaN e e"
#guard value "inv f inf inf 20 20 F C = 0.0 1.570797 e g"
#guard value "inv f inf -inf 20 20 F C = 0.0 -1.570795 e g"
#guard value "inv f -inf nan 20 20 F C = NaN NaN e e"
#guard value "inv f nan 0 20 20 F C = NaN NaN e e"
#guard value "inv f nan -0 20 20 F C = NaN NaN e e"
#guard value "inv f nan 1 20 20 F C = NaN NaN e e"
#guard value "inv f 0 inf 20 20 F C = 0.0 1.570797 e g"
#guard value "inv f 0 nan 20 20 F C = 0.0 NaN e e"
#guard value "inv f -0 nan 20 20 F C = -0.0 NaN e e"
#guard value "inv f 1 inf 20 20 F C = 0.0 1.570797 e g"
#guard value "inv f 1 -inf 20 20 F C = 0.0 -1.570795 e g"
#guard value "inv f 4 inf 20 20 F C = -0.0 1.570797 e g"
#guard value "inv f nan inf 20 20 F C = 0.0 1.570797 e g"
#guard value "inv f nan nan 20 20 F C = NaN NaN e e"
#guard value "inv f 1 -1@1073741822 20 20 F C = 0.0 -1.570795 l g"
#guard value "inv f 1@-1073741823 3@-1073741823 20 20 F C = 4.765125e-323228497 1.429539e-323228496 l g"
#guard value "inv r 2 0 20 20 N N = 1.523453 3.141594 g g"
#guard value "inv r 1/3 100000000000 20 20 F U = 0.0 1.570797 l g"
