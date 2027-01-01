/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.WrightOmega
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex Wright `ω` function on `AzComplexFloat`

Combinations of `±0`, some finite numbers, `±∞` and `NaN`, which agreed with mpmath and with a model of the special values (2026-12-27), and very
negative real parts, for which the results underflow.  Other finite values are tested in `AzComplexBigExpFloat/Tests/WrightOmega.lean`.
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

/-- `T a b p p' m m' = x y c d`: the parts of `ω(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons with the exact
values (`e`, `l` or `g`); `T` is `f` for a float and `r` for a Gaussian rational. -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [T, a, b, p, p', m, m'] =>
      let t := if T == "f" then AzComplexFloat.wrightOmegaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
        else AzComplexFloat.wrightOmegaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Special values, signs of zeros, and underflow -/

#guard value "f 0 0 20 20 N N = 0.567143 0.0 g e"
#guard value "f 0 -0 20 20 N N = 0.567143 -0.0 g e"
#guard value "f 0 1 20 20 N N = 0.491782 0.3634915 g g"
#guard value "f 0 -2 20 20 N N = 0.2435129 -0.745086 l l"
#guard value "f 0 3 20 20 N N = -0.234677 1.242533 l g"
#guard value "f 0 -4 20 20 N N = -0.79269 -2.06223 g g"
#guard value "f 0 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f 0 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f 0 nan 20 20 N N = NaN NaN e e"
#guard value "f -0 0 20 20 N N = 0.567143 0.0 g e"
#guard value "f -0 -0 20 20 N N = 0.567143 -0.0 g e"
#guard value "f -0 1 20 20 N N = 0.491782 0.3634915 g g"
#guard value "f -0 -2 20 20 N N = 0.2435129 -0.745086 l l"
#guard value "f -0 3 20 20 N N = -0.234677 1.242533 l g"
#guard value "f -0 -4 20 20 N N = -0.79269 -2.06223 g g"
#guard value "f -0 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f -0 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f -0 nan 20 20 N N = NaN NaN e e"
#guard value "f 1 0 20 20 N N = 1.0 0.0 e e"
#guard value "f 1 -0 20 20 N N = 1.0 -0.0 e e"
#guard value "f 1 1 20 20 N N = 0.937208 0.505422 l g"
#guard value "f 1 -2 20 20 N N = 0.747291 -1.048443 l g"
#guard value "f 1 3 20 20 N N = 0.443841 1.686537 l g"
#guard value "f 1 -4 20 20 N N = 0.0958328 -2.468014 l g"
#guard value "f 1 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f 1 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f 1 nan 20 20 N N = NaN NaN e e"
#guard value "f -2 0 20 20 N N = 0.1200283 0.0 g e"
#guard value "f -2 -0 20 20 N N = 0.1200283 -0.0 g e"
#guard value "f -2 1 20 20 N N = 0.0776654 0.0982277 g g"
#guard value "f -2 -2 20 20 N N = -0.0408926 -0.1349235 g g"
#guard value "f -2 3 20 20 N N = -0.1559467 0.0264562 g g"
#guard value "f -2 -4 20 20 N N = -3.242237 -1.217674 g l"
#guard value "f -2 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f -2 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f -2 nan 20 20 N N = NaN NaN e e"
#guard value "f 1000 0 20 20 N N = 993.1 0.0 g e"
#guard value "f 1000 -0 20 20 N N = 993.1 -0.0 g e"
#guard value "f 1000 1 20 20 N N = 993.1 0.998994 g l"
#guard value "f 1000 -2 20 20 N N = 993.1 -1.997988 g g"
#guard value "f 1000 3 20 20 N N = 993.1 2.996983 g g"
#guard value "f 1000 -4 20 20 N N = 993.1 -3.995975 g g"
#guard value "f 1000 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f 1000 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f 1000 nan 20 20 N N = NaN NaN e e"
#guard value "f -1000 0 20 20 N N = 5.07596e-435 0.0 g e"
#guard value "f -1000 -0 20 20 N N = 5.07596e-435 -0.0 g e"
#guard value "f -1000 1 20 20 N N = 2.74255e-435 4.27127e-435 l l"
#guard value "f -1000 -2 20 20 N N = -2.112344e-435 -4.615556e-435 l g"
#guard value "f -1000 3 20 20 N N = -5.02516e-435 7.1632e-436 l g"
#guard value "f -1000 -4 20 20 N N = -1006.915 -0.859261 l g"
#guard value "f -1000 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f -1000 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f -1000 nan 20 20 N N = NaN NaN e e"
#guard value "f inf 0 20 20 N N = Infinity 0.0 e e"
#guard value "f inf -0 20 20 N N = Infinity -0.0 e e"
#guard value "f inf 1 20 20 N N = Infinity 1.0 e e"
#guard value "f inf -2 20 20 N N = Infinity -2.0 e e"
#guard value "f inf 3 20 20 N N = Infinity 3.0 e e"
#guard value "f inf -4 20 20 N N = Infinity -4.0 e e"
#guard value "f inf inf 20 20 N N = Infinity Infinity e e"
#guard value "f inf -inf 20 20 N N = Infinity -Infinity e e"
#guard value "f inf nan 20 20 N N = Infinity NaN e e"
#guard value "f -inf 0 20 20 N N = 0.0 0.0 e e"
#guard value "f -inf -0 20 20 N N = 0.0 -0.0 e e"
#guard value "f -inf 1 20 20 N N = 0.0 0.0 e e"
#guard value "f -inf -2 20 20 N N = -0.0 -0.0 e e"
#guard value "f -inf 3 20 20 N N = -0.0 0.0 e e"
#guard value "f -inf -4 20 20 N N = -Infinity -0.858407 e g"
#guard value "f -inf inf 20 20 N N = -Infinity Infinity e e"
#guard value "f -inf -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f -inf nan 20 20 N N = NaN NaN e e"
#guard value "f nan 0 20 20 N N = NaN 0.0 e e"
#guard value "f nan -0 20 20 N N = NaN -0.0 e e"
#guard value "f nan 1 20 20 N N = NaN NaN e e"
#guard value "f nan -2 20 20 N N = NaN NaN e e"
#guard value "f nan 3 20 20 N N = NaN NaN e e"
#guard value "f nan -4 20 20 N N = NaN NaN e e"
#guard value "f nan inf 20 20 N N = NaN Infinity e e"
#guard value "f nan -inf 20 20 N N = NaN -Infinity e e"
#guard value "f nan nan 20 20 N N = NaN NaN e e"
#guard value "f -1@50 0 20 20 N N = 0.0 0.0 l e"
#guard value "f -1@50 0 20 20 U U = 2.382565e-323228497 0.0 g e"
#guard value "f -1@50 0 20 20 D D = 0.0 0.0 l e"
#guard value "f -1@50 -0 20 20 N N = 0.0 -0.0 l e"
#guard value "f -1@50 -0 20 20 U U = 2.382565e-323228497 -0.0 g e"
#guard value "f -1@50 -0 20 20 D D = 0.0 -0.0 l e"
#guard value "f -1@50 1 20 20 N N = 0.0 0.0 l l"
#guard value "f -1@50 1 20 20 U U = 2.382565e-323228497 2.382565e-323228497 g g"
#guard value "f -1@50 1 20 20 D D = 0.0 0.0 l l"
#guard value "f -1@50 -2 20 20 N N = -0.0 -0.0 g g"
#guard value "f -1@50 -2 20 20 U U = -2.382565e-323228497 -2.382565e-323228497 l l"
#guard value "f -1@50 -2 20 20 D D = -0.0 -0.0 g g"
#guard value "f -1@1000000000 0 20 20 N N = 0.0 0.0 l e"
#guard value "f -1@1000000000 0 20 20 U U = 2.382565e-323228497 0.0 g e"
#guard value "f -1@1000000000 0 20 20 D D = 0.0 0.0 l e"
#guard value "f -1@1000000000 -0 20 20 N N = 0.0 -0.0 l e"
#guard value "f -1@1000000000 -0 20 20 U U = 2.382565e-323228497 -0.0 g e"
#guard value "f -1@1000000000 -0 20 20 D D = 0.0 -0.0 l e"
#guard value "f -1@1000000000 1 20 20 N N = 0.0 0.0 l l"
#guard value "f -1@1000000000 1 20 20 U U = 2.382565e-323228497 2.382565e-323228497 g g"
#guard value "f -1@1000000000 1 20 20 D D = 0.0 0.0 l l"
#guard value "f -1@1000000000 -2 20 20 N N = -0.0 -0.0 g g"
#guard value "f -1@1000000000 -2 20 20 U U = -2.382565e-323228497 -2.382565e-323228497 l l"
#guard value "f -1@1000000000 -2 20 20 D D = -0.0 -0.0 g g"

/-! ## Gaussian rationals -/

#guard value "r 0 0 20 20 N N = 0.567143 0.0 g e"
#guard value "r 0 1/3 20 20 N N = 0.558937 0.1206828 g g"
#guard value "r 0 -22/7 20 20 N N = -0.318882 -1.338118 g g"
#guard value "r 0 10 20 20 N N = -2.133904 8.17384 g g"
#guard value "r 1 0 20 20 N N = 1.0 0.0 e e"
#guard value "r 1 1/3 20 20 N N = 0.993052 0.1668603 l l"
#guard value "r 1 -22/7 20 20 N N = 0.3945394 -1.78911 l l"
#guard value "r 1 10 20 20 N N = -1.124693 8.29443 g g"
#guard value "r -1/3 0 20 20 N N = 0.454726 0.0 l e"
#guard value "r -1/3 1/3 20 20 N N = 0.4464965 0.1041565 g l"
#guard value "r -1/3 -22/7 20 20 N N = -0.549824 -1.113346 g g"
#guard value "r -1/3 10 20 20 N N = -2.47361 8.13399 g g"
#guard value "r -7 0 20 20 N N = 0.000911051 0.0 l e"
#guard value "r -7 1/3 20 20 N N = 0.000861037 0.0002978495 g l"
#guard value "r -7 -22/7 20 20 N N = -9.22154 -0.00141829 l g"
#guard value "r -7 10 20 20 N N = -9.49464 7.52884 l g"

/-! ## Powers of two as imaginary parts

These took seconds until 2026-12-28, for the sign of `|b| − π`. -/

#guard value "f 0 1@400000 5 5 N N = -2.8e5 1.0e120412 l g"
#guard value "f -inf 1@400000 5 5 N N = -Infinity 1.0e120412 e g"
