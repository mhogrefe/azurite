/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.TrigGaussianRat
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the trigonometric and hyperbolic functions of a Gaussian rational, as an `AzComplexFloat`

Real, imaginary and general arguments, where exact zeros are `+0`, and huge and tiny parts.
-/

open Azurite

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def run (fn a b : String) : AzComplexFloat.Rounded := match fn with
  | "sin" => AzComplexFloat.sinGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest
  | "cos" => AzComplexFloat.cosGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest
  | "sinh" => AzComplexFloat.sinhGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest
  | "cosh" => AzComplexFloat.coshGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest
  | "tan" => AzComplexFloat.tanGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest
  | _ => AzComplexFloat.tanhGaussianRatPrecRound (.ofParts (q a) (q b)) 20 20 .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of the function at `a + bi` with 20 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "sin 0 0 = 0.0 0.0 e e"
#guard value "sin 0 1/3 = 0.0 0.3395405 e l"
#guard value "sin 0 -7/3 = 0.0 -5.10764 e g"
#guard value "sin 1/3 0 = 0.3271947 0.0 l e"
#guard value "sin 1/3 1/3 = 0.345541 0.3208513 l g"
#guard value "sin 1/3 -7/3 = 1.702923 -4.8265 g g"
#guard value "sin -7/3 0 = -0.723086 0.0 l e"
#guard value "sin -7/3 1/3 = -0.763631 -0.2345405 l l"
#guard value "sin -7/3 -7/3 = -3.763382 3.528145 g l"
#guard value "cos 0 0 = 1.0 0.0 e e"
#guard value "cos 0 1/3 = 1.056072 0.0 g e"
#guard value "cos 0 -7/3 = 5.20461 0.0 l e"
#guard value "cos 1/3 0 = 0.944957 0.0 l e"
#guard value "cos 1/3 1/3 = 0.997942 -0.1110959 l l"
#guard value "cos 1/3 -7/3 = 4.91814 1.671194 l g"
#guard value "cos -7/3 0 = -0.690758 0.0 g e"
#guard value "cos -7/3 1/3 = -0.72949 0.245517 l g"
#guard value "cos -7/3 -7/3 = -3.59513 -3.693264 l g"
#guard value "sinh 0 0 = 0.0 0.0 e e"
#guard value "sinh 0 1/3 = 0.0 0.3271947 e l"
#guard value "sinh 0 -7/3 = 0.0 -0.723086 e l"
#guard value "sinh 1/3 0 = 0.3395405 0.0 l e"
#guard value "sinh 1/3 1/3 = 0.3208513 0.345541 g l"
#guard value "sinh 1/3 -7/3 = -0.2345405 -0.763631 l l"
#guard value "sinh -7/3 0 = -5.10764 0.0 g e"
#guard value "sinh -7/3 1/3 = -4.8265 1.702923 g g"
#guard value "sinh -7/3 -7/3 = 3.528145 -3.763382 l g"
#guard value "cosh 0 0 = 1.0 0.0 e e"
#guard value "cosh 0 1/3 = 0.944957 0.0 l e"
#guard value "cosh 0 -7/3 = -0.690758 0.0 g e"
#guard value "cosh 1/3 0 = 1.056072 0.0 g e"
#guard value "cosh 1/3 1/3 = 0.997942 0.1110959 l g"
#guard value "cosh 1/3 -7/3 = -0.72949 -0.245517 l l"
#guard value "cosh -7/3 0 = 5.20461 0.0 l e"
#guard value "cosh -7/3 1/3 = 4.91814 -1.671194 l l"
#guard value "cosh -7/3 -7/3 = -3.59513 3.693264 l l"
#guard value "tan 0 0 = 0.0 0.0 e e"
#guard value "tan 0 1/3 = 0.0 0.3215127 e l"
#guard value "tan 0 -7/3 = 0.0 -0.981368 e g"
#guard value "tan 1/3 0 = 0.3462534 0.0 l e"
#guard value "tan 1/3 1/3 = 0.3066607 0.355652 g g"
#guard value "tan 1/3 -7/3 = 0.01145937 -0.985262 l g"
#guard value "tan -7/3 0 = 1.0468 0.0 g e"
#guard value "tan -7/3 1/3 = 0.843093 0.605264 l l"
#guard value "tan -7/3 -7/3 = 0.01880196 -1.000683 l g"
#guard value "tanh 0 0 = 0.0 0.0 e e"
#guard value "tanh 0 1/3 = 0.0 0.3462534 e l"
#guard value "tanh 0 -7/3 = 0.0 1.0468 e g"
#guard value "tanh 1/3 0 = 0.3215127 0.0 l e"
#guard value "tanh 1/3 1/3 = 0.355652 0.3066607 g g"
#guard value "tanh 1/3 -7/3 = 0.605264 0.843093 l l"
#guard value "tanh -7/3 0 = -0.981368 0.0 g e"
#guard value "tanh -7/3 1/3 = -0.985262 0.01145937 g l"
#guard value "tanh -7/3 -7/3 = -1.000683 0.01880196 g l"
#guard value "sin 1000000000000000000000/3 1/3 = 1.014898 -0.093884 l g"
#guard value "sin 1/3 -1000000000000000000000/7 = Infinity -Infinity g l"
#guard value "sin 1/3 2/7@-200 = 0.3271947 1.680137e-61 l l"
#guard value "cos 1000000000000000000000/3 1/3 = -0.292007 -0.326303 g l"
#guard value "cos 1/3 -1000000000000000000000/7 = Infinity Infinity g g"
#guard value "cos 1/3 2/7@-200 = 0.944957 -5.817534e-62 l g"
#guard value "sinh 1000000000000000000000/3 1/3 = Infinity Infinity g g"
#guard value "sinh 1/3 -1000000000000000000000/7 = -0.0406693 -1.04847 l l"
#guard value "sinh 1/3 2/7@-200 = 0.3395405 1.8777e-61 l g"
#guard value "cosh 1000000000000000000000/3 1/3 = Infinity Infinity g g"
#guard value "cosh 1/3 -1000000000000000000000/7 = -0.1264937 -0.337096 l l"
#guard value "cosh 1/3 2/7@-200 = 1.056072 6.037045e-62 g l"
#guard value "tan 1000000000000000000000/3 1/3 = -1.385838 1.870115 g l"
#guard value "tan 1/3 -1000000000000000000000/7 = 0.0 -1.0 l l"
#guard value "tan 1/3 2/7@-200 = 0.3462534 1.991173e-61 l g"
#guard value "tanh 1000000000000000000000/3 1/3 = 1.0 0.0 g l"
#guard value "tanh 1/3 -1000000000000000000000/7 = 2.76608 0.917312 l g"
#guard value "tanh 1/3 2/7@-200 = 0.3215127 1.59421e-61 l l"
