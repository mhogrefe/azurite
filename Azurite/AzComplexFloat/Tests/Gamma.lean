/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Gamma
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex gamma function on `AzComplexFloat`

Combinations of `±0`, some finite numbers, `±∞` and `NaN`; the sign of the imaginary zero along the real axis, which changes at the
extrema of `Γ`; and results that overflow or underflow.  The finite values agreed with mpmath (2026-12-29).  Other finite values are
tested in `AzComplexBigExpFloat/Tests/Gamma.lean`.
The last section has Gaussian rational arguments (`gammaGaussianRatPrecRound`), with the real axis, the poles, an overflow and an
underflow.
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

/-- `f a b p p' m m' = x y c d`: the parts of `Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.gammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Special values and signs of zeros -/

#guard value "f 0 0 20 20 N N = Infinity -0.0 e e"
#guard value "f 0 -0 20 20 N N = Infinity 0.0 e e"
#guard value "f 0 1 20 20 N N = -0.15495 -0.498016 l l"
#guard value "f 0 -2 20 20 N N = 0.00990245 0.075952 g g"
#guard value "f 0 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f 0 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f 0 nan 20 20 N N = NaN NaN e e"
#guard value "f -0 0 20 20 N N = -Infinity -0.0 e e"
#guard value "f -0 -0 20 20 N N = -Infinity 0.0 e e"
#guard value "f -0 1 20 20 N N = -0.15495 -0.498016 l l"
#guard value "f -0 -2 20 20 N N = 0.00990245 0.075952 g g"
#guard value "f -0 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f -0 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f -0 nan 20 20 N N = NaN NaN e e"
#guard value "f 1 0 20 20 N N = 1.0 -0.0 e e"
#guard value "f 1 -0 20 20 N N = 1.0 0.0 e e"
#guard value "f 1 1 20 20 N N = 0.498016 -0.15495 g l"
#guard value "f 1 -2 20 20 N N = 0.151904 -0.0198049 g l"
#guard value "f 1 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f 1 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f 1 nan 20 20 N N = NaN NaN e e"
#guard value "f 2 0 20 20 N N = 1.0 0.0 e e"
#guard value "f 2 -0 20 20 N N = 1.0 -0.0 e e"
#guard value "f 2 1 20 20 N N = 0.652966 0.3430657 g l"
#guard value "f 2 -2 20 20 N N = 0.1122942 -0.3236127 l g"
#guard value "f 2 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f 2 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f 2 nan 20 20 N N = NaN NaN e e"
#guard value "f 3@-1 0 20 20 N N = 0.886227 0.0 l e"
#guard value "f 3@-1 -0 20 20 N N = 0.886227 -0.0 l e"
#guard value "f 3@-1 1 20 20 N N = 0.575315 0.0882107 g g"
#guard value "f 3@-1 -2 20 20 N N = 0.165915 -0.1494634 l g"
#guard value "f 3@-1 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f 3@-1 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f 3@-1 nan 20 20 N N = NaN NaN e e"
#guard value "f -1@-1 0 20 20 N N = -3.544907 -0.0 g e"
#guard value "f -1@-1 -0 20 20 N N = -3.544907 0.0 g e"
#guard value "f -1@-1 1 20 20 N N = -0.4602523 -0.0705686 l l"
#guard value "f -1@-1 -2 20 20 N N = -0.03903884 0.0351679 g l"
#guard value "f -1@-1 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f -1@-1 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f -1@-1 nan 20 20 N N = NaN NaN e e"
#guard value "f -1 0 20 20 N N = NaN NaN e e"
#guard value "f -1 -0 20 20 N N = NaN NaN e e"
#guard value "f -1 1 20 20 N N = -0.1715329 0.326483 g g"
#guard value "f -1 -2 20 20 N N = -0.03236127 -0.01122943 g l"
#guard value "f -1 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f -1 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f -1 nan 20 20 N N = NaN NaN e e"
#guard value "f -5@-1 0 20 20 N N = -0.945309 -0.0 g e"
#guard value "f -5@-1 -0 20 20 N N = -0.945309 0.0 g e"
#guard value "f -5@-1 1 20 20 N N = -0.0417366 -0.0863692 g l"
#guard value "f -5@-1 -2 20 20 N N = 0.00454404 0.004737854 l l"
#guard value "f -5@-1 inf 20 20 N N = 0.0 0.0 e e"
#guard value "f -5@-1 -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f -5@-1 nan 20 20 N N = NaN NaN e e"
#guard value "f inf 0 20 20 N N = Infinity 0.0 e e"
#guard value "f inf -0 20 20 N N = Infinity -0.0 e e"
#guard value "f inf 1 20 20 N N = NaN NaN e e"
#guard value "f inf -2 20 20 N N = NaN NaN e e"
#guard value "f inf inf 20 20 N N = NaN NaN e e"
#guard value "f inf -inf 20 20 N N = NaN NaN e e"
#guard value "f inf nan 20 20 N N = NaN NaN e e"
#guard value "f -inf 0 20 20 N N = NaN NaN e e"
#guard value "f -inf -0 20 20 N N = NaN NaN e e"
#guard value "f -inf 1 20 20 N N = 0.0 0.0 e e"
#guard value "f -inf -2 20 20 N N = 0.0 -0.0 e e"
#guard value "f -inf inf 20 20 N N = 0.0 0.0 e e"
#guard value "f -inf -inf 20 20 N N = 0.0 -0.0 e e"
#guard value "f -inf nan 20 20 N N = NaN NaN e e"
#guard value "f nan 0 20 20 N N = NaN NaN e e"
#guard value "f nan -0 20 20 N N = NaN NaN e e"
#guard value "f nan 1 20 20 N N = NaN NaN e e"
#guard value "f nan -2 20 20 N N = NaN NaN e e"
#guard value "f nan inf 20 20 N N = NaN NaN e e"
#guard value "f nan -inf 20 20 N N = NaN NaN e e"
#guard value "f nan nan 20 20 N N = NaN NaN e e"

/-! ## The imaginary zero along the real axis -/

#guard value "f 5@-2 0 20 20 N N = 0.906403 -0.0 g e"
#guard value "f 5@-2 -0 20 20 N N = 0.906403 0.0 g e"
#guard value "f 187@-7 0 20 20 N N = 0.885603 -0.0 l e"
#guard value "f 187@-7 -0 20 20 N N = 0.885603 0.0 l e"
#guard value "f 188@-7 0 20 20 N N = 0.885625 0.0 g e"
#guard value "f 188@-7 -0 20 20 N N = 0.885625 -0.0 g e"
#guard value "f 10 0 20 20 N N = 3.6288e5 0.0 e e"
#guard value "f 10 -0 20 20 N N = 3.6288e5 -0.0 e e"
#guard value "f -3@-1 0 20 20 N N = 2.363274 0.0 g e"
#guard value "f -3@-1 -0 20 20 N N = 2.363274 -0.0 g e"
#guard value "f -7@-2 0 20 20 N N = 2.76237 -0.0 g e"
#guard value "f -7@-2 -0 20 20 N N = 2.76237 0.0 g e"
#guard value "f -9@-2 0 20 20 N N = -1.742815 -0.0 l e"
#guard value "f -9@-2 -0 20 20 N N = -1.742815 0.0 l e"
#guard value "f -11@-2 0 20 20 N N = -1.004498 0.0 g e"
#guard value "f -11@-2 -0 20 20 N N = -1.004498 -0.0 g e"
#guard value "f -13@-2 0 20 20 N N = 0.536251 0.0 g e"
#guard value "f -13@-2 -0 20 20 N N = 0.536251 -0.0 g e"
#guard value "f -5@-2 0 20 20 N N = 3.921333 0.0 l e"
#guard value "f -5@-2 -0 20 20 N N = 3.921333 -0.0 l e"

/-! ## Overflow and underflow -/

#guard value "f 1@40 1 20 20 N N = -Infinity Infinity l g"
#guard value "f 1@40 1 20 20 F F = -Infinity 2.098577e323228496 l l"
#guard value "f 1@40 1 20 20 C C = -2.098577e323228496 Infinity g g"
#guard value "f 1@40 -1 20 20 N N = -Infinity -Infinity l l"
#guard value "f 1@40 -1 20 20 F F = -Infinity -Infinity l l"
#guard value "f 1@40 -1 20 20 C C = -2.098577e323228496 -2.098577e323228496 g g"
#guard value "f 1 1@40 20 20 N N = 0.0 0.0 l l"
#guard value "f 1 1@40 20 20 F F = 0.0 0.0 l l"
#guard value "f 1 1@40 20 20 C C = 2.382565e-323228497 2.382565e-323228497 g g"
#guard value "f -1@40 1 20 20 N N = 0.0 0.0 l l"
#guard value "f -1@40 1 20 20 F F = 0.0 0.0 l l"
#guard value "f -1@40 1 20 20 C C = 2.382565e-323228497 2.382565e-323228497 g g"
#guard value "f 1@40 1@45 20 20 N N = -0.0 0.0 g l"
#guard value "f 1@40 1@45 20 20 F F = -2.382565e-323228497 0.0 l l"
#guard value "f 1@40 1@45 20 20 C C = -0.0 2.382565e-323228497 g g"
#guard value "f 1@28 1@-10 20 20 N N = Infinity Infinity g g"
#guard value "f 1@28 1@-10 20 20 F F = 2.098577e323228496 2.098577e323228496 l l"
#guard value "f 1@28 1@-10 20 20 C C = Infinity Infinity g g"
#guard value "f -1@28 -1@-10 20 20 N N = 0.0 0.0 l l"
#guard value "f -1@28 -1@-10 20 20 F F = 0.0 0.0 l l"
#guard value "f -1@28 -1@-10 20 20 C C = 2.382565e-323228497 2.382565e-323228497 g g"
#guard value "f 1@-1073741000 1@-1073741000 20 20 N N = 1.875896e323228248 -1.875896e323228248 g l"
#guard value "f 1@-1073741000 1@-1073741000 20 20 F F = 1.875895e323228248 -1.875896e323228248 l l"
#guard value "f 1@-1073741000 1@-1073741000 20 20 C C = 1.875896e323228248 -1.875895e323228248 g g"
#guard value "f 1@-1073741000 0 20 20 N N = 3.751793e323228248 -0.0 g e"
#guard value "f 1@-1073741000 0 20 20 F F = 3.75179e323228248 -0.0 l e"
#guard value "f 1@-1073741000 0 20 20 C C = 3.751793e323228248 -0.0 g e"
#guard value "f 3 1@-1073741800 20 20 N N = 2.0 7.37726e-323228490 g g"
#guard value "f 3 1@-1073741800 20 20 F F = 1.999998 7.37725e-323228490 l l"
#guard value "f 3 1@-1073741800 20 20 C C = 2.0 7.37726e-323228490 g g"

/-! ## Gaussian rationals -/

/-- `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `Γ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.gammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 20 20 N N = 0.818164 -0.763314 l l"
#guard valueQ "q -5/2 1/1000000 20 20 N N = -0.945309 -1.042823e-6 g g"
#guard valueQ "q 3 1/1000000000 20 20 F C = 1.999998 1.845569e-9 l g"
#guard valueQ "q -7/2 -1/3 20 20 U D = 0.1530788 -0.0764797 g g"
#guard valueQ "q 0 1 20 20 N N = -0.15495 -0.498016 l l"
#guard valueQ "q 1/3 1/7 20 20 N N = 2.22022 -1.000053 g l"
#guard valueQ "q 100/3 -5/7 20 20 D U = -6.65651e35 -5.03537e35 g l"
#guard valueQ "q -100/3 5/7 20 20 N N = -2.365616e-38 2.667285e-39 l l"
#guard valueQ "q 5 0 20 20 N N = 24.0 0.0 e e"
#guard valueQ "q 1/2 0 20 20 N N = 1.772453 0.0 l e"
#guard valueQ "q -5/2 0 20 20 F C = -0.94531 0.0 l e"
#guard valueQ "q 0 0 20 20 N N = NaN NaN e e"
#guard valueQ "q -2 0 20 20 N N = NaN NaN e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"
#guard valueQ "q 2 300000000 20 20 N N = 1.0894e-204656440 -8.46795e-204656442 l l"
#guard valueQ "q -200000000 1/2 20 20 N N = -0.0 0.0 g l"
#guard valueQ "q 200000000 1/2 20 20 N N = -Infinity -Infinity l l"
