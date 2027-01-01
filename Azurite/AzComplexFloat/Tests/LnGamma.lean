/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.LnGamma
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the logarithm of the complex gamma function on `AzComplexFloat`

`lnGammaPrecRound`: combinations of `±0`, some finite numbers, `±∞` and `NaN`; the two sides of the real axis (the sign of the
imaginary zero to the right of `0`, which changes at the minimum of `Γ`; `±π ⌊x⌋` between two poles; `∓0` and `∓π` at `±0`); and
results that underflow.  Other finite values are tested in `AzComplexBigExpFloat/Tests/LnGamma.lean`.  Then `lnAbsGammaPrecRound`, and
Gaussian rational arguments (`lnGammaGaussianRatPrecRound`, `lnAbsGammaGaussianRatPrecRound`).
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

/-- `f a b p p' m m' = x y c d`: the parts of `ln Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.lnGammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Zeros, infinities and `NaN` -/

#guard value "f 0 0 20 20 N N = Infinity -0.0 e e"
#guard value "f 0 -0 20 20 N N = Infinity 0.0 e e"
#guard value "f -0 0 20 20 N N = Infinity -3.141594 e l"
#guard value "f -0 -0 20 20 N N = Infinity 3.141594 e g"
#guard value "f -0 0 20 20 F F = Infinity -3.141594 e l"
#guard value "f 0 1 20 20 N N = -0.650923 -1.872437 g g"
#guard value "f -0 1 20 20 N N = -0.650923 -1.872437 g g"
#guard value "f 0 -2 20 20 N N = -2.569225 1.44115 g g"
#guard value "f 0 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f -0 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f 1 inf 20 20 N N = -Infinity Infinity e e"
#guard value "f 1 -inf 20 20 N N = -Infinity -Infinity e e"
#guard value "f inf 0 20 20 N N = Infinity 0.0 e e"
#guard value "f inf -0 20 20 N N = Infinity -0.0 e e"
#guard value "f inf 1 20 20 N N = Infinity Infinity e e"
#guard value "f inf -1 20 20 N N = Infinity -Infinity e e"
#guard value "f inf inf 20 20 N N = NaN NaN e e"
#guard value "f inf -inf 20 20 N N = NaN NaN e e"
#guard value "f -inf 0 20 20 N N = Infinity NaN e e"
#guard value "f -inf -0 20 20 N N = Infinity NaN e e"
#guard value "f -inf 1 20 20 N N = -Infinity -Infinity e e"
#guard value "f -inf -1 20 20 N N = -Infinity Infinity e e"
#guard value "f -inf inf 20 20 N N = NaN NaN e e"
#guard value "f nan 0 20 20 N N = NaN NaN e e"
#guard value "f nan 1 20 20 N N = NaN NaN e e"
#guard value "f 0 nan 20 20 N N = NaN NaN e e"
#guard value "f 1 nan 20 20 N N = NaN NaN e e"
#guard value "f inf nan 20 20 N N = NaN NaN e e"
#guard value "f nan nan 20 20 N N = NaN NaN e e"

/-! ## The real axis: the side of the axis -/

#guard value "f 1 0 20 20 N N = 0.0 -0.0 e e"
#guard value "f 1 -0 20 20 N N = 0.0 0.0 e e"
#guard value "f 2 0 20 20 N N = 0.0 0.0 e e"
#guard value "f 2 -0 20 20 N N = 0.0 -0.0 e e"
#guard value "f 3@-1 0 20 20 N N = -0.1207823 0.0 l e"
#guard value "f 5@-2 0 20 20 N N = -0.0982718 -0.0 l e"
#guard value "f 5@-2 -0 20 20 N N = -0.0982718 0.0 l e"
#guard value "f 1@-1 0 20 20 N N = 0.572365 -0.0 l e"
#guard value "f 10 0 20 20 N N = 12.80183 0.0 g e"
#guard value "f -1@-1 0 20 20 N N = 1.265512 -3.141594 g l"
#guard value "f -1@-1 -0 20 20 N N = 1.265512 3.141594 g g"
#guard value "f -3@-1 0 20 20 N N = 0.860047 -6.28319 g l"
#guard value "f -5@-1 -0 20 20 F C = -0.0562437 9.42479 l g"
#guard value "f -101@-1 0 20 20 N N = -149.2964 -160.2212 g g"
#guard value "f -101@-1 -0 20 20 U D = -149.2966 160.2212 l l"
#guard value "f -1 0 20 20 N N = Infinity NaN e e"
#guard value "f -1 -0 20 20 N N = Infinity NaN e e"
#guard value "f -2 0 20 20 N N = Infinity NaN e e"
#guard value "f -100 -0 20 20 N N = Infinity NaN e e"

/-! ## Finite values -/

#guard value "f 1 1 53 53 N N = -0.6509231993018564 -0.3016403204675332 l g"
#guard value "f -1 1 53 53 N N = -0.997496789581829 -4.228631137454775 g g"
#guard value "f 3@-2 -5@-1 53 53 N N = -2.7802640568104917 -0.18760235195575867 g g"
#guard value "f -7@-1 3@-2 53 53 F C = -2.911437712359111 -11.520432618772077 l g"
#guard value "f 10 10 24 113 U D = 8.236133 23.948703413782037360149875102755103 g l"
#guard value "f 1 1@-100 53 53 N N = -5.118224914535387e-61 -4.553428719219714e-31 g l"
#guard value "f 2 -1@-100 53 53 N N = -2.006717275604816e-61 -3.3351803329904038e-31 g g"
#guard value "f -1 1@-100 53 53 N N = 69.31471805599453 -4.71238898038469 g g"
#guard value "f -1 -1@-100 53 53 N N = 69.31471805599453 4.71238898038469 g l"
#guard value "f 1@-100 1@-100 53 53 N N = 68.96814446571456 -0.7853981633974483 g g"
#guard value "f 0 1@-100 53 53 N N = 69.31471805599453 -1.5707963267948966 g g"
#guard value "f -0 1@-100 53 53 N N = 69.31471805599453 -1.5707963267948966 g g"
#guard value "f -0 -1@-100 53 53 F C = 69.31471805599452 1.5707963267948968 l g"
#guard value "f 1@20 1 53 53 N N = 13487767.947522834 13.862943134361824 l g"

/-! ## Underflow -/

#guard value "f 3 1@-1073741823 53 53 N N = 0.6931471805599453 4.397187143171941e-323228497 l l"
#guard value "f 3 1@-1073741824 53 53 N N = 0.6931471805599453 2.382564904887951e-323228497 l g"
#guard value "f 3 1@-1073741824 53 53 F F = 0.6931471805599453 0.0 l l"
#guard value "f 5@-2 1@-1073741824 53 53 N N = -0.09827183642181316 -0.0 g g"
#guard value "f 5@-2 1@-1073741824 53 53 F F = -0.09827183642181317 -2.382564904887951e-323228497 l l"
#guard value "f 5@-2 -1@-1073741824 53 53 N N = -0.09827183642181316 0.0 g l"
#guard value "f 1 1@-600000000 53 53 N N = -0.0 -2.3064783990831708e-180617998 g l"
#guard value "f 1 1@-600000000 53 53 F F = -2.382564904887951e-323228497 -2.3064783990831708e-180617998 l l"
#guard value "f 2 1@-600000000 53 53 N N = -0.0 1.6893909775329898e-180617998 g l"

/-! ## The precision `0` -/

#guard value "f 1 1 0 20 N N = NaN NaN e e"
#guard value "f 1 1 20 0 N N = NaN NaN e e"
#guard value "f 0 0 0 0 N N = NaN NaN e e"

/-! ## `ln |Γ(z)|` -/

/-- `a a b p m = x c`: `ln |Γ(a + bi)|` with `p` bits and the mode `m`, and the comparison with the exact value. -/
private def valueA (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, m] =>
      let t := AzComplexFloat.lnAbsGammaPrecRound ⟨f a, f b⟩ p.toNat! (md m)
      s!"{id t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueA "a 1 1 53 N = -0.6509231993018564 l"
#guard valueA "a -1 1 20 F = -0.997498 l"
#guard valueA "a 1 1@-100 53 N = -5.118224914535387e-61 g"
#guard valueA "a 1 1@-600000000 53 N = -0.0 g"
#guard valueA "a 1 1@-600000000 53 F = -2.382564904887951e-323228497 l"
#guard valueA "a 0 0 20 N = Infinity e"
#guard valueA "a -0 -0 20 N = Infinity e"
#guard valueA "a 1 0 20 N = 0.0 e"
#guard valueA "a 2 -0 20 N = 0.0 e"
#guard valueA "a -5@-1 0 20 N = -0.0562437 l"
#guard valueA "a -2 0 20 N = Infinity e"
#guard valueA "a inf 1 20 N = Infinity e"
#guard valueA "a 1 -inf 20 N = -Infinity e"
#guard valueA "a inf inf 20 N = NaN e"
#guard valueA "a nan 0 20 N = NaN e"
#guard valueA "a 1 1 0 N = NaN e"

/-! ## Gaussian rationals -/

/-- `n` or `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `ln Γ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.lnGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 20 20 N N = 0.1123873 -0.75073 g l"
#guard valueQ "q -5/2 1/1000000 20 20 N N = -0.0562437 -9.42477 l g"
#guard valueQ "q 3 1/1000000000 20 20 F C = 0.693147 9.227845e-10 l g"
#guard valueQ "q -7/2 -1/3 20 20 U D = -1.765388 12.10303 l l"
#guard valueQ "q 0 1 20 20 N N = -0.650923 -1.872437 g g"
#guard valueQ "q 1/3 1/7 20 20 N N = 0.889967 -0.4232116 l l"
#guard valueQ "q 100/3 -5/7 20 20 D U = 82.7123 -2.493973 l l"
#guard valueQ "q -100/3 5/7 20 20 N N = -86.6309 -103.7848 g g"
#guard valueQ "q 5 0 20 20 N N = 3.178055 0.0 g e"
#guard valueQ "q 1/2 0 20 20 N N = 0.572365 0.0 l e"
#guard valueQ "q -5/2 0 20 20 F C = -0.0562437 -9.42477 l g"
#guard valueQ "q 0 0 20 20 N N = Infinity NaN e e"
#guard valueQ "q -2 0 20 20 N N = Infinity NaN e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"

/-- `aq a b p m = x c`: `ln |Γ(a + bi)|` for rational `a` and `b`. -/
private def valueAQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, m] =>
      let t := AzComplexFloat.lnAbsGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! (md m)
      s!"{id t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAQ "aq 1/2 1/2 20 N = 0.1123873 g"
#guard valueAQ "aq -5/2 0 20 F = -0.0562437 l"
#guard valueAQ "aq 0 0 20 N = Infinity e"
#guard valueAQ "aq 1 0 20 N = 0.0 e"
