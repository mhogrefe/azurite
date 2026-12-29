/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.ReciprocalGammaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the reciprocal of the complex gamma function on `AzComplexBigExpFloat`

Arguments in both half planes, nearly real ones, the places where a part is next to a short number (the real part at `1`, `2`, `3`, the
imaginary part at the zeros `−1, −2, …`, and the neighborhood of the zero at `0`), large arguments, exponents `±10^22`, the real axis,
and special values.  The values without extreme exponents agreed with mpmath, as did 1,999 results for random and for hard arguments,
precisions and rounding modes (2026-12-29).  The last section has Gaussian rational arguments (`reciprocalGammaGaussianRatPrecRound`):
both half planes, the reflection next to half-integers, the real axis and the zeros; the values off the real axis agreed with mpmath, as
did 207 random ones.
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

/-- `b a b p p' m m' = x y c d`: the parts of `1/Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.reciprocalGammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 53 53 N N = 16885636674141616128@1:53 10507406376633088000@0:53 g g"
#guard value "b -1 1 53 53 N N = -11631933485825071104@1:53 -11069669931229079552@2:53 g l"
#guard value "b 3@-2 5@-1 53 53 N N = 18262717636807546880@4:53 -13867586376136726528@2:53 g g"
#guard value "b -7@-1 3@-2 53 53 F C = 10620309276379879424@4:53 -18341524228690851840@4:53 l g"
#guard value "b 10 10 24 113 U D = 15099457944317591552@-13:24 170977066486136509601346197509970460672@-11:113 g l"
#guard value "b 5@-1 -3 53 53 N N = -9531870132864593920@3:53 12591770563477467136@1:53 l g"
#guard value "b -5@-1 -1@-1 64 64 C F = -9991919990595382316@2:64 -12357341191451997845@1:64 g l"
#guard value "b 100 3 53 53 D U = 11709569111920320512@-519:53 -16752012534550054912@-518:53 l l"
#guard value "b -41@-1 7@-3 113 24 N N = 222628265019477102878168523119110750208@65:113 12483475690257121280@64:24 g g"
#guard value "b 1 1 1 1 N N = 9223372036854775808@2:1 9223372036854775808@0:1 g l"
#guard value "b -5 -40 53 53 N N = -11541384165888616448@118:53 -12912114536381919232@119:53 l l"

/-! ## Nearly real arguments -/

#guard value "b 3@-1 1@-200 53 53 N N = 10407460856758233088@1:53 -12152575227077171200@-204:53 l g"
#guard value "b -5@-1 1@-300 53 53 F C = -9756994553210845184@1:53 10763493334114011136@-299:53 l g"
#guard value "b 7@-2 -1@-100 64 64 U D = 10035630620778566303@1:64 9934168530456324850@-101:64 g l"
#guard value "b -13@-2 3@-1000 53 53 N N = 17199738026822639616@1:53 -14403520304989419520@-995:53 l g"

/-! ## The real part at `1`, `2`, `3` -/

#guard value "b 1 1@-100 53 53 N N = 9223372036854775808@1:53 10647749645774669824@-100:53 l g"
#guard value "b 1 1@-100 53 53 F F = 9223372036854775808@1:53 10647749645774667776@-100:53 l l"
#guard value "b 1 1@-100 53 53 C C = 9223372036854777856@1:53 10647749645774669824@-100:53 g g"
#guard value "b 1 -1@-100 53 53 D U = 9223372036854775808@1:53 -10647749645774669824@-100:53 l l"
#guard value "b 2 1@-100 53 53 N N = 9223372036854775808@1:53 -15597988855869763584@-101:53 l g"
#guard value "b 2 1@-100 53 53 F C = 9223372036854775808@1:53 -15597988855869763584@-101:53 l g"
#guard value "b 2 3@-30 53 53 U D = 9223372036854777856@1:53 -11698491641902321664@-29:53 g g"
#guard value "b 3 1@-100 53 53 N N = 9223372036854775808@0:53 -17022366464789657600@-101:53 g g"
#guard value "b 3 1@-100 53 53 C F = 9223372036854775808@0:53 -17022366464789659648@-101:53 g l"
#guard value "b 3 -1@-1000 2 2 U U = 9223372036854775808@0:2 9223372036854775808@-1000:2 g g"
#guard value "b 4 1@-100 53 53 N N = 12297829382473033728@-2:53 -15447520770684116992@-102:53 l l"
#guard value "b 1 1@-20 64 64 N N = 9223372036860277712@1:64 10647749645775374420@-20:64 l l"
#guard value "b 1 1@-10000000000000000000000 53 53 N N = 9223372036854775808@1:53 10647749645774669824@-10000000000000000000000:53 l g"
#guard value "b 1 1@-10000000000000000000000 53 53 C C = 9223372036854777856@1:53 10647749645774669824@-10000000000000000000000:53 g g"

/-! ## The imaginary part at the zeros `−1, −2, …` -/

#guard value "b -1 1@-100 53 53 N N = -15597988855869763584@-201:53 -9223372036854775808@-99:53 g g"
#guard value "b -1 1@-100 53 53 F F = -15597988855869765632@-201:53 -9223372036854777856@-99:53 l l"
#guard value "b -1 1@-100 53 53 C C = -15597988855869763584@-201:53 -9223372036854775808@-99:53 g g"
#guard value "b -2 1@-100 53 53 N N = 17022366464789657600@-199:53 9223372036854775808@-98:53 l l"
#guard value "b -2 -1@-100 53 53 U D = 17022366464789659648@-199:53 -9223372036854775808@-98:53 g g"
#guard value "b -3 1@-100 53 53 F C = -17378460867019632640@-197:53 -13835058055282163712@-97:53 l g"
#guard value "b -10 3@-200 53 53 N N = 10556185485072781312@-373:53 11969723384620646400@-176:53 g g"
#guard value "b -25 1@-1000 53 53 D D = -11977390144613402624@-1914:53 -14792642634707435520@-916:53 g g"
#guard value "b -25 1@-1000 53 53 U U = -11977390144613404672@-1914:53 -14792642634707437568@-916:53 l l"
#guard value "b -100 1@-1000 53 53 N N = 18064744982936164352@-1473:53 15673848823513276416@-475:53 l l"
#guard value "b -1 1@-10000000000000000000000 53 53 N N = -15597988855869763584@-20000000000000000000001:53 -9223372036854775808@-9999999999999999999999:53 g g"
#guard value "b -3 1@-18 64 64 N N = -17378460867335913133@-33:64 -13835058055425932398@-15:64 g g"

/-! ## Next to the zero at `0` -/

#guard value "b 1@-100 1@-100 53 53 N N = 9223372036854775808@-99:53 9223372036854775808@-99:53 l l"
#guard value "b 1@-100 1@-100 53 53 F C = 9223372036854775808@-99:53 9223372036854777856@-99:53 l g"
#guard value "b 0 1@-100 53 53 N N = -10647749645774669824@-200:53 9223372036854775808@-99:53 l l"
#guard value "b 0 1@-100 53 53 F F = -10647749645774669824@-200:53 9223372036854775808@-99:53 l l"
#guard value "b 0 1@-100 53 53 C C = -10647749645774667776@-200:53 9223372036854777856@-99:53 g g"
#guard value "b 0 -1@-100 53 53 D U = -10647749645774667776@-200:53 -9223372036854777856@-99:53 g l"
#guard value "b 1@-1000 -3@-1200 53 53 N N = 9223372036854775808@-999:53 -13835058055282163712@-1198:53 l g"
#guard value "b -1@-50 1@-50 53 53 U D = -9223372036854777856@-49:53 18446744073709531136@-50:53 l l"
#guard value "b -3@-1200 1@-1000 24 24 N N = -13835058055282163712@-1198:24 9223372036854775808@-999:24 g g"
#guard value "b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 N N = 9223372036854775808@-9999999999999999999999:53 9223372036854775808@-9999999999999999999999:53 l l"
#guard value "b 0 1@-10000000000000000000000 53 53 C F = -10647749645774667776@-20000000000000000000000:53 9223372036854775808@-9999999999999999999999:53 g l"
#guard value "b 1@-18 1@-18 53 53 N N = 9223372037030836224@-17:53 9223412654620174336@-17:53 l g"

/-! ## Large arguments -/

#guard value "b 1000 1000 53 53 N N = -9713592471835979776@-7886:53 -14322398895563999232@-7886:53 l g"
#guard value "b -1000 1@-1 53 53 N N = -10948007611673706496@8528:53 -16940831515518537728@8529:53 g l"
#guard value "b 1@20 1 53 53 N N = 10483443051471640576@-19458737:53 -9316601524596656128@-19458735:53 l l"
#guard value "b 1 1@20 20 20 N N = 14925368969756934144@2376251:20 -16648593961551659008@2376248:20 l l"

/-! ## The real axis -/

#guard value "b 0 0 53 53 N N = 0 0 e e"
#guard value "b 1 0 53 53 N N = 9223372036854775808@1:53 0 e e"
#guard value "b 2 0 53 53 N N = 9223372036854775808@1:53 0 e e"
#guard value "b 5 0 53 53 N N = 12297829382473033728@-4:53 0 l e"
#guard value "b -1 0 53 53 N N = 0 0 e e"
#guard value "b -2 0 53 53 N N = 0 0 e e"
#guard value "b 1@-1 0 53 53 N N = 10407460856758233088@0:53 0 l e"
#guard value "b -3@-1 0 53 53 F C = 15611191285137348608@-1:53 0 l e"
#guard value "b 7@-2 0 53 53 U D = 10035630620778567680@1:53 0 g e"
#guard value "b inf 0 53 53 N N = 0 0 e e"
#guard value "b -inf 0 53 53 N N = NaN NaN e e"

/-! ## Special values and the precision `0` -/

#guard value "b nan 1 53 53 N N = NaN NaN e e"
#guard value "b 1 nan 53 53 N N = NaN NaN e e"
#guard value "b nan 0 53 53 N N = NaN NaN e e"
#guard value "b inf 1 53 53 N N = 0 0 e e"
#guard value "b inf -3@-2 53 53 N N = 0 0 e e"
#guard value "b inf inf 53 53 N N = NaN NaN e e"
#guard value "b inf -inf 53 53 N N = NaN NaN e e"
#guard value "b -inf 1 53 53 N N = NaN NaN e e"
#guard value "b -inf inf 53 53 N N = NaN NaN e e"
#guard value "b 1 inf 53 53 N N = NaN NaN e e"
#guard value "b 1 -inf 53 53 N N = NaN NaN e e"
#guard value "b 0 inf 53 53 N N = NaN NaN e e"
#guard value "b 1 1 0 53 N N = NaN NaN e e"
#guard value "b 1 1 53 0 N N = NaN NaN e e"
#guard value "b 0 0 0 0 N N = NaN NaN e e"

/-! ## Gaussian rationals -/

/-- `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `1/Γ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 53 53 N N = 12054293726125801472@0:53 11246167151922610176@0:53 g l"
#guard valueQ "q -5/2 1/1000000 53 53 N N = -9756994553251444736@1:53 11286340786363658240@-19:53 l l"
#guard valueQ "q 3 1/1000000000 53 53 F C = 18446744073709549568@-1:53 -18277626816699678720@-31:53 l g"
#guard valueQ "q -7/2 -1/3 30 30 U D = 12054249973093498880@3:30 12044866706502320128@2:30 g l"
#guard valueQ "q 0 1 53 53 N N = -10507406376633088000@0:53 16885636674141616128@1:53 l g"
#guard valueQ "q -3 1/2 53 53 N N = -11522052283768256512@2:53 -15812207036132790272@2:53 g g"
#guard valueQ "q 1/4 -22/7 40 40 N N = 10632942624643743744@7:40 11372937758197678080@3:40 l g"
#guard valueQ "q 1/3 1/7 64 64 N N = 13814314551736597440@-1:64 12444765513516278516@-2:64 l g"
#guard valueQ "q 100/3 -5/7 20 20 D U = -11714583910418481152@-119:20 17723142277330632704@-120:20 g g"
#guard valueQ "q -100/3 5/7 20 20 N N = -18102552953750552576@125:20 -16328838388008353792@122:20 l l"
#guard valueQ "q 1/2 1/3 1 1 N N = 9223372036854775808@0:1 9223372036854775808@0:1 l g"
#guard valueQ "q 49/100 1/10 24 24 C F = 10256642487103782912@0:24 16502066444964462592@-3:24 g l"
#guard valueQ "q 51/100 1/10 24 24 C F = 10670195198589403136@0:24 16319969727218712576@-3:24 g l"
#guard valueQ "q -49/100 1/10 24 24 N N = -10864790065008082944@-1:24 17259843261757915136@-8:24 l g"
#guard valueQ "q -3/2 1/1000 24 24 N N = 15611260815838019584@-1:24 -11240616333521453056@-11:24 g l"
#guard valueQ "q 5 0 53 53 N N = 12297829382473033728@-4:53 0 l e"
#guard valueQ "q 1/2 0 53 53 N N = 10407460856758233088@0:53 0 l e"
#guard valueQ "q -5/2 0 53 53 F C = -9756994553210845184@1:53 0 l e"
#guard valueQ "q 0 0 53 53 N N = 0 0 e e"
#guard valueQ "q -2 0 53 53 N N = 0 0 e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"
#guard valueQ "q 1 1 5 0 N N = NaN NaN e e"
