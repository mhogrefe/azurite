/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.GammaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex gamma function on `AzComplexBigExpFloat`

Arguments in both half planes, nearly real ones, the neighborhoods of the positive integers and of the poles at `0`, `−1`, `−2`
(where a part is next to a short number), tiny and large arguments, exponents `±10^22`, the real axis, and special values.  The values
without extreme exponents agreed with mpmath, as did 1,036 results for random and for hard arguments, precisions and rounding modes
(2026-12-29).  The last section has Gaussian rational arguments (`gammaGaussianRatPrecRound`): both half planes, the reflection next
to half-integers, the real axis and the poles; the values off the real axis agreed with mpmath, as did 207 random ones.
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

/-- `b a b p p' m m' = x y c d`: the parts of `Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.gammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 53 53 N N = 18373535148953575424@-1:53 -11433279307794954240@-2:53 g g"
#guard value "b -1 1 53 53 N N = -12656895495056097280@-2:53 12045087401425526784@-1:53 l g"
#guard value "b 3@-2 5@-1 53 53 N N = 17984513473823094784@-4:53 13656335217513320448@-6:53 g g"
#guard value "b -7@-1 3@-2 53 53 F C = 16090311775353128960@-5:53 13894173681513838592@-4:53 l g"
#guard value "b 10 10 24 113 U D = 12824919130658308096@11:24 -290443127154993308585522566426391609344@12:113 g g"
#guard value "b 1@-3 -1@-2 53 53 N N = 10794809057533186048@1:53 13875382112575887360@2:53 g g"
#guard value "b 2 -1 53 53 N N = 12045087401425526784@0:53 -12656895495056097280@-1:53 g l"
#guard value "b -25@-1 7 64 64 N N = -13922846422419093533@-57:64 18293337819720079199@-58:64 g l"
#guard value "b 1@20 1 53 53 N N = 9521212588884369408@19458735:53 16922940924290467840@19458736:53 l l"
#guard value "b 3 1@8 53 53 N N = 15492334680630409216@-560:53 -9733613888240168960@-558:53 g l"
#guard value "b 1@60 1 53 53 N N = -12250979886192371712@67511976139180278220:53 -11370168628866816000@67511976139180278220:53 g g"
#guard value "b -1@60 1@-3 53 53 N N = -17544925434501363712@-67511976139180278277:53 -9273123204429268992@-67511976139180278277:53 l g"
#guard value "b 1 1 1 2 N N = 9223372036854775808@0:1 -9223372036854775808@-2:2 g g"
#guard value "b 1 1 200 200 N N = 115332549368684658101535152396829651655023525349895016658343461292544723255296@-1:200 -71767857384120341789044221579677123915927466185106108859321783568494246232064@-2:200 l l"

/-! ## Nearly real arguments -/

#guard value "b 7@-1 -1@-200 53 53 N N = 15326251204741406720@2:53 -16907255792707641344@-198:53 g g"
#guard value "b 5@-1 3@-10000000000000000000000 53 53 N N = 12261000963793125376@1:53 12932106372973293568@-9999999999999999999998:53 g l"
#guard value "b 5@-1 3@-10000000000000000000000 53 53 F F = 12261000963793123328@1:53 12932106372973293568@-9999999999999999999998:53 l l"
#guard value "b 5@-1 3@-10000000000000000000000 53 53 C C = 12261000963793125376@1:53 12932106372973295616@-9999999999999999999998:53 g g"
#guard value "b -5@-1 1@-10000000000000000000000 53 53 N N = -17437868037394667520@0:53 -9618349962073679872@-9999999999999999999999:53 l g"

/-! ## Next to the positive integers -/

#guard value "b 3 1@-60 53 53 N N = 9223372036854775808@2:53 17022366464789657600@-59:53 g l"
#guard value "b 3 1@-40 53 53 N N = 9223372036854775808@2:53 17022366464789657600@-39:53 g l"
#guard value "b 3 1@-40 53 53 F F = 18446744073709549568@1:53 17022366464789657600@-39:53 l l"
#guard value "b 3 1@-40 53 53 C C = 9223372036854775808@2:53 17022366464789659648@-39:53 g g"
#guard value "b 1 1@-10000000000000000000000 53 53 N N = 9223372036854775808@1:53 -10647749645774669824@-10000000000000000000000:53 g l"
#guard value "b 1 1@-10000000000000000000000 53 53 F F = 18446744073709549568@0:53 -10647749645774669824@-10000000000000000000000:53 l l"
#guard value "b 1 -1@-10000000000000000000000 53 53 D U = 18446744073709549568@0:53 10647749645774669824@-10000000000000000000000:53 l g"
#guard value "b 100 1@-1000 53 53 F N = 10031263247048495104@519:53 11536358630961524736@-479:53 l g"
#guard value "b 30 1@-20 53 53 N N = 16083071375202979840@103:53 13608040013282254848@85:53 l g"

/-! ## Next to the poles at `0`, `−1`, `−2`, `−3` -/

#guard value "b 0 1@-50 53 53 N N = -10647749645774669824@0:53 -9223372036854775808@51:53 l l"
#guard value "b 0 1@-50 53 53 F F = -10647749645774669824@0:53 -9223372036854775808@51:53 l l"
#guard value "b 0 1@-10000000000000000000000 53 53 C C = -10647749645774667776@0:53 -18446744073709549568@10000000000000000000000:53 g g"
#guard value "b -1 1@-40 53 53 N N = -15597988855869763584@-1:53 9223372036854775808@41:53 g g"
#guard value "b -1 1@-40 53 53 C F = -15597988855869763584@-1:53 18446744073709549568@40:53 g l"
#guard value "b -1 1@-10000000000000000000000 53 53 F C = -15597988855869765632@-1:53 9223372036854775808@10000000000000000000001:53 l g"
#guard value "b -2 1@-60 53 53 N N = 17022366464789657600@-1:53 -9223372036854775808@60:53 l l"
#guard value "b -2 1@-60 53 53 F F = 17022366464789657600@-1:53 -9223372036854775808@60:53 l l"
#guard value "b -2 -1@-10000000000000000000000 53 53 C C = 17022366464789659648@-1:53 9223372036854775808@10000000000000000000000:53 g g"
#guard value "b -3 1@-10000000000000000000000 53 53 N N = -15447520770684116992@-2:53 12297829382473033728@9999999999999999999998:53 l l"

/-! ## Tiny arguments -/

#guard value "b 1@-100 1@-100 53 53 N N = 9223372036854775808@100:53 -9223372036854775808@100:53 g l"
#guard value "b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 N N = 9223372036854775808@10000000000000000000000:53 -9223372036854775808@10000000000000000000000:53 g l"
#guard value "b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 F F = 18446744073709549568@9999999999999999999999:53 -9223372036854775808@10000000000000000000000:53 l l"
#guard value "b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 C C = 9223372036854775808@10000000000000000000000:53 -18446744073709549568@9999999999999999999999:53 g g"
#guard value "b -3@-50 1@-90 53 53 N N = -12297829382473054208@49:53 -16397105843297378304@7:53 l g"
#guard value "b 1@-10000 1@-100000000 53 53 F C = 18446744073709549568@10000:53 -18446744073709549568@-99980000:53 l g"
#guard value "b 1@-100000000 -1@-10000 53 53 N N = -10647749645774669824@0:53 9223372036854775808@10001:53 l g"
#guard value "b -2047@-1 1@-5 53 53 N N = 14023446977603866624@-8762:53 12344055475440852992@-8764:53 l g"

/-! ## The real axis -/

#guard value "b 5 0 53 53 N N = 13835058055282163712@5:53 0 e e"
#guard value "b 1@-1 0 53 53 N N = 16348001285057501184@1:53 0 g e"
#guard value "b -3@-1 0 53 53 F F = 10898667523371665408@2:53 0 l e"
#guard value "b 0 0 53 53 N N = NaN NaN e e"
#guard value "b -1 0 53 53 N N = NaN NaN e e"

/-! ## Special values and the precision `0` -/

#guard value "b inf 0 53 53 N N = Infinity 0 e e"
#guard value "b -inf 0 53 53 N N = NaN NaN e e"
#guard value "b nan 1 53 53 N N = NaN NaN e e"
#guard value "b 1 nan 53 53 N N = NaN NaN e e"
#guard value "b inf 1 53 53 N N = NaN NaN e e"
#guard value "b inf -inf 53 53 N N = NaN NaN e e"
#guard value "b -inf 1 53 53 N N = 0 0 e e"
#guard value "b 1 inf 53 53 N N = 0 0 e e"
#guard value "b -5 -inf 53 53 N N = 0 0 e e"
#guard value "b -inf inf 53 53 N N = 0 0 e e"
#guard value "b 1 1 0 53 N N = NaN NaN e e"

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
      let t := AzComplexBigExpFloat.gammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 53 53 N N = 15092461909869232128@0:53 -14080654846210205696@0:53 l g"
#guard valueQ "q -5/2 1/1000000 53 53 N N = -17437868037300885504@0:53 -10085570929781387264@-19:53 l l"
#guard valueQ "q 3 1/1000000000 53 53 F C = 18446744073709549568@1:53 18277626816699680768@-29:53 l g"
#guard valueQ "q -7/2 -1/3 30 30 U D = 11295213322133045248@-2:30 -11286420905602842624@-3:30 g g"
#guard valueQ "q 0 1 53 53 N N = -11433279307794954240@-2:53 -18373535148953575424@-1:53 g l"
#guard valueQ "q -3 1/2 53 53 N N = -10242736172300752896@-2:53 14056546610282964992@-2:53 l l"
#guard valueQ "q 1/4 -22/7 40 40 N N = 15930136382526193664@-6:40 -17038787469601931264@-10:40 l g"
#guard valueQ "q 1/3 1/7 64 64 N N = 10238944425606508832@2:64 -9223857036509965364@1:64 l l"
#guard valueQ "q 100/3 -5/7 20 20 D U = -9237762445039108096@120:20 -13975953873311891456@119:20 g l"
#guard valueQ "q -100/3 5/7 20 20 N N = -9280757747731660800@-124:20 16742817710005551104@-128:20 l l"
#guard valueQ "q 1/2 1/3 1 1 N N = 9223372036854775808@1:1 -9223372036854775808@1:1 l l"
#guard valueQ "q 49/100 1/10 24 24 C F = 15943523334147276800@1:24 -12825888899914006528@-1:24 g l"
#guard valueQ "q 51/100 1/10 24 24 C F = 15383173725725655040@1:24 -11764215865296289792@-1:24 g l"
#guard valueQ "q -49/100 1/10 24 24 N N = -15657456796879028224@2:24 -12436745346565013504@-4:24 g g"
#guard valueQ "q -3/2 1/1000 24 24 N N = 10898613241701728256@2:24 15694713748386217984@-9:24 l g"
#guard valueQ "q 5 0 53 53 N N = 13835058055282163712@5:53 0 e e"
#guard valueQ "q 1/2 0 53 53 N N = 16348001285057501184@1:53 0 g e"
#guard valueQ "q -5/2 0 53 53 F C = -17437868037394667520@0:53 0 l e"
#guard valueQ "q 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -2 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"
#guard valueQ "q 1 1 5 0 N N = NaN NaN e e"
