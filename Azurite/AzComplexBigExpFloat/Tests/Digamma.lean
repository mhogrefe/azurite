/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.DigammaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex digamma function on `AzComplexBigExpFloat`

`digammaPrecRound`: arguments in both half planes, nearly real ones, the neighborhoods of the poles and of `0`, large arguments, the
real axis, exponents at the ends of the range of the bounded type, and special values.  The values without extreme exponents agreed
with mpmath's `digamma`, as did 3,127 results for random and for hard arguments, precisions and rounding modes (2026-12-29).  Then
Gaussian rational arguments (`digammaGaussianRatPrecRound`): both half planes, the reflection, arguments next to the real axis and
to the pole at `0`, the real axis and the poles; 657 random and hard ones agreed with mpmath.  At the end: arguments next to the
poles `−n`, a large real part with `b/a` a float, and exponents up to `10^22` (2026-12-30; 400 more hard cases agreed with mpmath).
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

/-- `b a b p p' m m' = x y c d`: the parts of `ψ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.digammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 53 53 N N = 13967921928139089920@-3:53 9930565302228963328@1:53 g g"
#guard value "b -1 1 53 53 N N = 10969362277872162816@0:53 11882811678755563520@2:53 g g"
#guard value "b 3@-2 5@-1 53 53 N N = 16871624826095998976@0:53 13555939255833587712@1:53 l l"
#guard value "b -7@-1 3@-2 53 53 F C = 12967103328802938880@1:53 13379412739486707712@2:53 l g"
#guard value "b 10 10 24 113 U D = 12101795621837471744@2:24 275905989340032736684231401557103149056@0:113 g l"
#guard value "b 5@-1 -3 53 53 N N = 11817666036666808320@1:53 -18074217894221373440@0:53 g g"
#guard value "b -5@-1 -1@-1 64 64 C F = 10297968868761280685@1:64 -12532637666048049960@2:64 g l"
#guard value "b 100 3 53 53 D U = 10608298630853834752@3:53 17792323880217731072@-5:53 l g"
#guard value "b -41@-1 7@-3 113 24 N N = 259081100071561712090323618429079814144@2:113 14177835203287842816@2:24 g l"
#guard value "b 1 1 1 1 N N = 9223372036854775808@-2:1 9223372036854775808@1:1 g l"
#guard value "b -5 -40 53 53 N N = 17055028156595496960@2:53 -15748413277520517120@1:53 l l"
#guard value "b 3 1 53 53 N N = 18348059907355981824@0:53 13896819505722480640@-1:53 l g"

/-! ## Nearly real arguments -/

#guard value "b 3@-1 1@-200 53 53 N N = 10769939379825954816@-4:53 17244056952988211200@-200:53 l g"
#guard value "b 1 1@-60 53 53 N N = -10647749645774669824@0:53 15171838874637735936@-59:53 l l"
#guard value "b -5@-1 1@-300 53 53 F C = 10174824111597987840@1:53 10998002594756677632@-296:53 l g"
#guard value "b 7 -1@-100 53 53 N N = 17273386667406866432@1:53 -11329634406272354304@-102:53 g l"
#guard value "b 2 1@-1000 24 24 N N = 15597988610979135488@-1:24 11896933515838619648@-1000:24 l l"
#guard value "b -7@-2 3@-150 64 64 U D = -10711524508799186013@2:64 16689954749411466579@-144:64 l l"

/-! ## Next to the poles -/

#guard value "b 0 1@-20 53 53 N N = -10647749645754503168@0:53 9223372036868575232@21:53 l g"
#guard value "b -1 1@-30 53 53 N N = 15597988855869763584@-1:53 9223372036854775808@31:53 l l"
#guard value "b -2 -1@-10 53 53 N N = 17022367820388939776@0:53 -9223397500946128896@11:53 g g"
#guard value "b 1@-30 1@-30 53 53 N N = -9223372046771265536@30:53 9223372036854775808@30:53 l l"
#guard value "b -3 3@-2 53 53 F C = 11788836103114174464@1:53 13783202375554770944@2:53 l g"
#guard value "b -1@-40 3@-45 53 53 N N = 18286027039175776256@40:53 13714520279389095936@37:53 l g"

/-! ## Large arguments -/

#guard value "b 1@40 1 53 53 N N = 15982885806503057408@5:53 9223372036858970112@-39:53 l g"
#guard value "b 1 1@40 53 53 N N = 15982885806503319552@5:53 14488038916150050816@1:53 l l"
#guard value "b -1@30 1@10 53 53 N N = 11987164355146186752@5:53 14488034518107736064@2:53 l l"
#guard value "b 12345 -6789 53 53 N N = 11013965661471072256@4:53 -9275275052238551040@0:53 l l"
#guard value "b 1@200 1@200 24 24 U U = 10014277138993119232@8:24 14488039319320657920@0:24 g g"

/-! ## Extreme exponents -/

#guard value "b 3 1@-10000000000000000000000 53 53 N N = 17022366464789657600@0:53 14570495314277066752@-10000000000000000000001:53 l g"
#guard value "b -5@-1 -1@-10000000000000000000000 53 53 N N = 10174824111597987840@1:53 -10998002594756677632@-9999999999999999999996:53 l l"

/-! ## The real axis -/

#guard value "b 1 0 53 53 N N = -10647749645774669824@0:53 0 l e"
#guard value "b 5@-1 0 53 53 N N = 12970950593712156672@0:53 0 g e"
#guard value "b -5@-1 0 53 53 F C = 10174824111597987840@1:53 0 l e"
#guard value "b 3 0 24 24 N N = 17022366342344343552@0:24 0 l e"
#guard value "b -41@-2 0 53 53 N N = 12721009420316469248@3:53 0 g e"
#guard value "b 0 0 53 53 N N = NaN NaN e e"
#guard value "b -2 0 53 53 N N = NaN NaN e e"
#guard value "b inf 0 53 53 N N = Infinity 0 e e"
#guard value "b -inf 0 53 53 N N = NaN NaN e e"

/-! ## Special values -/

#guard value "b nan 1 53 53 N N = NaN NaN e e"
#guard value "b 1 nan 53 53 N N = NaN NaN e e"
#guard value "b inf 1 53 53 N N = Infinity 0 e e"
#guard value "b inf -1 53 53 N N = Infinity 0 e e"
#guard value "b -inf 1 53 53 N N = NaN NaN e e"
#guard value "b 1 inf 53 53 N N = Infinity 14488038916154245120@1:53 e l"
#guard value "b 1 -inf 53 53 F C = Infinity -14488038916154245120@1:53 e g"
#guard value "b 0 inf 24 24 N N = Infinity 14488039319320657920@1:24 e g"
#guard value "b inf inf 53 53 N N = NaN NaN e e"
#guard value "b -inf -inf 53 53 N N = NaN NaN e e"
#guard value "b 1 1 0 53 N N = NaN NaN e e"
#guard value "b 1 1 53 0 N N = NaN NaN e e"

/-- `n` or `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `ψ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.digammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Gaussian rationals -/

#guard valueQ "q 1/2 1/2 53 53 N N = -16013754347224086528@0:53 13287738731189231616@1:53 g l"
#guard valueQ "q -5/2 1/1000000 53 53 N N = 10174824111598487552@1:53 11532241568760338432@-16:53 l l"
#guard valueQ "q 3 1/1000000000 53 53 F C = 17022366464789657600@0:53 15644950215335311360@-31:53 l g"
#guard valueQ "q -7/2 -1/3 30 30 U D = 12841510228545503232@1:30 -10929533518719483904@2:30 g g"
#guard valueQ "q 0 1 53 53 N N = 13967921928139089920@-3:53 9576968669541869568@2:53 g g"
#guard valueQ "q -3 1/2 53 53 N N = 11677030673039986688@1:53 15146574002466052096@2:53 l l"
#guard valueQ "q 1/4 -22/7 40 40 N N = 10552210740926742528@1:40 -15226519029750431744@1:40 g g"
#guard valueQ "q 22/7 355/113 64 64 C F = 13022518358168267736@1:64 16029518352871722321@0:64 g l"
#guard valueQ "q -1001/10 1/7 53 53 N N = 17482468056426039296@3:53 11919343853630627840@3:53 l l"

/-! ## Next to the real axis and to the pole at 0 -/

#guard valueQ "q 1/3 1/1000000000000000000000000000000 53 53 N N = -14443956392564234240@2:53 14754731728644855808@-96:53 l g"
#guard valueQ "q -5/2 -1/1267650600228229401496703205376 53 53 F C = 10174824111597987840@1:53 -10998002594756675584@-96:53 l g"
#guard valueQ "q -2 1/1000000000000000000000000000000 53 53 N N = 17022366464789657600@0:53 14551915228366852096@100:53 l g"
#guard valueQ "q 1/1048576 1/1048576 53 53 N N = -9223382191312543744@20:53 9223372036882372608@20:53 l l"
#guard valueQ "q 0 1/1267650600228229401496703205376 53 53 N N = -10647749645774669824@0:53 9223372036854775808@101:53 l l"
#guard valueQ "q -1/1000000000000000000000000000000 3/1000000000000000000000000000000 64 24 U D = 11641532182693481446@97:64 17462297437291937792@98:24 g l"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q -5/2 0 53 53 N N = 10174824111597987840@1:53 0 l e"
#guard valueQ "q 7/3 0 53 53 F C = 11399464706153883648@0:53 0 l e"
#guard valueQ "q -22/7 0 40 70 U D = 18030430130014257152@3:40 0 g e"
#guard valueQ "q 1/3 0 10 10 N N = -14447547604604551168@2:10 0 l e"
#guard valueQ "q -1001/10 0 64 64 C F = 16463701060055855663@4:64 0 g e"
#guard valueQ "q 5 0 53 53 N N = 13891483587226781696@1:53 0 g e"
#guard valueQ "q 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 53 N N = NaN NaN e e"

/-! ## Next to the poles −n -/

#guard value "b -256 -1@-69631 227 40 N N = 80289211334398921310396396955406836694978735856620951328845536502672894459904@3:227 -9223372036854775808@69632:40 l g"
#guard value "b -2 1@-32000000 53 53 N N = 17022366464789657600@0:53 9223372036854775808@32000001:53 l l"
#guard value "b -3 3@-200 24 24 F C = 11585639783782678528@1:24 12297829748976910336@199:24 l g"
#guard value "b -7 -1@-60 53 53 U D = 9295505622050203648@2:53 -9223372036854775808@61:53 g g"
#guard value "b -8388607@-22 1@-40 53 53 N N = -18446740014989656064@22:53 18446744073444151296@4:53 l l"
#guard value "b -1000000 1@-100 64 64 C F = 15928199795860607110@4:64 9223372036854775808@101:64 g l"

/-! ## A large real part -/

#guard value "b 1@20 1 53 53 N N = 15982885256747941888@4:53 9223376434899888128@-19:53 l l"
#guard value "b 1@20 -1 10 10 F C = 15978771477910519808@4:10 -9223372036854775808@-19:10 l g"
#guard value "b 3@7 5@-1 113 113 N N = 253057836795437780006592142979124953088@3:113 283934167634803767277889323987190087680@-7:113 g l"
#guard value "b 1@1000000 1 53 53 N N = 12193974156572966912@20:53 9223372036854775808@-999999:53 l l"
#guard value "b 1@1000000 3@400000 53 53 U D = 12193974156572968960@20:53 13835058055282163712@-599998:53 g l"

/-! ## Large exponents -/

#guard value "b 0 1@32000000 53 53 N N = 12193974156572966912@25:53 14488038916154245120@1:53 l l"
#guard value "b -5 1@1000000 53 53 N N = 12193974156572966912@20:53 14488038916154245120@1:53 l l"
#guard value "b 1@32000000 1@32000000 53 53 N N = 12193974347103813632@25:53 14488038916154245120@0:53 g l"
#guard value "b -1@1000000 3 53 53 N N = 12193974156572966912@20:53 14488039104858406912@2:53 l l"
#guard value "b 1@10000000000000000000000 1 53 53 N N = 13538030870311432192@73:53 9223372036854775808@-9999999999999999999999:53 g l"
#guard value "b -1@10000000000000000000000 -1 53 53 N N = 13538030870311432192@73:53 -14542251320656351232@2:53 g l"
#guard value "b 1 1@10000000000000000000000 53 53 N N = 13538030870311432192@73:53 14488038916154245120@1:53 g l"

/-! ## Next to the poles −n, and a large real part -/

#guard valueQ "q -200 1/1267650600228229401496703205376 53 53 N N = 12222847863945740288@3:53 9223372036854775808@101:53 l l"
#guard valueQ "q -7 -1/1048576000 53 53 F C = 9295505622050201600@2:53 -18014398509481984000@30:53 l g"
#guard valueQ "q -3000001/1000000 1/1000000 40 40 U D = 17592230240032129024@19:40 17592186044516663296@19:40 g l"
#guard valueQ "q 1000000 1/3 53 53 N N = 15928198642939166720@4:53 12895215190162087936@-21:53 g g"
#guard valueQ "q 100000000000000000000 -1 53 53 N N = 13273499349499959296@6:53 -13611294676837537792@-66:53 g g"
