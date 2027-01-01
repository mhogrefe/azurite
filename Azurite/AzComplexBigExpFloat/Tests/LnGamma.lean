/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.LnGammaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the logarithm of the complex gamma function on `AzComplexBigExpFloat`

`lnGammaPrecRound`: arguments in both half planes, nearly real ones, the real part at `1` and `2` (where it is about `b²`), the
neighborhoods of the poles, large arguments, exponents `−10^22`, the real axis (the imaginary part `π ⌊x⌋` between two poles), and
special values.  The values without extreme exponents agreed with mpmath's `loggamma`, as did 3,127 results for random and for hard
arguments, precisions and rounding modes (2026-12-29).  Then `lnAbsGammaPrecRound`, and Gaussian rational arguments
(`lnGammaGaussianRatPrecRound`, `lnAbsGammaGaussianRatPrecRound`): both half planes, the reflection next to half-integers, the real
axis and the poles; the values agreed with mpmath, as did 528 random ones.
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

/-- `b a b p p' m m' = x y c d`: the parts of `ln Γ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexBigExpFloat.lnGammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 53 53 N N = -12007413669161580544@0:53 -11128563587952635904@-1:53 l g"
#guard value "b -1 1 53 53 N N = -18400567991762907136@0:53 -9750559546843443200@3:53 g g"
#guard value "b 3@-2 5@-1 53 53 N N = -12821704878329153536@2:53 13842610296615458816@-2:53 g l"
#guard value "b -7@-1 3@-2 53 53 F C = -13426636591608731648@2:53 -13282154508556500992@4:53 l g"
#guard value "b 10 10 24 113 U D = 9495614414426996736@4:24 254666296322790962657521786278003179520@5:113 g l"
#guard value "b 5@-1 -3 53 53 N N = -13567161620574119936@1:53 -13017017074361827328@2:53 l l"
#guard value "b -5@-1 -1@-1 64 64 C F = -17249285143095014158@0:64 10227523876970997072@4:64 g l"
#guard value "b 100 3 53 53 D U = 12937544205238007808@9:53 15911400460002080768@4:53 l g"
#guard value "b -41@-1 7@-3 113 24 N N = -237925480750825594106227512038511738880@6:113 -18247621418407690240@6:24 g l"
#guard value "b 1 1 1 1 N N = -9223372036854775808@0:1 -9223372036854775808@-1:1 g g"
#guard value "b -5 -40 53 53 N N = -11848984203445118976@7:53 -14201093095091884032@7:53 l l"
#guard value "b 3 1 53 53 N N = 9230185290038353920@0:53 17476545905803151360@0:53 l g"

/-! ## Nearly real arguments -/

#guard value "b 3@-1 1@-200 53 53 N N = -17824312210458707968@-3:53 10769939379825954816@-204:53 g l"
#guard value "b -5@-1 1@-300 53 53 F C = -16600215103789903872@-4:53 -10866029187115683840@4:53 l g"
#guard value "b 7@-2 -1@-100 64 64 U D = -12455407031992676743@-3:64 -18260244063487693914@-102:64 l g"
#guard value "b -13@-2 3@-1000 53 53 N N = -11495152235167285248@0:53 -14488038916154245120@4:53 g g"
#guard value "b 1@-1 1@-10000000000000000000000 53 53 N N = 10558269618895316992@0:53 -18110183468089991168@-9999999999999999999999:53 l l"
#guard value "b -7@-1 -1@-10000000000000000000000 53 53 C F = -12073455654420791296@1:53 14488038916154245120@4:53 g l"

/-! ## The real part at `1` and `2` -/

#guard value "b 1 1@-100 53 53 N N = -15171838874637735936@-200:53 -10647749645774669824@-100:53 g l"
#guard value "b 1 1@-100 53 53 F F = -15171838874637737984@-200:53 -10647749645774669824@-100:53 l l"
#guard value "b 1 1@-100 53 53 C C = -15171838874637735936@-200:53 -10647749645774667776@-100:53 g g"
#guard value "b 1 -1@-100 53 53 D U = -15171838874637735936@-200:53 10647749645774669824@-100:53 g g"
#guard value "b 2 1@-100 53 53 N N = -11896933675565920256@-201:53 15597988855869763584@-101:53 g l"
#guard value "b 2 1@-100 53 53 F C = -11896933675565922304@-201:53 15597988855869765632@-101:53 l g"
#guard value "b 2 3@-30 53 53 U D = -13384050385011662848@-58:53 11698491641902321664@-29:53 l l"
#guard value "b 1 1@-20 64 64 N N = -15171838874633196624@-40:64 -10647749645767947343@-20:64 l g"
#guard value "b 2 1@-20 53 53 N N = -11896933675565230080@-41:53 15597988855872024576@-21:53 g g"
#guard value "b 1 1@-10 113 113 N N = -279870941039559730019235794053554601984@-20:113 -196416182646678506205768277277797810176@-10:113 l g"
#guard value "b 1 1@-10000000000000000000000 53 53 N N = -15171838874637735936@-20000000000000000000000:53 -10647749645774669824@-10000000000000000000000:53 g l"
#guard value "b 1 1@-10000000000000000000000 53 53 C C = -15171838874637735936@-20000000000000000000000:53 -10647749645774667776@-10000000000000000000000:53 g g"
#guard value "b 2 -1@-10000000000000000000000 53 53 F F = -11896933675565922304@-20000000000000000000001:53 -15597988855869765632@-10000000000000000000001:53 l l"
#guard value "b 1267650600228229401496703205377@-100 1@-200 53 53 N N = -10647749645774669824@-100:53 -10647749645774669824@-200:53 l l"
#guard value "b 2535301200456458802993406410751@-100 1@-10000000000000000000000 53 53 N N = -15597988855869763584@-101:53 15597988855869763584@-10000000000000000000001:53 g l"
#guard value "b 3 1@-100 53 53 N N = 12786308645202655232@0:53 17022366464789657600@-100:53 l l"

/-! ## Next to the poles -/

#guard value "b -1 1@-100 53 53 N N = 9989303629064574976@7:53 -10866029187115683840@3:53 g g"
#guard value "b -2 -1@-100 53 53 U D = 9889410592773931008@7:53 18110048645192806400@3:53 g l"
#guard value "b -25 1@-1000 53 53 D D = 11441729476857276416@10:53 -11545156011310413824@7:53 l g"
#guard value "b -100 1@-1000 53 53 N N = 11868166942965336064@9:53 -11375374305261731840@9:53 g g"
#guard value "b 0 1@-100 53 53 N N = 9989303629064574976@7:53 -14488038916154245120@1:53 g g"
#guard value "b 0 -1@-100 53 53 D U = 9989303629064572928@7:53 14488038916154247168@1:53 l g"
#guard value "b 1@-100 1@-100 53 53 N N = 9939357110919251968@7:53 -14488038916154245120@0:53 g g"
#guard value "b -1@-50 1@-50 53 53 U D = 9889410592773931008@6:53 -10866029187115685888@2:53 g g"
#guard value "b 1@-1000 -3@-1200 53 53 N N = 12486629536330719232@10:53 13835058055282163712@-198:53 g g"
#guard value "b 0 1@-10000000000000000000000 53 53 C F = 13538030870311432192@73:53 -14488038916154247168@1:53 g l"
#guard value "b -3 1@-10000000000000000000000 53 53 N N = 13538030870311432192@73:53 -12677034051634964480@4:53 g g"
#guard value "b 1@-10000000000000000000000 1@-10000000000000000000000 53 53 N N = 13538030870311432192@73:53 -14488038916154245120@0:53 g g"

/-! ## Large arguments -/

#guard value "b 1000 1000 53 53 N N = 12308838855768320000@13:53 15851171646993803264@13:53 l g"
#guard value "b -1000 1@-1 53 53 N N = -13312227962855620608@13:53 -14139993733952724992@12:53 g g"
#guard value "b 1@20 1 53 53 N N = 14829957691045789696@24:53 15982885256747593728@4:53 l g"
#guard value "b 1 1@20 20 20 N N = -14487974448134619136@21:20 14829966544838066176@24:20 l g"
#guard value "b -12345@8 3 53 53 F C = -12132458285875329024@26:53 -10916385491727702016@24:53 l g"

/-! ## The real axis -/

#guard value "b 0 0 53 53 N N = Infinity NaN e e"
#guard value "b 1 0 53 53 N N = 0 0 e e"
#guard value "b 2 0 53 53 N N = 0 0 e e"
#guard value "b 5 0 53 53 N N = 14656186415225227264@2:53 0 g e"
#guard value "b -1 0 53 53 N N = Infinity NaN e e"
#guard value "b -2 0 53 53 N N = Infinity NaN e e"
#guard value "b 1@-1 0 53 53 N N = 10558269618895316992@0:53 0 l e"
#guard value "b -1@-1 0 53 53 N N = 11672289132048986112@1:53 -14488038916154245120@2:53 l g"
#guard value "b -3@-1 0 53 53 F C = 15865067184007688192@0:53 -14488038916154245120@3:53 l g"
#guard value "b -7@-2 0 53 53 U D = 9371765109869494272@1:53 -14488038916154245120@3:53 g g"
#guard value "b -1001@-3 0 24 113 N N = -17307217919263899648@9:24 -263081253109737910606093216832804126720@9:113 g g"
#guard value "b inf 0 53 53 N N = Infinity 0 e e"
#guard value "b -inf 0 53 53 N N = Infinity NaN e e"

/-! ## Special values and the precision `0` -/

#guard value "b nan 1 53 53 N N = NaN NaN e e"
#guard value "b 1 nan 53 53 N N = NaN NaN e e"
#guard value "b nan 0 53 53 N N = NaN NaN e e"
#guard value "b inf 1 53 53 N N = Infinity Infinity e e"
#guard value "b inf -3@-2 53 53 N N = Infinity -Infinity e e"
#guard value "b inf inf 53 53 N N = NaN NaN e e"
#guard value "b inf -inf 53 53 N N = NaN NaN e e"
#guard value "b -inf 1 53 53 N N = -Infinity -Infinity e e"
#guard value "b -inf -1 53 53 N N = -Infinity Infinity e e"
#guard value "b -inf inf 53 53 N N = NaN NaN e e"
#guard value "b 1 inf 53 53 N N = -Infinity Infinity e e"
#guard value "b 1 -inf 53 53 N N = -Infinity -Infinity e e"
#guard value "b 0 inf 53 53 N N = -Infinity Infinity e e"
#guard value "b 1 1 0 53 N N = NaN NaN e e"
#guard value "b 1 1 53 0 N N = NaN NaN e e"
#guard value "b 0 0 0 0 N N = NaN NaN e e"

/-! ## `ln |Γ(z)|` -/

/-- `a a b p m = x c`: `ln |Γ(a + bi)|` with `p` bits and the mode `m`, and the comparison with the exact value. -/
private def valueA (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, m] =>
      let t := AzComplexBigExpFloat.lnAbsGammaPrecRound ⟨f a, f b⟩ p.toNat! (md m)
      s!"{ex t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueA "a 1 1 53 N = -12007413669161580544@0:53 l"
#guard valueA "a -1 1 53 F = -18400567991762909184@0:53 l"
#guard valueA "a -7@-1 -3@-2 64 C = -13426636591608730404@2:64 g"
#guard valueA "a 1 1@-100 53 N = -15171838874637735936@-200:53 g"
#guard valueA "a 2 -1@-100 53 C = -11896933675565920256@-201:53 g"
#guard valueA "a 1 1@-10000000000000000000000 53 U = -15171838874637737984@-20000000000000000000000:53 l"
#guard valueA "a 100 3 24 U = 12937544305714659328@9:24 g"
#guard valueA "a 0 1@-100 53 N = 9989303629064574976@7:53 g"
#guard valueA "a -5@-1 0 53 N = -16600215103789903872@-4:53 l"
#guard valueA "a 1 0 53 N = 0 e"
#guard valueA "a 0 0 53 N = Infinity e"
#guard valueA "a -3 0 53 N = Infinity e"
#guard valueA "a inf 0 53 N = Infinity e"
#guard valueA "a inf 1 53 N = Infinity e"
#guard valueA "a 1 inf 53 N = -Infinity e"
#guard valueA "a -inf 1 53 N = -Infinity e"
#guard valueA "a inf inf 53 N = NaN e"
#guard valueA "a nan 1 53 N = NaN e"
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
      let t := AzComplexBigExpFloat.lnGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard valueQ "q 1/2 1/2 53 53 N N = 16585429642071773184@-3:53 -13848509460205639680@0:53 g g"
#guard valueQ "q -5/2 1/1000000 53 53 N N = -16600215105197647872@-4:53 -10866027915262670848@4:53 l l"
#guard valueQ "q 3 1/1000000000 53 53 F C = 12786308645202655232@0:53 18277626816699680768@-30:53 l g"
#guard valueQ "q -7/2 -1/3 30 30 U D = -16282821833521102848@1:30 13953848638712053760@4:30 l l"
#guard valueQ "q 0 1 53 53 N N = -12007413669161580544@0:53 -17270179813142405120@1:53 l l"
#guard valueQ "q -3 1/2 53 53 N N = -13329076423092942848@1:53 -11951020183306721280@4:53 g g"
#guard valueQ "q 1/4 -22/7 40 40 N N = -9922800674456731648@3:40 -9850612423201914880@-3:40 g l"
#guard valueQ "q 1/3 1/7 64 64 N N = 16417000231140382273@0:64 -15613749208965790192@-1:64 g l"
#guard valueQ "q 100/3 -5/7 20 20 D U = 11920095827789348864@7:20 -11501419392118292480@2:20 l l"
#guard valueQ "q -100/3 5/7 20 20 N N = -12484822592001146880@7:20 -14956964535892705280@7:20 g g"
#guard valueQ "q 1/2 1/3 1 1 N N = 9223372036854775808@-1:1 -9223372036854775808@0:1 l g"
#guard valueQ "q 49/100 1/10 24 24 C F = 10461834446590967808@0:24 -14644271125534605312@-2:24 g l"
#guard valueQ "q 51/100 1/10 24 24 C F = 9767248762069057536@0:24 -13938860749037240320@-2:24 g l"
#guard valueQ "q -49/100 1/10 24 24 N N = 11274934290447597568@1:24 -14430806440560033792@2:24 g l"
#guard valueQ "q -3/2 1/1000 24 24 N N = 15864980820528726016@0:24 -14486417539669688320@3:24 g g"
#guard valueQ "q 1 1/1000000 53 53 N N = -16681613257402644480@-40:53 -11164974732560070656@-20:53 g l"
#guard valueQ "q 2 -1/10000 53 53 N N = -15967794070820347904@-28:53 -12777872491084494848@-14:53 l l"
#guard valueQ "q 5 0 53 53 N N = 14656186415225227264@2:53 0 g e"
#guard valueQ "q 1/2 0 53 53 N N = 10558269618895316992@0:53 0 l e"
#guard valueQ "q 1 0 53 53 N N = 0 0 e e"
#guard valueQ "q -5/2 0 53 53 F C = -16600215103789903872@-4:53 -10866029187115683840@4:53 l g"
#guard valueQ "q -22/7 0 40 70 U D = 13330478676068794368@-7:40 -267257146016241686964864252893777100800@4:70 g g"
#guard valueQ "q -1001/10 0 64 64 C F = -13038149797186584812@9:64 -11431968207277959486@9:64 g l"
#guard valueQ "q 0 0 53 53 N N = Infinity NaN e e"
#guard valueQ "q -2 0 53 53 N N = Infinity NaN e e"
#guard valueQ "q 1 1 0 5 N N = NaN NaN e e"
#guard valueQ "q 1 1 5 0 N N = NaN NaN e e"

/-- `aq a b p m = x c`: `ln |Γ(a + bi)|` for rational `a` and `b`. -/
private def valueAQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, m] =>
      let t := AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! (md m)
      s!"{ex t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAQ "aq 1/2 1/2 53 N = 16585429642071773184@-3:53 g"
#guard valueAQ "aq -7/2 -1/3 30 U = -16282821833521102848@1:30 l"
#guard valueAQ "aq -5/2 0 53 F = -16600215103789903872@-4:53 l"
#guard valueAQ "aq 0 0 53 N = Infinity e"
#guard valueAQ "aq 1 1 0 N = NaN e"
