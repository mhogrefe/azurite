/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.BetaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the complex Beta function on `AzComplexBigExpFloat`

`betaPrecRound`: arguments in both half planes, one real argument, the exact parts (a positive integer argument, `b = conj a`,
`a + b = 1` with an integer real part), the sum at a pole of `Γ` (where `B = 0`), nearly real and small arguments, large ones, two
real arguments, and poles and special values.  The values agreed with mpmath (`Γ(a) Γ(b) / Γ(a + b)`), as did 556 results for random
and for hard arguments, precisions and rounding modes (2026-12-29).  Then `betaGaussianRatPrecRound` for two Gaussian rationals and
`betaFloatGaussianRatPrecRound` for a float and a Gaussian rational; 150 random results of each agreed with mpmath.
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

private def out (t : AzComplexBigExpFloat.Rounded) : String := s!"{ex t.1.re} {ex t.1.im} {tag t.2.1} {tag t.2.2}"

/-- `b a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the
comparisons with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.betaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 1 1 53 53 N N = -15589149573622177792@-2:53 -14121504936350521344@0:53 g g"
#guard value "b -1 1 2 -3 53 53 N N = 10878233077665970176@-1:53 -10334283347161841664@-4:53 l l"
#guard value "b 3@-2 5@-1 -7@-1 3@-2 53 53 F C = 11259121751962507264@4:53 14032043720588095488@4:53 l g"
#guard value "b 10 10 5@-1 -3 24 113 U D = -12964874866246287360@-14:24 -220638789545954479356641012202997514240@-16:113 l g"
#guard value "b -5@-1 -1@-1 -41@-2 7@-3 64 64 C F = 10696125360194741069@5:64 -10855084851873169507@6:64 g l"
#guard value "b 1 1 1 1 1 1 N N = -9223372036854775808@-1:1 -9223372036854775808@1:1 l l"

/-! ## One real argument -/

#guard value "b 5@-1 0 1 1 53 53 N N = 10716866740067151872@-4:53 -17908308329882191872@-2:53 g g"
#guard value "b -5@-1 0 1 -1 53 53 N N = -17771252808417449984@0:53 -15199727883776473088@1:53 l l"
#guard value "b 1 2 -7@-2 0 53 53 U D = -11379815218948028416@4:53 14817983696401842176@0:53 l l"

/-! ## Exact parts -/

#guard value "b 2 0 0 1 53 53 N N = -9223372036854775808@0:53 -9223372036854775808@0:53 e e"
#guard value "b 3 0 1@-1 1@-1 53 53 N N = 13622211008277823488@-2:53 -12487026757588004864@0:53 g l"
#guard value "b 1 1 5 0 24 24 F C = -14423517777979506688@-4:24 -15224823160604983296@-3:24 l g"
#guard value "b 1 1 1 -1 53 53 N N = 10036100715736948736@-1:53 0 l e"
#guard value "b 0 1 1 -1 53 53 N N = 0 -10036100715736948736@-1:53 e g"
#guard value "b -2 3 3 -3 53 53 N N = 0 -9577904199168931840@-10:53 e g"

-- a part that is `0` at an integer argument beyond `64`, and at `a + b = 1` with a half-integer real part
#guard value "b 65 0 -32 1 53 53 N N = 0 -16451231765356847104@59:53 e l"
#guard value "b 66 0 -65@-1 1 53 53 N N = -16256739883260284928@60:53 0 g e"
#guard value "b -999@-1 3 1000 0 53 53 N N = 15751297831151728640@983:53 0 g e"
#guard value "b 3@-1 1 -1@-1 -1 53 53 N N = -9998686897227804672@-1:53 0 g e"
#guard value "b -7@-1 1@-2 9@-1 -1@-2 53 53 N N = 10937595879200483328@2:53 0 l e"
-- `B` is real at `b = conj a`, however large the exponents are
#guard (AzComplexBigExpFloat.betaPrecRoundFuel (0, 0) ⟨f "1", f "1@-20000"⟩ ⟨f "1", f "-1@-20000"⟩ 53 53 .Nearest .Nearest).1.im.isZero

-- an integer argument beyond `64` and a tiny real part: with no fuel the loop hands over to the exact value
#guard out (AzComplexBigExpFloat.betaPrecRoundFuel (0, 0) ⟨f "65", f "0"⟩
    ⟨AzBigExpFloat.exactAdd (f "-32") (f "1@-300"), f "1"⟩ 53 53 .Nearest .Nearest)
  == "12716118964255424512@-239:53 -16451231765356847104@59:53 l l"

/-! ## The sum at a pole -/

#guard value "b 1 3 -1 -3 53 53 N N = 0 0 e e"
#guard value "b -5@-1 3 -5@-1 -3 53 53 N N = 0 0 e e"
#guard value "b 1@-1 2 -5@-1 -2 53 53 N N = 0 0 e e"

/-! ## Nearly real arguments and small ones -/

#guard value "b 3@-1 1@-200 5@-1 1@-300 53 53 N N = 14488038916154245120@-2:53 -17670013500457787392@-202:53 l g"
#guard value "b 1@-100 1@-100 1 1 53 53 N N = 9223372036854775808@100:53 -9223372036854775808@100:53 g g"
#guard value "b 1@-100 1@-100 1@-100 -3@-100 53 53 N N = 11068046444225730560@100:53 -14757395258967642112@98:53 l l"
#guard value "b -1 1@-60 5@-1 1 53 53 N N = -9223372036854775808@61:53 13835058055282163712@61:53 g l"

/-! ## Large arguments -/

#guard value "b 100 3 50 -7 53 53 N N = 11536720819542634496@-139:53 9850677979007225856@-141:53 l l"
#guard value "b 3 100 3 100 53 53 N N = 10178860830391283712@-8:53 -12044839768178817024@-7:53 g g"
#guard value "b 70 0 1 1 53 53 N N = -10947925785802446848@-9:53 17505514361190877184@-7:53 g l"

/-! ## Two real arguments -/

#guard value "b 2 0 3 0 53 53 N N = 12297829382473033728@-3:53 0 l e"
#guard value "b 5@-1 0 5@-1 0 53 53 N N = 10866029187115683840@-3:53 0 l e"
#guard value "b -1@-1 0 3@-1 0 53 53 F C = -14488038916154247168@2:53 0 l e"
#guard value "b -3@-1 0 -5@-2 0 53 53 N N = -10636484644642469888@4:53 0 g e"
#guard value "b -1@-1 0 -1@-1 0 53 53 N N = 0 0 e e"

/-! ## Poles and special values -/

#guard value "b 0 0 1 1 53 53 N N = NaN NaN e e"
#guard value "b -2 0 1 1 53 53 N N = NaN NaN e e"
#guard value "b 1 1 -3 0 53 53 N N = NaN NaN e e"
#guard value "b 0 0 2 0 53 53 N N = NaN NaN e e"
#guard value "b nan 1 1 1 53 53 N N = NaN NaN e e"
#guard value "b 1 1 1 nan 53 53 N N = NaN NaN e e"
#guard value "b inf 0 2 0 53 53 N N = NaN NaN e e"
#guard value "b inf 1 1 1 53 53 N N = NaN NaN e e"
#guard value "b 1 -inf 1 1 53 53 N N = NaN NaN e e"
#guard value "b 1 1 1 1 0 53 N N = NaN NaN e e"
#guard value "b 1 1 1 1 53 0 N N = NaN NaN e e"

/-- `n` or `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` for rational `a`, `b`, `c`, `d`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.betaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m)
        (md m')) == r
    | _ => false
  | _ => false

/-! ## Two Gaussian rationals -/

#guard valueQ "q 1/2 1/2 1/3 -1/4 53 53 N N = 10018756694162794496@2:53 10947960381912848384@-1:53 l g"
#guard valueQ "q -5/2 1/1000000 7/3 2 53 53 N N = 14989761221544677376@3:53 16479811031646050304@0:53 g g"
#guard valueQ "q -7/2 -1/3 22/7 355/113 30 30 U D = -12041744076299567104@1:30 -14887231584313802752@3:30 l g"
#guard valueQ "q 100 1/7 1/3 0 53 53 N N = 10658557258082768896@0:53 -10429311612544188416@-11:53 l l"
#guard valueQ "q 3 0 1/2 1/2 53 53 F C = 13622211008277821440@-2:53 -12487026757588002816@0:53 l g"
#guard valueQ "q 1/3 1/7 5 0 64 64 C F = 10727474741692677255@1:64 -16261506302038424420@0:64 g l"
#guard valueQ "q 0 1 1 -1 53 53 N N = 0 -10036100715736948736@-1:53 e g"
#guard valueQ "q 1/4 -22/7 1/4 22/7 40 40 N N = 15592322529765621760@-13:40 0 g e"
#guard valueQ "q -3/2 1/2 1/2 -1/2 53 53 N N = 0 0 e e"
#guard valueQ "q 65 0 -32 1/3 53 53 N N = 0 -9248000567631816704@63:53 e l"
#guard valueQ "q -65/2 22/7 66 0 53 53 N N = -13004087824361897984@51:53 0 l e"
#guard valueQ "q 3/2 1/3 -1/2 -1/3 53 53 N N = -18106802347868387328@1:53 0 g e"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q 1/2 0 1/2 0 53 53 N N = 14488038916154245120@2:53 0 l e"
#guard valueQ "q -5/2 0 7/3 0 53 53 F C = 12262255142719479808@-2:53 0 l e"
#guard valueQ "q 1/3 0 2/3 0 64 64 N N = 16729346336542855295@2:64 0 g e"
#guard valueQ "q -1/2 0 -1/2 0 53 53 N N = 0 0 e e"

/-! ## Poles of the Gaussian rationals -/

#guard valueQ "q 0 0 1 1 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -1 0 2 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 1/3 1/3 0 53 N N = NaN NaN e e"

/-- `m a b c d p p' m m' = x y s t`: the parts of `B(a + bi, c + di)` for floats `a`, `b` and rational `c`, `d`. -/
private def valueM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.betaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## A float and a Gaussian rational -/

#guard valueM "m 1 1 1/3 1/7 53 53 N N = 16991936975580198912@1:53 -16999445562094413824@1:53 l g"
#guard valueM "m 5@-1 -3@-2 22/7 0 53 53 F C = 9696210302971383808@-4:53 15960003415030493184@-5:53 l g"
#guard valueM "m 2 0 1/3 1/3 53 53 N N = 14648884999710525440@0:53 -12207404166425438208@1:53 l g"
#guard valueM "m 1@-40 1@-40 1/2 1/2 53 53 N N = 9223372036859656192@40:53 -9223372036878946304@40:53 g l"
#guard valueM "m -3@-1 1 3/2 -1 40 40 U D = 0 0 e e"
#guard valueM "m 5@-1 0 1/2 0 53 53 N N = 10866029187115683840@1:53 0 l e"
#guard valueM "m 0 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 -2 0 53 53 N N = NaN NaN e e"
#guard valueM "m inf 0 1/2 0 53 53 N N = NaN NaN e e"
#guard valueM "m nan 1 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 1/2 1/2 53 0 N N = NaN NaN e e"
-- an integer argument beyond `64` and a tiny real part: with no fuel the loop hands over to the exact value
#guard out (AzComplexBigExpFloat.betaGaussianRatPrecRoundFuel (0, 0) (.ofParts (q "65") (q "0"))
    (.ofParts (q "-32" + .ofAzInts (AzInt.ofInt 1) (AzInt.ofInt (3 ^ 200))) (q "1")) 53 53 .Nearest .Nearest)
  == "12782395879180595200@-256:53 -16451231765356847104@59:53 l l"

-- arguments next to integers (`BetaTaylor.lean`): the parts are next to short numbers
#guard value "b 1@-300 1@-300 1@-1 0 53 53 N N = 9223372036854775808@300:53 -9223372036854775808@300:53 l g"
#guard value "b 1@-300 1@-300 1@-1 1 24 53 F C = 18446742974197923840@299:24 -9223372036854775808@300:53 l g"
#guard value "b 1 1@-300 1@-1 0 53 10 U D = 9223372036854775808@2:53 -11313042263954685952@-299:10 g g"
#guard value "b 0 1@-300 0 1@-300 1 1 N N = -9223372036854775808@-597:1 -9223372036854775808@302:1 g g"
#guard value "b 0 5@-301 -1 1@-340 53 53 N N = -11529215046072664064@42:53 -9223372036858130432@341:53 g g"
#guard value "b -4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794751@-300 1@-300 3055553964501729129402668532614067241577202590498904375954210674031571949645005059275096065@-299 -1@-300 24 53 F C = 9223372036854775808@300:24 -9223372036854775808@300:53 l g"
#guard value "b 5@-1 1 -6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192127@-300 0 53 10 U D = 11529215046068471808@299:53 15366281928588132352@298:10 g l"
#guard value "b 1@-1 -1@-1 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794753@-300 1@-298 1 1 N N = 9223372036854775808@0:1 9223372036854775808@1:1 g g"
#guard valueQ "q 1/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 1/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 1/3 0 53 53 N N = 13835058055282163712@301:53 -13835058055282163712@301:53 l g"
#guard valueQ "q 6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192129/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 0 -7/3 1 24 53 F C = -13357987656571551744@-1:24 -11449703218164547584@-2:53 l g"
#guard valueQ "q 0 1/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 0 1/14259251834341402603879119818865647127360278755661553754452983145480669098343356943283781632 53 10 U D = -10056252178966396928@-601:53 -11529215046068469760@304:10 l g"
#guard valueQ "q -12222215858006916517610674130456268966308810361995617503816842696126287798580020237100384255/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 1/6111107929003458258805337065228134483154405180997808751908421348063143899290010118550192128 10185179881672430431342228442046890805257341968329681253180702246771906498816683530916986879/10185179881672430431342228442046890805257341968329681253180702246771906498816683530916986880 1/10185179881672430431342228442046890805257341968329681253180702246771906498816683530916986880 1 1 N N = -9223372036854775808@0:1 -9223372036854775808@-1:1 g g"

-- tiny arguments of any exponent
#guard value "b 1@-1000000000000000000000000000000 1@-1000000000000000000000000000000 1@-1 0 53 53 N N = 9223372036854775808@1000000000000000000000000000000:53 -9223372036854775808@1000000000000000000000000000000:53 l g"
#guard value "b -5@-1 0 0 1@-1000000000000000000000000000000 53 53 N N = -15498698934485323776@1:53 -9223372036854775808@1000000000000000000000000000001:53 l g"
#guard value "b 1@-1000000000000000000000000000000 1@-1000000000000000000000000000000 1@-100 0 53 53 C F = 9223372036854777856@1000000000000000000000000000000:53 -9223372036854777856@1000000000000000000000000000000:53 g l"

-- exponents far apart (`BetaGap.lean`): `a + b` has too many bits to be formed
#guard value "b 1@-1000000000000000000000000000000 1 1@-1 0 53 53 N N = 9955931436628416512@1:53 -13005253461461891072@1:53 g l"
#guard value "b 1@-1000000000000000000000000000000 1 2 0 53 53 N N = -9223372036854775808@0:53 -9223372036854775808@0:53 l g"
#guard value "b 3 0 0 1@-1000000000000000000000000000000 53 53 N N = -13835058055282163712@1:53 -9223372036854775808@1000000000000000000000000000001:53 l l"
#guard value "b 1@-1000000000000000000000000000000 1@-1000000000000000000000000000000 1@-300000000000000000000000000000 0 53 53 N N = 9223372036854775808@1000000000000000000000000000000:53 -9223372036854775808@1000000000000000000000000000000:53 l g"
#guard value "b 1 1@-1000000000000000000000000000000 1@-1 0 53 53 N N = 9223372036854775808@2:53 -11320870857013792768@-999999999999999999999999999999:53 g l"
#guard value "b 1@-1000000000000000000000000000000 1 1@-1 -1 53 53 N N = 13741851713846560768@-3:53 -17950732757247813632@-3:53 g g"
#guard value "b 5 1@-1000000000000000000000000000000 -2 1@-300000000000000000000000000000 53 53 N N = 16140901064495857664@-699999999999999999999999999998:53 -13835058055282163712@300000000000000000000000000003:53 g l"
#guard value "b -3 1@-1000000000000000000000000000000 1@-1 1 53 53 N N = -14603672391686727680@1000000000000000000000000000000:53 16140901064495857664@999999999999999999999999999999:53 g l"
