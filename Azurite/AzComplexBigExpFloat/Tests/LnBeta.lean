/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexBigExpFloat.LnBetaGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the logarithm of the complex Beta function on `AzComplexBigExpFloat`

`lnBetaPrecRound`: arguments in both half planes, one real argument, the exact parts (`|B(n, z)| = 1`, `b = conj a`), the sum at a
pole of `Γ` (`−∞ + NaN i`), nearly real and small arguments, large ones, two real arguments (a multiple of `π` as the imaginary
part), and poles and special values.  The values agreed with mpmath (`loggamma(a) + loggamma(b) − loggamma(a + b)`), as did 336
results for random and for hard arguments, precisions and rounding modes (2026-12-30).  Then `lnBetaGaussianRatPrecRound`,
`lnBetaFloatGaussianRatPrecRound` (120 random results of each agreed with mpmath), and `lnAbsBetaPrecRound` and its variants.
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

/-- `b a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` with `p` and `p'` bits and the modes `m` and `m'`, and the
comparisons with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.lnBetaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "b 1 1 1 1 53 53 N N = -17006906958059251712@-2:53 -16971702526850883584@1:53 l l"
#guard value "b -1 1 2 -3 53 53 N N = -11199661714935990272@1:53 -14760580468901060608@3:53 l l"
#guard value "b 3@-2 5@-1 -7@-1 3@-2 53 53 F C = 12670870266024183808@2:53 -12425227321467947008@3:53 l g"
#guard value "b 10 10 5@-1 -3 24 113 U D = -11564714977994473472@4:24 286540586973855371096837560746257219584@2:113 l l"
#guard value "b -5@-1 -1@-1 -41@-2 7@-3 64 64 C F = 17235184057024494670@2:64 10224414898799011632@5:64 g l"
#guard value "b 1 1 1 1 1 1 N N = -9223372036854775808@-1:1 -9223372036854775808@2:1 l l"

/-! ## One real argument -/

#guard value "b 5@-1 0 1 1 53 53 N N = -12957451373346758656@1:53 -13118312531309770752@1:53 g l"
#guard value "b -5@-1 0 1 -1 53 53 N N = 11926244359954266112@0:53 -16908953563591972864@4:53 g g"
#guard value "b 1 2 -7@-2 0 53 53 U D = 10573870680948125696@2:53 -14862526639743178752@2:53 g g"

/-! ## Exact parts -/

#guard value "b 1 0 0 1 53 53 N N = 0 -14488038916154245120@1:53 e g"
#guard value "b 1 0 3@-2 1 53 53 N N = -16465087931167608832@-2:53 -17105577567250446336@0:53 l g"
#guard value "b 2 0 0 1 53 53 N N = -12786308645202655232@-1:53 -10866029187115683840@2:53 g g"
#guard value "b 3 0 1@-1 1@-1 53 53 N N = -13072310406302660608@-1:53 -12032297211260317696@1:53 l l"
#guard value "b 1 1 5 0 24 24 F C = -10008217730412445696@2:24 -9284110158684749824@2:24 l g"
#guard value "b 1 1 1 -1 53 53 N N = -12007413669161580544@1:53 0 l e"
#guard value "b 0 1 1 -1 53 53 N N = -12007413669161580544@1:53 -14488038916154245120@1:53 l g"
#guard value "b -2 3 3 -3 53 53 N N = -17494202373840607232@3:53 -18110048645192806400@3:53 g g"

/-! ## The sum at a pole -/

#guard value "b 1 3 -1 -3 53 53 N N = -Infinity NaN e e"
#guard value "b -5@-1 3 -5@-1 -3 53 53 N N = -Infinity NaN e e"
#guard value "b 1@-1 2 -5@-1 -2 53 53 N N = -Infinity NaN e e"

/-! ## Nearly real arguments and small ones -/

#guard value "b 3@-1 1@-200 5@-1 1@-300 53 53 N N = -15014347671509993472@1:53 -11249079972393527296@-199:53 g l"
#guard value "b 1@-100 1@-100 1 1 53 53 N N = 9939357110919251968@7:53 -14488038916154245120@0:53 g g"
#guard value "b 1@-100 1@-100 1@-100 -3@-100 53 53 N N = 9923277923486470144@7:53 -11870500265058043904@-1:53 l g"
#guard value "b -1 1@-60 5@-1 1 53 53 N N = 12157026441351813120@6:53 -9510187494326075392@3:53 l l"

/-! ## Large arguments -/

#guard value "b 100 3 50 -7 53 53 N N = -13949562097917741056@7:53 14972974167189495808@3:53 l g"
#guard value "b 3 100 3 100 53 53 N N = -11981491129601880064@3:53 -10044906982628354048@8:53 g g"
#guard value "b 70 0 1 1 53 53 N N = -11280937088133640192@3:53 -10508406683737884672@3:53 l g"

/-! ## Two real arguments -/

#guard value "b -1@-1 0 -3@-2 0 53 53 N N = 13602490354881161216@1:53 0 l e"
#guard value "b -5@-1 0 -3@-2 0 53 53 N N = 9881064557642866688@2:53 0 g e"
#guard value "b -15@-1 3 -15@-1 -3 53 53 N N = -Infinity NaN e e"
#guard value "b 2 0 3 0 53 53 N N = -11459609253924562944@2:53 0 l e"
#guard value "b 5@-1 0 5@-1 0 53 53 N N = -12030450388333754368@2:53 0 l e"
#guard value "b -1@-1 0 3@-1 0 53 53 F C = 10558269618895316992@1:53 -14488038916154245120@2:53 l g"
#guard value "b -3@-1 0 -5@-2 0 53 53 N N = 10247124270114893824@2:53 -14488038916154245120@2:53 l g"
#guard value "b -1@-1 0 -1@-1 0 53 53 N N = -Infinity NaN e e"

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

/-- `q a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` for rational `a`, `b`, `c`, `d`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.lnBetaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## Two Gaussian rationals -/

#guard valueQ "q 1/2 1/2 1/3 -1/4 53 53 N N = 14482693530997954560@0:53 10016816595213234176@-2:53 g g"
#guard valueQ "q -5/2 1/1000000 7/3 2 53 53 N N = 17351707290277984256@1:53 -14173129691458353152@3:53 l l"
#guard valueQ "q -7/2 -1/3 22/7 355/113 30 30 U D = 17386944022790012928@1:30 9845508185803194368@5:30 g l"
#guard valueQ "q 100 1/7 1/3 0 53 53 N N = -10118494756652077056@0:53 -18049987712621322240@-11:53 g l"
#guard valueQ "q 3 0 1/2 1/2 53 53 F C = -13072310406302660608@-1:53 -12032297211260315648@1:53 l g"
#guard valueQ "q 1/3 1/7 5 0 64 64 C F = 13946716143236068455@-1:64 -11963850808004479726@0:64 g l"
#guard valueQ "q 0 1 1 -1 53 53 N N = -12007413669161580544@1:53 -14488038916154245120@1:53 l g"
#guard valueQ "q 1/4 -22/7 1/4 22/7 40 40 N N = -10582692525640777728@4:40 0 g e"
#guard valueQ "q -3/2 1/2 1/2 -1/2 53 53 N N = -Infinity NaN e e"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q 1/2 0 1/2 0 53 53 N N = 10558269618895316992@1:53 0 l e"
#guard valueQ "q -5/2 0 7/3 0 53 53 F C = -16552783529580965888@1:53 -14488038916154245120@3:53 l g"
#guard valueQ "q 1/3 0 2/3 0 64 64 N N = 11884969010173410007@1:64 0 g e"
#guard valueQ "q -1/2 0 -1/2 0 53 53 N N = -Infinity NaN e e"

/-! ## Poles of the Gaussian rationals -/

#guard valueQ "q 0 0 1 1 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -1 0 2 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 1/3 1/3 0 53 N N = NaN NaN e e"

/-- `m a b c d p p' m m' = x y s t`: the parts of `ln B(a + bi, c + di)` for floats `a`, `b` and rational `c`, `d`. -/
private def valueM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, p', m, m'] =>
      out (AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! p'.toNat! (md m) (md m')) == r
    | _ => false
  | _ => false

/-! ## A float and a Gaussian rational -/

#guard valueM "m 1 1 1/3 1/7 53 53 N N = 17668158112154800128@0:53 -14492113742218663936@0:53 l g"
#guard valueM "m 5@-1 -3@-2 22/7 0 53 53 F C = -14559734328447682560@2:53 12702614478345783296@0:53 l g"
#guard valueM "m 2 0 1/3 1/3 53 53 N N = 16013408791945277440@-1:53 -9503548809187508224@1:53 l l"
#guard valueM "m 1@-40 1@-40 1/2 1/2 53 53 N N = 15783099733922936832@5:53 -14488038916173535232@0:53 g g"
#guard valueM "m -3@-1 1 3/2 -1 40 40 U D = -Infinity NaN e e"
#guard valueM "m 5@-1 0 1/2 0 53 53 N N = 12093732109902428160@-2:53 0 g e"
#guard valueM "m 0 0 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 -2 0 53 53 N N = NaN NaN e e"
#guard valueM "m inf 0 1/2 0 53 53 N N = NaN NaN e e"
#guard valueM "m nan 1 1/2 1/2 53 53 N N = NaN NaN e e"
#guard valueM "m 1 1 1/2 1/2 53 0 N N = NaN NaN e e"

/-! ## `ln |B|` -/

/-- `a a b c d p m = x s`: `ln |B(a + bi, c + di)|` with `p` bits and the mode `m`. -/
private def valueA (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexBigExpFloat.lnAbsBetaPrecRound ⟨f a, f b⟩ ⟨f c, f d⟩ p.toNat! (md m)
      s!"{ex t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueA "a 1 1 1 1 53 N = -17006906958059251712@-2:53 l"
#guard valueA "a -1 1 2 -3 53 N = -11199661714935990272@1:53 l"
#guard valueA "a 3@-2 5@-1 -7@-1 3@-2 53 F = 12670870266024183808@2:53 l"
#guard valueA "a 10 10 5@-1 -3 24 U = -11564714977994473472@4:24 l"
#guard valueA "a 1 0 3@-2 1 53 N = -16465087931167608832@-2:53 l"
#guard valueA "a 3 0 1@-1 1@-1 53 N = -13072310406302660608@-1:53 l"
#guard valueA "a 1 3 -1 -3 53 N = -Infinity e"
#guard valueA "a 70 0 1 1 53 N = -11280937088133640192@3:53 l"

/-- `aq a b c d p m = x s`: `ln |B(a + bi, c + di)|` for rational `a`, `b`, `c`, `d`. -/
private def valueAQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q c) (q d)) p.toNat! (md m)
      s!"{ex t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAQ "aq 1/2 1/2 1/3 -1/4 53 N = 14482693530997954560@0:53 g"
#guard valueAQ "aq -7/2 -1/3 22/7 355/113 30 U = 17386944022790012928@1:30 g"
#guard valueAQ "aq -3/2 1/2 1/2 -1/2 53 N = -Infinity e"
#guard valueAQ "aq 1/2 0 1/2 0 53 N = 10558269618895316992@1:53 l"
#guard valueAQ "aq 0 0 1 1 53 N = NaN e"

/-- `am a b c d p m = x s`: `ln |B(a + bi, c + di)|` for floats `a`, `b` and rational `c`, `d`. -/
private def valueAM (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, c, d, p, m] =>
      let t := AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q c) (q d)) p.toNat! (md m)
      s!"{ex t.1} {tag t.2}" == r
    | _ => false
  | _ => false

#guard valueAM "am 1 1 1/3 1/7 53 N = 17668158112154800128@0:53 l"
#guard valueAM "am 5@-1 -3@-2 22/7 0 53 F = -14559734328447682560@2:53 l"
#guard valueAM "am -3@-1 1 3/2 -1 40 U = -Infinity e"
#guard valueAM "am 0 0 1/2 1/2 53 N = NaN e"
#guard valueAM "am inf 0 1/2 0 53 N = NaN e"

-- exponents far apart: `a + b` has too many bits to be formed
#guard value "b 1@-1000000000000000000000000000000 1 1@-1 0 53 53 N N = 10592717897083793408@0:53 -16923576546921676800@0:53 l g"
#guard value "b 1@-1000000000000000000000000000000 1@-1000000000000000000000000000000 1@-1 0 53 53 N N = 10086619012289816576@100:53 -14488038916154245120@0:53 g g"
#guard value "b 1@-1000000000000000000000000000000 1@-1000000000000000000000000000000 1@-300000000000000000000000000000 -1@-300000000000000000000000000000 53 53 N N = 10086619012289816576@100:53 -14488038916154245120@0:53 g g"
#guard value "b 1@-1 0 -1@-1000000000000000000000000000000 0 53 53 N N = 10086619012289816576@100:53 -14488038916154245120@2:53 g g"
