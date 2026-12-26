/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.GaussianRatPow
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `z ^ w` for a Gaussian rational `z` and a complex float `w` on `AzComplexBigExpFloat`

Exponents with extremely small parts next to exact results, special values, and a sample of 600 powers whose 1,200 parts and
comparisons all agreed with mpmath at 4,000 bits (2026-12-26).
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

/-- `a b u v = x y c d`: the parts of `(a + bi) ^ (u + vi)` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, u, v] =>
      let t := AzComplexBigExpFloat.gaussianRatPowPrecRound (.ofParts (q a) (q b)) ⟨f u, f v⟩ 53 53 .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Extremely small parts of the exponent -/

#guard power "0 2 1@-1 1@-10000000000000000000000 = 1.0 1.0 g g"
#guard power "3/5 4/5 1@-10000000000000000000000 0 = 1.0 3.7867861081089485e-3010299956639811952138 g l"
#guard power "3/5 4/5 0 1@-10000000000000000000000 = 1.0 0.0 g e"
#guard power "-2 0 1@-1 1@-10000000000000000000000 = -4.00307027145794e-3010299956639811952138 1.4142135623730951 l g"
#guard power "1/2 0 1 1@-10000000000000000000000 = 0.5 -1.4152990672570913e-3010299956639811952138 g g"
#guard power "2 0 3 1@-200 = 8.0 3.450772395544732e-60 g l"
#guard power "-8 0 1@-300 0 = 1.0 1.5422371966364998e-90 l l"
#guard power "5 0 1@-300 0 = 1.0 0.0 l e"
#guard power "1 0 1@-300 5 = 1.0 0.0 e e"
#guard power "3/5 4/5 1@-300 1@-300 = 1.0 4.552178895093545e-91 g l"
#guard power "0 1 2 1@-400 = -1.0 0.0 l e"
#guard power "-1/4 0 1@-1 7@-90 = 3.919438833823103e-27 0.5 l g"

/-! ## Special values -/

#guard power "2 0 inf 1 = Infinity Infinity e e"
#guard power "1/2 0 inf 0 = 0.0 0.0 e e"
#guard power "3/5 4/5 1 inf = 0.0 0.0 e e"
#guard power "3/5 4/5 nan 0 = NaN NaN e e"
#guard power "-2 0 1 -inf = Infinity NaN e e"
#guard power "0 0 -1 0 = NaN NaN e e"
#guard power "0 0 2 1 = 0.0 0.0 e e"
#guard power "2 3 0 0 = 1.0 0.0 e e"
#guard power "1 0 nan inf = 1.0 0.0 e e"
#guard (AzComplexBigExpFloat.gaussianRatPowPrecRound (.ofParts (q "2") 0) ⟨f "3", f "0"⟩ 0 9 .Nearest .Nearest).1.re.isNaN

/-! ## A sample -/

#guard power "0 -1 -15@2 13@-4 = 3.583256470279168 0.0 l e"
#guard power "1 0 1@-52 6@-289 = 1.0 0.0 e e"
#guard power "-1/2 2/3 7@2 0 = 0.004087179486988121 -0.004482763369995622 l l"
#guard power "-1 0 5@0 -5@-93 = -1.0 0.0 g e"
#guard power "8/17 -15/17 -12@1 -6@-148 = 0.6913830152942263 0.7224884263174488 l g"
#guard power "-1/2 7/4 2@-1 13@-2 = -0.0035470494292718893 -0.0027176494747886116 l l"
#guard power "-3/2 0 15@-130 -9@-46 = 1.000000000000402 -5.185805169070002e-14 g g"
#guard power "-1 0 11@-322 0 = 1.0 4.044678011656165e-96 g g"
#guard power "-5/6 -8/7 5@-1 -3@-106 = 1.6895880676165116 1.675158441849607 g g"
#guard power "0 -1 0 -2@-58 = 1.0 0.0 g e"
#guard power "0 -1 15@-2 -12@-3 = 0.08756550981848467 0.03627082176293077 l g"
#guard power "-25/9 0 0 -4@1 = -25805412373.8566 -78072067136.69794 g g"
#guard power "9/2 3 -13@-4 -12@-240 = 0.225327578037814 -0.11666493930099352 l l"
#guard power "8/17 -15/17 0 -6@-2 = 0.19764980006283406 0.0 l e"
#guard power "0 8/7 1@-389 11@0 = 3.188371903379291e-9 3.116514148787029e-8 l g"
#guard power "0 6561/256 -14@1 0 = 3.593833656176496e-40 0.0 g e"
#guard power "0 -1 14@2 -10@-2 = 0.01970287298661711 0.0 g e"
#guard power "256/6561 0 4@-1 0 = 0.0015224388403474447 0.0 l e"
#guard power "0 -7/3 -11@0 0 = 0.0 -0.00008958913878402949 e l"
#guard power "-7/25 24/25 0 -7@-93 = 1.0 0.0 l e"
#guard power "0 1 6@-313 0 = 1.0 5.647841296276244e-94 g l"
#guard power "-1/4 -1/3 15@0 0 = -4.4720591385197553e-7 -1.9296135168031753e-6 g g"
#guard power "0 -1 0 15@-2 = 361.5810515582456 0.0 g e"
#guard power "1 0 11@1 -2@-4 = 1.0 0.0 e e"
#guard power "0 -1 -6@0 -10@-399 = -1.0 0.0 l e"
#guard power "-9/2 0 -5@-73 0 = 1.0 -1.663145302776638e-21 g g"
