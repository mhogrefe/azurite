/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.InvTrig
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `asin z`, `acos z` and `atan z` on `AzComplexBigExpFloat`

Parts with exponents `±10^22`, where a part of the result is extremely close to a short number (the real part of `acos (5/4 + 3εi)` is `4ε` up
to terms of order `ε³`); other floats and Gaussian rationals; the axes, with the sides of the branch cuts; and infinities and `NaN`.  The
values and the comparisons agreed with mpmath at 9,000 bits or more, as did samples of 540 results for floats, 236 for Gaussian
rationals and 318 for extreme exponents (2026-12-27).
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

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def run (p : Nat) (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "asin" => AzComplexBigExpFloat.asinPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | "acos" => AzComplexBigExpFloat.acosPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | _ => AzComplexBigExpFloat.atanPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest

private def runRat (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "asin" => AzComplexBigExpFloat.asinGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "acos" => AzComplexBigExpFloat.acosGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.atanGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of the function at `a + bi` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run 53 fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-- `value` with 30 bits. -/
private def value30 (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run 30 fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-- `value` for a Gaussian rational. -/
private def valueRat (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := runRat fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Extreme exponents -/

#guard value30 "asin 1@-10000000000000000000000 1@-10000000000000000000000 = 4.08368989e-3010299956639811952138 4.08368989e-3010299956639811952138 g l"
#guard value30 "asin 5@-10000000000000000000000 3@-2 = 1.633475957e-3010299956639811952137 0.693147181 g g"
#guard value30 "asin 1@-10000000000000000000000 1@-1 = 3.652563277e-3010299956639811952138 0.4812118253 l g"
#guard value30 "asin 3@-2 1@-10000000000000000000000 = 0.848062079 6.17395879e-3010299956639811952138 g l"
#guard value30 "asin 5@-2 3@-10000000000000000000000 = 1.570796328 0.693147181 g g"
#guard value30 "asin 1 1@-10000000000000000000000 = 1.570796328 2.020814165e-1505149978319905976069 g l"
#guard value30 "asin 1@-10000000000000000000000 1@-20000000000000000000000 = 4.08368989e-3010299956639811952138 1.667652313e-6020599913279623904275 l l"
#guard value30 "asin 3@10000000000000000000000 1@-1 = 1.570796328 6.9314718e21 g l"
#guard value30 "acos 5@-2 3@-10000000000000000000000 = 1.633475957e-3010299956639811952137 -0.693147181 g l"
#guard value30 "acos 1 1@-10000000000000000000000 = 2.020814165e-1505149978319905976069 -2.020814165e-1505149978319905976069 g g"
#guard value30 "acos 1@-10000000000000000000000 1@-10000000000000000000000 = 1.570796328 -4.08368989e-3010299956639811952138 g g"
#guard value30 "acos -5@-2 3@-10000000000000000000000 = 3.141592655 -0.693147181 g l"
#guard value30 "acos 3@10000000000000000000000 1@-1 = 6.80614982e-3010299956639811952139 -6.9314718e21 g g"
#guard value30 "acos -1 -1@-10000000000000000000000 = 3.141592655 2.020814165e-1505149978319905976069 g l"
#guard value30 "acos 1@10000000000000000000000 3@10000000000000000000000 = 1.249045772 -6.9314718e21 g g"
#guard value30 "atan 3@-10000000000000000000000 1@-1 = 1.633475957e-3010299956639811952137 0.549306144 g l"
#guard value30 "atan 1@-1 5@-10000000000000000000000 = 0.463647609 1.633475957e-3010299956639811952137 g l"
#guard value30 "atan 1@-10000000000000000000000 1@-10000000000000000000000 = 4.08368989e-3010299956639811952138 4.08368989e-3010299956639811952138 l g"
#guard value30 "atan 3@-10000000000000000000000 -3@-1 = 1.570796328 -0.804718956 g l"
#guard value30 "atan 1@-10000000000000000000000 1 = 0.785398164 3.4657359e21 g l"
#guard value30 "atan 1@10000000000000000000000 1 = 1.570796328 1.667652313e-6020599913279623904275 g g"
#guard value30 "atan 1 3@10000000000000000000000 = 1.570796328 1.361229964e-3010299956639811952138 g g"
#guard value30 "atan 1@-20000000000000000000000 -1@-10000000000000000000000 = 1.667652313e-6020599913279623904275 -4.08368989e-3010299956639811952138 l g"

/-! ## Other floats -/

#guard value "asin 1 1 = 0.6662394324925153 1.0612750619050357 g g"
#guard value "acos 1 1 = 0.9045568943023814 -1.0612750619050357 g l"
#guard value "atan 1 1 = 1.0172219678978514 0.40235947810852507 l l"
#guard value "asin -2 3 = -0.5706527843210994 1.9833870299165355 l g"
#guard value "acos -2 3 = 2.141449111115996 -1.9833870299165355 g l"
#guard value "atan -2 3 = -1.4099210495965755 0.22907268296853878 g g"
#guard value "asin 3@-2 -1@-30 = 0.848062078981481 -1.4080273844645443e-9 l l"
#guard value "acos 1 1@-40 = 9.536743164061777e-7 -9.536743164063222e-7 l g"
#guard value "atan 1@-20 1 = 0.7853984018160274 7.278045395879483 l g"
#guard value "asin -1017292480427@-20 -647917487441@-3 = -0.0000119788797754699 -25.810734829946867 l g"
#guard value "acos 693533122183@-40 7@-10 = 0.888289576665128 -0.008809151416706558 l g"
#guard value "atan 9@-60 438010185525@-20 = 1.5707963267948966 2.393953461938739e-6 l l"
#guard value "asin 910597494405@-40 1@-3 = 0.9441319858007455 0.2115664542077422 g g"
#guard value "acos 854827695637@-20 -619665@-3 = 0.09472977402558828 14.30886292116261 l g"
#guard value "atan 546724217973@0 686609@-10 = 1.5707963267930676 2.2432253858447405e-21 g g"
#guard value "asin -1026478679475@0 -794811@-3 = -1.5707962300063545 -28.350302483632746 l l"
#guard value "acos -1@-40 113039@-10 = 1.5707963267949048 -5.3971840607792165 l l"
#guard value "atan -15@0 3@0 = -1.5067708970695632 0.012768732484103837 l l"
#guard value "asin -1027981@-60 -76587@-40 = -8.916313867790549e-13 -6.96554707246832e-8 l l"
#guard value "acos 370525864793@0 -15885@-20 = 4.088544945324281e-14 27.33133627031328 g l"
#guard value "atan 3@-60 1@-20 = 2.6020852139675772e-18 9.53674316406539e-7 l l"

/-! ## The axes, infinities and `NaN` -/

#guard value "asin 2 0 = 1.5707963267948966 1.3169578969248168 l g"
#guard value "asin -2 0 = -1.5707963267948966 1.3169578969248168 g g"
#guard value "asin 3@-2 0 = 0.848062078981481 0.0 l e"
#guard value "asin 0 2 = 0.0 1.4436354751788103 e l"
#guard value "asin 0 0 = 0.0 0.0 e e"
#guard value "acos 2 0 = 0.0 -1.3169578969248168 e l"
#guard value "acos -2 0 = 3.141592653589793 -1.3169578969248168 l l"
#guard value "acos -3@-2 0 = 2.4188584057763776 0.0 l e"
#guard value "acos 0 -2 = 1.5707963267948966 1.4436354751788103 l l"
#guard value "acos 1 0 = 0.0 0.0 e e"
#guard value "atan 2 0 = 1.1071487177940904 0.0 l e"
#guard value "atan 0 2 = 1.5707963267948966 0.5493061443340549 l g"
#guard value "atan 0 -2 = 1.5707963267948966 -0.5493061443340549 l l"
#guard value "atan 0 -1@-1 = 0.0 -0.5493061443340549 e l"
#guard value "atan 0 1 = 0.0 Infinity e e"
#guard value "atan 0 -1 = 0.0 -Infinity e e"
#guard value "asin inf inf = 0.7853981633974483 Infinity l e"
#guard value "acos -inf -inf = 2.356194490192345 Infinity l e"
#guard value "atan inf nan = 1.5707963267948966 0.0 l e"
#guard value "asin nan -inf = NaN -Infinity e e"

/-! ## Gaussian rationals -/

#guard valueRat "asin 5@-600 3/4 = 9.639679460411536e-181 0.6931471805599453 g l"
#guard valueRat "asin 3/5 1@-600 = 0.6435011087932844 3.012399831378605e-181 l g"
#guard valueRat "acos 5/3 4@-600 = 7.229759595308652e-181 -1.0986122886681098 g l"
#guard valueRat "acos 5/4 3@-600 = 9.639679460411536e-181 -0.6931471805599453 g g"
#guard valueRat "atan 3@-600 1/2 = 9.639679460411536e-181 0.5493061443340549 g g"
#guard valueRat "atan 1/2 5@-600 = 0.4636476090008061 9.639679460411536e-181 l l"
#guard valueRat "atan 1/3@-600 4/7 = 1.1927886201014275e-181 0.6496414920651304 g g"
#guard valueRat "asin 1/3 1/7 = 0.3358605672361888 0.15073984420250788 l g"
#guard valueRat "acos -22/7 1/3 = 3.0302578899617703 -1.8184994999396753 l l"
#guard valueRat "atan 100/3 -1/7 = 1.5408058719578523 -0.00012845346393317272 l l"
#guard valueRat "asin -7/5@100 3/11 = -1.5707963267948966 70.34433747317568 g l"
#guard valueRat "acos 1/3@-90 -5/3 = 1.5707963267948966 1.2837956627431926 l g"
#guard valueRat "atan 2/3 1/3@-90 = 0.5880026035475675 1.864139000645345e-28 l g"
#guard valueRat "asin -4/3 0 = -1.5707963267948966 0.7953654612239056 g l"
#guard valueRat "acos -4/3 0 = 3.141592653589793 -0.7953654612239056 l g"
#guard valueRat "acos 4/3 0 = 0.0 -0.7953654612239056 e g"
#guard valueRat "asin 1/3 0 = 0.3398369094541219 0.0 l e"
#guard valueRat "atan 0 -4/3 = 1.5707963267948966 -0.9729550745276566 l g"
#guard valueRat "atan 0 1/3 = 0.0 0.34657359027997264 e l"
#guard valueRat "atan 0 1 = 0.0 Infinity e e"
#guard valueRat "atan 0 -1 = 0.0 -Infinity e e"
#guard valueRat "atan 0 0 = 0.0 0.0 e e"
