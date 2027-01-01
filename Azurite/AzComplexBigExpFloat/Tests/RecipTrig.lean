/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.RecipTrigGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `sec z`, `csc z` and `cot z` on `AzComplexBigExpFloat`

Tiny arguments (`2^(−10^22)`: next to `1`, `ab` or a part of `1/z`), a large imaginary part (the imaginary part of the cotangent is
next to `±1`), and samples of 450 results for floats and 240 for Gaussian rationals, which all agreed, with their comparisons, with mpmath
at 12,000 bits or more (2026-12-27).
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
  | "sec" => AzComplexBigExpFloat.secPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | "csc" => AzComplexBigExpFloat.cscPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | _ => AzComplexBigExpFloat.cotPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest

private def runRat (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "sec" => AzComplexBigExpFloat.secGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "csc" => AzComplexBigExpFloat.cscGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.cotGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest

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

/-! ## Extremely small and large arguments -/

#guard value30 "sec 1@-10000000000000000000000 1@-10000000000000000000000 = 1.0 1.667652313e-6020599913279623904275 g g"
#guard value30 "sec 2@-10000000000000000000000 1@-10000000000000000000000 = 1.0 3.335304626e-6020599913279623904275 l l"
#guard value30 "sec 1@-10000000000000000000000 2@-10000000000000000000000 = 1.0 3.335304626e-6020599913279623904275 g g"
#guard value30 "sec -5@-10000000000000000000000 5@-10000000000000000000000 = 1.0 -4.16913078e-6020599913279623904274 g l"
#guard value30 "sec 1@-10000000000000000000000 1@-20000000000000000000000 = 1.0 6.81017489e-9030899869919435856413 l l"
#guard value30 "csc 1@-10000000000000000000000 1@-10000000000000000000000 = 1.224382882e3010299956639811952137 -1.224382882e3010299956639811952137 l l"
#guard value30 "csc 2@-10000000000000000000000 1@-10000000000000000000000 = 9.79506306e3010299956639811952136 -4.89753153e3010299956639811952136 l g"
#guard value30 "csc 1@-10000000000000000000000 2@-10000000000000000000000 = 4.89753153e3010299956639811952136 -9.79506306e3010299956639811952136 l g"
#guard value30 "csc -5@-10000000000000000000000 5@-10000000000000000000000 = -2.448765764e3010299956639811952136 -2.448765764e3010299956639811952136 g g"
#guard value30 "csc 1@-10000000000000000000000 1@-20000000000000000000000 = 2.448765765e3010299956639811952137 -1.0 g l"
#guard value30 "cot 1@-10000000000000000000000 1@-10000000000000000000000 = 1.224382882e3010299956639811952137 -1.224382882e3010299956639811952137 g g"
#guard value30 "cot 2@-10000000000000000000000 1@-10000000000000000000000 = 9.79506306e3010299956639811952136 -4.89753153e3010299956639811952136 l g"
#guard value30 "cot 1@-10000000000000000000000 2@-10000000000000000000000 = 4.89753153e3010299956639811952136 -9.79506306e3010299956639811952136 l g"
#guard value30 "cot -5@-10000000000000000000000 5@-10000000000000000000000 = -2.448765764e3010299956639811952136 -2.448765764e3010299956639811952136 g g"
#guard value30 "cot 1@-10000000000000000000000 1@-20000000000000000000000 = 2.448765765e3010299956639811952137 -1.0 g l"
#guard value30 "sec 1 1@70 = 2.311573275e-512724426258788528807 3.600062075e-512724426258788528807 g g"
#guard value30 "sec 1@-1 1@70 = 3.754558096e-512724426258788528807 2.051124436e-512724426258788528807 g l"
#guard value30 "csc 1 1@70 = 3.600062075e-512724426258788528807 -2.311573275e-512724426258788528807 g l"
#guard value30 "csc 1@-1 1@70 = 2.051124436e-512724426258788528807 -3.754558096e-512724426258788528807 l l"
#guard value30 "cot 1 1@70 = 8.32180727e-1025448852517577057614 -1.0 l l"
#guard value30 "cot 1@-1 1@70 = 7.70106585e-1025448852517577057614 -1.0 l g"

/-! ## The pole -/

#guard value "csc 0 0 = NaN NaN e e"
#guard value "cot 0 0 = NaN NaN e e"
#guard value "sec 0 0 = 1.0 0.0 e e"
#guard valueRat "csc 0 0 = NaN NaN e e"
#guard valueRat "sec 0 0 = 1.0 0.0 e e"
#guard value "cot nan inf = 0.0 -1.0 e e"
#guard value "sec nan -inf = 0.0 0.0 e e"

/-! ## Samples -/

#guard value "sec 4421398595017775@-50 4421398595017775@-50 = -0.027874882915919694 -0.02785324907653136 g g"
#guard value "sec -35@-300 -35@-300 = 1.0 2.952151834751033e-178 g g"
#guard value "sec 303508690655485@-101 1174270695056349@-50 = 0.6269555913027066 5.847180033122552e-17 l g"
#guard value "sec -4@-3 6@-200 = 1.139493927324549 -2.32432745699168e-60 l g"
#guard value "csc -8698348264470159@-51 4@-11 = 1.514397994596025 0.003363887206578382 l l"
#guard value "csc -3@-10 -985409663@-80 = -341.3338216150723 9.496726836210234e-11 l g"
#guard value "csc -283@-3 -4700255182846195@-135 = 1.3709431159065806 -1.387412754101282e-25 l g"
#guard value "csc 12@-100 -21@-99 = 7.972645284454273e27 2.7904258495589954e28 g l"
#guard value "csc -8000980610223289@-214 11@-5 = -2.620406407198647e-48 -2.852579331339559 l l"
#guard value "cot 13@-300 13@-300 = 7.834753755132639e88 -7.834753755132639e88 g l"
#guard value "cot -5988998196771445@-54 6433@-10 = -4.31159510429044e-6 -1.0000054994143754 l l"
#guard value "cot -2@-2 -2@-2 = -0.839139579024831 1.1719451445243514 g l"
#guard value "cot -132719733@-40 1476770189465271@-53 = -0.0044504219759547 -6.15380635591206 l g"

#guard valueRat "sec -53/24 -14/7@-150 = -1.6800565060068233 3.178330167750803e-45 g g"
#guard valueRat "sec 1/1@-60 -15/10 = 0.4250960349422805 -3.3373905519315714e-19 g g"
#guard valueRat "sec -14/2 56/32 = 0.2674765818292023 -0.21942703892129595 l g"
#guard valueRat "sec 38/4 -17/3@-150 = -1.002835863181748 3.000706303071742e-46 l l"
#guard valueRat "csc 14/1 -22/3 = 0.0012945092914959848 0.00017868578030364493 l g"
#guard valueRat "csc -36/17 -21/10 = -0.20940237941415546 -0.12371329109434012 l g"
#guard valueRat "csc 16/37 12/1 = 5.149839966566088e-6 -0.000011157263557759986 l g"
#guard valueRat "csc 1/3@-20 19/6 = 2.6937526307797344e-8 -0.08443765704061182 g l"
#guard valueRat "cot -17/22 216/19 = -2.669349655244869e-10 -1.0000000000067661 l l"
#guard valueRat "cot 35/36 13/4 = 0.0027963341302052157 -0.998899136603187 g l"
#guard valueRat "cot 11/34 -49/30 = 0.04888004842315479 1.061600666788072 g l"
#guard valueRat "cot 53/36 18/16 = 0.03390460676332453 -0.8120146432917846 l g"
#guard (AzComplexBigExpFloat.secPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN
