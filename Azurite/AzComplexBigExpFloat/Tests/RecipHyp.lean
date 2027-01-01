/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.RecipHyp
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `sech z`, `csch z` and `coth z` on `AzComplexBigExpFloat`

Tiny arguments (`2^(−10^22)`: next to `1`, `ab` or a part of `1/z`), a large real part (the real part of the hyperbolic cotangent is next to
`±1`), and samples of 260 results for floats and 80 for Gaussian rationals, which all agreed, with their comparisons, with mpmath at
12,000 bits or more (2026-12-27).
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
  | "sech" => AzComplexBigExpFloat.sechPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | "csch" => AzComplexBigExpFloat.cschPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  | _ => AzComplexBigExpFloat.cothPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest

private def runRat (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "sech" => AzComplexBigExpFloat.sechGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "csch" => AzComplexBigExpFloat.cschGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.cothGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest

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

#guard value30 "sech 1@-10000000000000000000000 1@-10000000000000000000000 = 1.0 -1.667652313e-6020599913279623904275 g l"
#guard value30 "sech 2@-10000000000000000000000 1@-10000000000000000000000 = 1.0 -3.335304626e-6020599913279623904275 g l"
#guard value30 "sech 1@-10000000000000000000000 2@-10000000000000000000000 = 1.0 -3.335304626e-6020599913279623904275 l g"
#guard value30 "sech -5@-10000000000000000000000 5@-10000000000000000000000 = 1.0 4.16913078e-6020599913279623904274 g g"
#guard value30 "csch 1@-10000000000000000000000 1@-10000000000000000000000 = 1.224382882e3010299956639811952137 -1.224382882e3010299956639811952137 g g"
#guard value30 "csch 2@-10000000000000000000000 1@-10000000000000000000000 = 9.79506306e3010299956639811952136 -4.89753153e3010299956639811952136 l g"
#guard value30 "csch 1@-10000000000000000000000 2@-10000000000000000000000 = 4.89753153e3010299956639811952136 -9.79506306e3010299956639811952136 l g"
#guard value30 "csch -5@-10000000000000000000000 5@-10000000000000000000000 = -2.448765764e3010299956639811952136 -2.448765764e3010299956639811952136 g g"
#guard value30 "coth 1@-10000000000000000000000 1@-10000000000000000000000 = 1.224382882e3010299956639811952137 -1.224382882e3010299956639811952137 l l"
#guard value30 "coth 2@-10000000000000000000000 1@-10000000000000000000000 = 9.79506306e3010299956639811952136 -4.89753153e3010299956639811952136 l g"
#guard value30 "coth 1@-10000000000000000000000 2@-10000000000000000000000 = 4.89753153e3010299956639811952136 -9.79506306e3010299956639811952136 l g"
#guard value30 "coth -5@-10000000000000000000000 5@-10000000000000000000000 = -2.448765764e3010299956639811952136 -2.448765764e3010299956639811952136 g g"
#guard value30 "sech 1@70 1 = 2.311573275e-512724426258788528807 -3.600062075e-512724426258788528807 g l"
#guard value30 "sech 1@70 1@-1 = 3.754558096e-512724426258788528807 -2.051124436e-512724426258788528807 g g"
#guard value30 "csch 1@70 1 = 2.311573275e-512724426258788528807 -3.600062075e-512724426258788528807 g l"
#guard value30 "csch 1@70 1@-1 = 3.754558096e-512724426258788528807 -2.051124436e-512724426258788528807 g g"
#guard value30 "coth 1@70 1 = 1.0 -8.32180727e-1025448852517577057614 g g"
#guard value30 "coth 1@70 1@-1 = 1.0 -7.70106585e-1025448852517577057614 l g"

/-! ## The pole, and an infinite real part -/

#guard value "csch 0 0 = NaN NaN e e"
#guard value "coth 0 0 = NaN NaN e e"
#guard value "sech 0 0 = 1.0 0.0 e e"
#guard valueRat "coth 0 0 = NaN NaN e e"
#guard value "coth -inf nan = -1.0 0.0 e e"
#guard value "sech inf nan = 0.0 0.0 e e"

/-! ## Samples -/

#guard value "sech 4421398595017775@-50 4421398595017775@-50 = -0.027874882915919694 0.02785324907653136 g l"
#guard value "sech -35@-300 -35@-300 = 1.0 -2.952151834751033e-178 g l"
#guard value "sech 1174270695056349@-50 303508690655485@-101 = 0.6269555913027066 -5.847180033122552e-17 l l"
#guard value "sech 6@-200 -4@-3 = 1.139493927324549 2.32432745699168e-60 l l"
#guard value "sech 8650387513352793@-54 3102354941634319@-281 = 0.8948344544282197 -3.18953796816731e-70 l g"
#guard value "csch 4@-11 -8698348264470159@-51 = -0.003363887206578382 -1.514397994596025 g g"
#guard value "csch -985409663@-80 -3@-10 = -9.496726836210234e-11 341.3338216150723 l g"
#guard value "csch -4700255182846195@-135 -283@-3 = 1.387412754101282e-25 -1.3709431159065806 l g"
#guard value "csch -21@-99 12@-100 = -2.7904258495589954e28 -7.972645284454273e27 g l"
#guard value "csch 11@-5 -8000980610223289@-214 = 2.852579331339559 2.620406407198647e-48 g g"
#guard value "coth 13@-300 13@-300 = 7.834753755132639e88 -7.834753755132639e88 g l"
#guard value "coth 6433@-10 -5988998196771445@-54 = 1.0000054994143754 4.31159510429044e-6 g g"
#guard value "coth -2@-2 -2@-2 = -1.1719451445243514 0.839139579024831 g l"
#guard value "coth 1476770189465271@-53 -132719733@-40 = 6.15380635591206 0.0044504219759547 l g"
#guard value "coth 19@-40 19@-40 = 28934516520.42105 -28934516520.42105 l g"

#guard valueRat "sech -53/24 -14/7@-150 = 0.21714536783031932 -2.9702499932769793e-46 l g"
#guard valueRat "csch 14/1 -22/3 = 8.272756843900732e-7 1.4426971216409511e-6 g l"
#guard valueRat "csch -36/17 -21/10 = 0.11802211501173715 0.20772784267891337 g l"
#guard valueRat "csch 16/37 12/1 = 0.7730977477898386 1.2067738263289889 g l"
#guard valueRat "csch 1/3@-20 19/6 = -0.0005055750298973507 39.886107932333054 l l"
#guard valueRat "coth -17/22 216/19 = -0.7025266123596119 0.21293866132160416 l l"
#guard (AzComplexBigExpFloat.sechPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN
