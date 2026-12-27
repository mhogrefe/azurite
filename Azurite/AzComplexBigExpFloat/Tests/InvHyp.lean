/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.InvHyp
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `asinh z`, `acosh z` and `atanh z` on `AzComplexBigExpFloat`

Parts with exponents `±10^22`, other floats and Gaussian rationals, the axes with the sides of the branch cuts, and infinities and `NaN`.  The
values for finite numbers without extreme exponents agreed with mpmath, as did a sample of 240 results for random floats (2026-12-27).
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

private def run (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "asinh" => AzComplexBigExpFloat.asinhPrecRound ⟨f a, f b⟩ 53 53 .Nearest .Nearest
  | "acosh" => AzComplexBigExpFloat.acoshPrecRound ⟨f a, f b⟩ 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.atanhPrecRound ⟨f a, f b⟩ 53 53 .Nearest .Nearest

private def runRat (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "asinh" => AzComplexBigExpFloat.asinhGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "acosh" => AzComplexBigExpFloat.acoshGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.atanhGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of the function at `a + bi` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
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

#guard value "asinh 1@-10000000000000000000000 1@-10000000000000000000000 = 4.0836898914131625e-3010299956639811952138 4.0836898914131625e-3010299956639811952138 l g"
#guard value "asinh 5@-10000000000000000000000 3@-2 = 3.0869793954821686e-3010299956639811952137 0.848062078981481 l l"
#guard value "asinh 3@-10000000000000000000000 5@-2 = 0.6931471805599453 1.5707963267948966 l l"
#guard value "asinh 1@-10000000000000000000000 1 = 2.0208141654821114e-1505149978319905976069 1.5707963267948966 l l"
#guard value "asinh 1@-1 5@-10000000000000000000000 = 0.48121182505960347 1.8262816392457133e-3010299956639811952137 g g"
#guard value "asinh 5@-2 3@-10000000000000000000000 = 1.0475930126492587 7.653182552741601e-3010299956639811952138 g l"
#guard value "asinh -5@-2 -3@-10000000000000000000000 = -1.0475930126492587 -7.653182552741601e-3010299956639811952138 l g"
#guard value "asinh 3@10000000000000000000000 1@-1 = 6.931471805599453e21 6.806149819021937e-3010299956639811952139 g l"
#guard value "asinh 1 1@-10000000000000000000000 = 0.881373587019543 2.8876048144812033e-3010299956639811952138 g g"
#guard value "asinh -1 -1@-10000000000000000000000 = -0.881373587019543 -2.8876048144812033e-3010299956639811952138 l l"
#guard value "asinh 1@10000000000000000000000 3@10000000000000000000000 = 6.931471805599453e21 1.2490457723982544 g g"
#guard value "asinh 1@-10000000000000000000000 1@-20000000000000000000000 = 4.0836898914131625e-3010299956639811952138 1.6676523129230047e-6020599913279623904275 g g"
#guard value "asinh 1@-1 3@10000000000000000000000 = 6.931471805599453e21 1.5707963267948966 g l"
#guard value "acosh 1@-10000000000000000000000 1@-10000000000000000000000 = 4.0836898914131625e-3010299956639811952138 1.5707963267948966 l l"
#guard value "acosh 5@-10000000000000000000000 3@-2 = 0.6931471805599453 1.5707963267948966 l l"
#guard value "acosh 3@-10000000000000000000000 5@-2 = 1.0475930126492587 1.5707963267948966 g l"
#guard value "acosh 1@-10000000000000000000000 1 = 0.881373587019543 1.5707963267948966 g l"
#guard value "acosh 1@-1 5@-10000000000000000000000 = 2.357719458094343e-3010299956639811952137 1.0471975511965979 l g"
#guard value "acosh 5@-2 3@-10000000000000000000000 = 0.6931471805599453 1.633475956565265e-3010299956639811952137 l g"
#guard value "acosh -5@-2 -3@-10000000000000000000000 = 0.6931471805599453 -3.141592653589793 l g"
#guard value "acosh 3@10000000000000000000000 1@-1 = 6.931471805599453e21 6.806149819021937e-3010299956639811952139 g l"
#guard value "acosh 1 1@-10000000000000000000000 = 2.0208141654821114e-1505149978319905976069 2.0208141654821114e-1505149978319905976069 l g"
#guard value "acosh -1 -1@-10000000000000000000000 = 2.0208141654821114e-1505149978319905976069 -3.141592653589793 l g"
#guard value "acosh 1@10000000000000000000000 3@10000000000000000000000 = 6.931471805599453e21 1.2490457723982544 g g"
#guard value "acosh 1@-10000000000000000000000 1@-20000000000000000000000 = 1.6676523129230047e-6020599913279623904275 1.5707963267948966 l l"
#guard value "acosh 1@-1 3@10000000000000000000000 = 6.931471805599453e21 1.5707963267948966 g l"
#guard value "atanh 1@-10000000000000000000000 1@-10000000000000000000000 = 4.0836898914131625e-3010299956639811952138 4.0836898914131625e-3010299956639811952138 g l"
#guard value "atanh 5@-10000000000000000000000 3@-2 = 1.306780765252212e-3010299956639811952137 0.6435011087932844 g l"
#guard value "atanh 3@-10000000000000000000000 5@-2 = 4.780905238727605e-3010299956639811952138 0.8960553845713439 l l"
#guard value "atanh 1@-10000000000000000000000 1 = 2.0418449457065812e-3010299956639811952138 0.7853981633974483 g l"
#guard value "atanh 1@-1 5@-10000000000000000000000 = 0.5493061443340549 2.722459927608775e-3010299956639811952137 g g"
#guard value "atanh 5@-2 3@-10000000000000000000000 = 1.0986122886681098 1.5707963267948966 g l"
#guard value "atanh -5@-2 -3@-10000000000000000000000 = -1.0986122886681098 -1.5707963267948966 l g"
#guard value "atanh 3@10000000000000000000000 1@-1 = 1.3612299638043874e-3010299956639811952138 1.5707963267948966 l l"
#guard value "atanh 1 1@-10000000000000000000000 = 3.4657359027997266e21 0.7853981633974483 g l"
#guard value "atanh -1 -1@-10000000000000000000000 = -3.4657359027997266e21 -0.7853981633974483 l g"
#guard value "atanh 1@10000000000000000000000 3@10000000000000000000000 = 4.0836898914131627e-3010299956639811952139 1.5707963267948966 g l"
#guard value "atanh 1@-10000000000000000000000 1@-20000000000000000000000 = 4.0836898914131625e-3010299956639811952138 1.6676523129230047e-6020599913279623904275 l l"
#guard value "atanh 1@-1 3@10000000000000000000000 = 9.26473507179447e-6020599913279623904277 1.5707963267948966 l l"

/-! ## Other floats -/

#guard value "asinh 1 1 = 1.0612750619050357 0.6662394324925153 g g"
#guard value "asinh -2 3 = -1.9686379257930964 0.9646585044076028 l g"
#guard value "asinh 3@-2 -1@-30 = 0.6931471805599453 -7.450580596923829e-10 l l"
#guard value "asinh 1 1@-40 = 0.881373587019543 6.431098710768743e-13 g g"
#guard value "asinh 1@-20 1 = 0.000976562577610198 1.569819764372507 g g"
#guard value "asinh -1027981@-60 -76587@-40 = -8.916313867790592e-13 -6.965547072468331e-8 g g"
#guard value "asinh 370525864793 -15885@-20 = 27.33133627031328 -4.088544945324281e-14 l l"
#guard value "asinh 9@-60 438010185525@-20 = 13.635711571035367 1.5707963267948966 g l"
#guard value "asinh -3 -4 = -2.2999140408792695 -0.9176168533514787 g l"
#guard value "acosh 1 1 = 1.0612750619050357 0.9045568943023814 g g"
#guard value "acosh -2 3 = 1.9833870299165355 2.141449111115996 g g"
#guard value "acosh 3@-2 -1@-30 = 1.4080273844645443e-9 -0.7227342478134157 g l"
#guard value "acosh 1 1@-40 = 9.536743164063222e-7 9.536743164061777e-7 l l"
#guard value "acosh 1@-20 1 = 0.8813735870197038 1.5707956524453204 g l"
#guard value "acosh -1027981@-60 -76587@-40 = 6.96554707246832e-8 -1.5707963267957883 g l"
#guard value "acosh 370525864793 -15885@-20 = 27.33133627031328 -4.088544945324281e-14 l l"
#guard value "acosh 9@-60 438010185525@-20 = 13.635711571038232 1.5707963267948966 g l"
#guard value "acosh -3 -4 = 2.305509031243477 -2.2047801924340735 g l"
#guard value "atanh 1 1 = 0.40235947810852507 1.0172219678978514 l l"
#guard value "atanh -2 3 = -0.14694666622552977 1.3389725222944935 l l"
#guard value "atanh 3@-2 -1@-30 = 0.9729550745276566 -2.128737313406808e-9 l g"
#guard value "atanh 1 1@-40 = 14.209517201478878 0.7853981633976757 l l"
#guard value "atanh 1@-20 1 = 4.7683715820305274e-7 0.7853981633976757 g l"
#guard value "atanh -1027981@-60 -76587@-40 = -8.916313867790527e-13 -6.965547072468314e-8 g g"
#guard value "atanh 370525864793 -15885@-20 = 2.698866921365032e-12 -1.5707963267948966 g g"
#guard value "atanh 9@-60 438010185525@-20 = 4.473775395355504e-29 1.5707939328414346 l l"
#guard value "atanh -3 -4 = -0.1175009073114339 -1.4099210495965755 l g"
#guard value "asinh 5@2 635017@-3 = 11.975112719752811 1.5705443650417044 l l"
#guard value "acosh 201059@2 -3@-20 = 14.290795217986782 -3.5574420309722042e-12 l g"
#guard value "atanh -1@-20 5@2 = -2.3782401905392714e-9 1.520837931072954 g g"
#guard value "asinh -748819@0 -5@-40 = -14.219399758315621 -6.072860743197737e-18 g g"
#guard value "acosh 5@0 -441607@-1 = 12.99817562553018 -1.5707736822263136 l g"
#guard value "atanh -5@-60 -3@-1 = -1.3344026738283132e-18 -0.982793723247329 l g"
#guard value "asinh 234743633111@-3 -130479@-40 = 24.795465471549214 -4.044240352589791e-18 l g"
#guard value "acosh -3@-60 -1@-60 = 8.673617379884035e-19 -1.5707963267948966 l g"
#guard value "atanh 5@-3 1@-40 = 0.7331685343967135 1.4925041259863437e-12 l l"
#guard value "asinh 3@0 -1@-1 = 1.8301947623375088 -0.15700459478894233 g l"
#guard value "acosh -377693@0 -423140491461@-40 = 13.534984155860089 -3.1415916346563337 g g"
#guard value "atanh -3@-3 -5@-1 = -0.050915218207237524 -1.1968853897675342 l l"

/-! ## The axes, infinities and `NaN` -/

#guard value "asinh 0 2 = 1.3169578969248168 1.5707963267948966 g l"
#guard value "asinh 0 -2 = 1.3169578969248168 -1.5707963267948966 g g"
#guard value "asinh 0 1@-1 = 0.0 0.5235987755982989 e g"
#guard value "asinh 2 0 = 1.4436354751788103 0.0 l e"
#guard value "asinh -2 0 = -1.4436354751788103 0.0 g e"
#guard value "asinh 1@-1 0 = 0.48121182505960347 0.0 g e"
#guard value "asinh -3@-2 0 = -0.6931471805599453 0.0 g e"
#guard value "asinh 0 0 = 0.0 0.0 e e"
#guard value "asinh 1 0 = 0.881373587019543 0.0 g e"
#guard value "asinh -1 0 = -0.881373587019543 0.0 l e"
#guard value "asinh 0 1 = 0.0 1.5707963267948966 e l"
#guard value "asinh inf inf = Infinity 0.7853981633974483 e l"
#guard value "asinh -inf -inf = -Infinity -0.7853981633974483 e g"
#guard value "asinh nan inf = Infinity NaN e e"
#guard value "asinh inf nan = Infinity NaN e e"
#guard value "acosh 0 2 = 1.4436354751788103 1.5707963267948966 l l"
#guard value "acosh 0 -2 = 1.4436354751788103 -1.5707963267948966 l g"
#guard value "acosh 0 1@-1 = 0.48121182505960347 1.5707963267948966 g l"
#guard value "acosh 2 0 = 1.3169578969248168 0.0 g e"
#guard value "acosh -2 0 = 1.3169578969248168 3.141592653589793 g l"
#guard value "acosh 1@-1 0 = 0.0 1.0471975511965979 e g"
#guard value "acosh -3@-2 0 = 0.0 2.4188584057763776 e l"
#guard value "acosh 0 0 = 0.0 1.5707963267948966 e l"
#guard value "acosh 1 0 = 0.0 0.0 e e"
#guard value "acosh -1 0 = 0.0 3.141592653589793 e l"
#guard value "acosh 0 1 = 0.881373587019543 1.5707963267948966 g l"
#guard value "acosh inf inf = Infinity 0.7853981633974483 e l"
#guard value "acosh -inf -inf = Infinity -2.356194490192345 e g"
#guard value "acosh nan inf = Infinity NaN e e"
#guard value "acosh inf nan = Infinity NaN e e"
#guard value "atanh 0 2 = 0.0 1.1071487177940904 e l"
#guard value "atanh 0 -2 = 0.0 -1.1071487177940904 e g"
#guard value "atanh 0 1@-1 = 0.0 0.4636476090008061 e l"
#guard value "atanh 2 0 = 0.5493061443340549 1.5707963267948966 g l"
#guard value "atanh -2 0 = -0.5493061443340549 1.5707963267948966 l l"
#guard value "atanh 1@-1 0 = 0.5493061443340549 0.0 g e"
#guard value "atanh -3@-2 0 = -0.9729550745276566 0.0 g e"
#guard value "atanh 0 0 = 0.0 0.0 e e"
#guard value "atanh 1 0 = Infinity 0.0 e e"
#guard value "atanh -1 0 = -Infinity 0.0 e e"
#guard value "atanh 0 1 = 0.0 0.7853981633974483 e l"
#guard value "atanh inf inf = 0.0 1.5707963267948966 e l"
#guard value "atanh -inf -inf = 0.0 -1.5707963267948966 e g"
#guard value "atanh nan inf = 0.0 1.5707963267948966 e l"
#guard value "atanh inf nan = 0.0 NaN e e"

/-! ## Gaussian rationals -/

#guard valueRat "asinh 1/3 1/7 = 0.3303879761515609 0.13581697894793185 g l"
#guard valueRat "asinh -22/7 1/3 = -1.8675270722841284 0.10077242789633707 g g"
#guard valueRat "asinh 100/3 -1/7 = 4.199939173185856 -0.004283760847042115 g l"
#guard valueRat "asinh 3/4 5@-600 = 0.6931471805599453 9.639679460411536e-181 l g"
#guard valueRat "asinh 5@-600 3/4 = 1.821728183616159e-180 0.848062078981481 l l"
#guard valueRat "asinh 5/3 4@-600 = 1.2837956627431926 4.959574166063644e-181 g l"
#guard valueRat "asinh -4/3 0 = -1.0986122886681098 0.0 l e"
#guard valueRat "asinh 1/3 0 = 0.32745015023725843 0.0 l e"
#guard valueRat "asinh 0 4/3 = 0.7953654612239056 1.5707963267948966 l l"
#guard valueRat "asinh 0 -4/3 = 0.7953654612239056 -1.5707963267948966 l g"
#guard valueRat "asinh 1 0 = 0.881373587019543 0.0 g e"
#guard valueRat "asinh -1 0 = -0.881373587019543 0.0 l e"
#guard valueRat "asinh 0 0 = 0.0 0.0 e e"
#guard valueRat "acosh 1/3 1/7 = 0.15073984420250788 1.2349357595587078 g g"
#guard valueRat "acosh -22/7 1/3 = 1.8184994999396753 3.0302578899617703 g l"
#guard valueRat "acosh 100/3 -1/7 = 4.199489197905107 -0.0042876178501645434 l g"
#guard valueRat "acosh 3/4 5@-600 = 1.821728183616159e-180 0.7227342478134157 l g"
#guard valueRat "acosh 5@-600 3/4 = 0.6931471805599453 1.5707963267948966 l l"
#guard valueRat "acosh 5/3 4@-600 = 1.0986122886681098 7.229759595308652e-181 g g"
#guard valueRat "acosh -4/3 0 = 0.7953654612239056 3.141592653589793 l l"
#guard valueRat "acosh 1/3 0 = 0.0 1.2309594173407747 e g"
#guard valueRat "acosh 0 4/3 = 1.0986122886681098 1.5707963267948966 g l"
#guard valueRat "acosh 0 -4/3 = 1.0986122886681098 -1.5707963267948966 g g"
#guard valueRat "acosh 1 0 = 0.0 0.0 e e"
#guard valueRat "acosh -1 0 = 0.0 3.141592653589793 e l"
#guard valueRat "acosh 0 0 = 0.0 1.5707963267948966 e l"
#guard valueRat "atanh 1/3 1/7 = 0.33820331062410997 0.1589145029359411 g l"
#guard valueRat "atanh -22/7 1/3 = -0.32525868956226917 1.5337803464733453 g l"
#guard valueRat "atanh 100/3 -1/7 = 0.03000845285970724 -1.5706676419163732 l l"
#guard valueRat "atanh 3/4 5@-600 = 0.9729550745276566 2.7541941315461533e-180 l g"
#guard valueRat "atanh 5@-600 3/4 = 7.71174356832923e-181 0.6435011087932844 g l"
#guard valueRat "atanh 5/3 4@-600 = 0.6931471805599453 1.5707963267948966 l l"
#guard valueRat "atanh -4/3 0 = -0.9729550745276566 1.5707963267948966 g l"
#guard valueRat "atanh 1/3 0 = 0.34657359027997264 0.0 l e"
#guard valueRat "atanh 0 4/3 = 0.0 0.9272952180016122 e l"
#guard valueRat "atanh 0 -4/3 = 0.0 -0.9272952180016122 e g"
#guard valueRat "atanh 1 0 = Infinity 0.0 e e"
#guard valueRat "atanh -1 0 = -Infinity 0.0 e e"
#guard valueRat "atanh 0 0 = 0.0 0.0 e e"
