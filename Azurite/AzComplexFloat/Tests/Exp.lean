/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Exp
import Azurite.AzComplexFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for `e^z` and `e^z − 1` on `AzComplexFloat`

The values and special values of `e^z` at 10 bits are a sample of cases that all agree with Malachite's
`ComplexFloat` (2026-12-25); the strings hold the two parts and the two comparisons.
-/

open Azurite Azurite.AzComplexFloat

private def P (k : Int) : AzFloat := .ofBig (.powerOf2 (AzInt.ofInt k))
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
/-- A part by name. -/
private def V : String → AzFloat
  | "0" => .posZero | "-0" => -.posZero | "1" => P 0 | "-1" => -P 0 | "2" => P 1
  | "inf" => .infinity true | "-inf" => .infinity false | _ => .nan
private def C (a b : String) : AzComplexFloat := ⟨V a, V b⟩
private def Q (s : String) : AzGaussianRat := (AzGaussianRat.parse s).get!
private def sh (r : Rounded) : String := s!"{r.1.re} {r.1.im} {o r.2.1} {o r.2.2}"
private def M (a b : String) : String := sh (expM1PrecRound (C a b) 10 10 .Nearest .Nearest)

/-! ## `e^z` -/

#guard sh (expPrecRound (C "0" "-inf") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "-0" "inf") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "-0" "nan") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "inf" "0") 10 10 .Nearest .Nearest)
  == "Infinity 0.0 eq eq"
#guard sh (expPrecRound (C "inf" "1") 10 10 .Nearest .Nearest)
  == "Infinity Infinity eq eq"
#guard sh (expPrecRound (C "nan" "0") 10 10 .Nearest .Nearest)
  == "NaN 0.0 eq eq"
#guard sh (expPrecRound (C "nan" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "nan" "-inf") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "-1" "nan") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "inf" "1") 10 10 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sh (expPrecRound (C "inf" "-inf") 10 10 .Floor .Floor)
  == "Infinity NaN eq eq"
#guard sh (expPrecRound (C "inf" "nan") 10 10 .Floor .Floor)
  == "Infinity NaN eq eq"
#guard sh (expPrecRound (C "nan" "-1") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "nan" "nan") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "0" "-0") 10 10 .Nearest .Nearest)
  == "1.0 -0.0 eq eq"
#guard sh (expPrecRound (C "-0" "0") 10 10 .Nearest .Nearest)
  == "1.0 0.0 eq eq"
#guard sh (expPrecRound (C "-1" "-0") 10 10 .Nearest .Nearest)
  == "0.3677 -0.0 lt eq"
#guard sh (expPrecRound (C "2" "0") 10 10 .Nearest .Nearest)
  == "7.39 0.0 gt eq"
#guard sh (expPrecRound (C "2" "-0") 10 10 .Nearest .Nearest)
  == "7.39 -0.0 gt eq"
#guard sh (expPrecRound (C "-inf" "-1") 10 10 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sh (expPrecRound (C "-inf" "inf") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (expPrecRound (C "-inf" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (expPrecRound (C "2" "0") 10 10 .Floor .Floor)
  == "7.38 0.0 lt eq"
#guard sh (expPrecRound (C "2" "-0") 10 10 .Floor .Floor)
  == "7.38 -0.0 lt eq"
#guard sh (expPrecRound (C "inf" "-0") 10 10 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sh (expPrecRound (C "-inf" "2") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (expPrecRound (C "-inf" "inf") 10 10 .Floor .Floor)
  == "0.0 0.0 eq eq"
#guard sh (expPrecRound (C "-inf" "nan") 10 10 .Floor .Floor)
  == "0.0 0.0 eq eq"
#guard sh (expPrecRound (C "-0" "0") 10 10 .Floor .Floor)
  == "1.0 0.0 eq eq"
#guard sh (expPrecRound (C "-0" "-1") 10 10 .Floor .Floor)
  == "0.54 -0.842 lt lt"
#guard sh (expPrecRound (C "1" "-inf") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (expPrecRound (C "-1" "-0") 10 10 .Floor .Floor)
  == "0.3677 -0.0 lt eq"
#guard sh (expPrecRound (C "-1" "2") 10 10 .Floor .Floor)
  == "-0.1533 0.3345 lt lt"
#guard sh (expPrecRound (C "-inf" "-inf") 10 10 .Floor .Floor)
  == "0.0 0.0 eq eq"

/-! ## `e^z − 1`: special values -/

#guard M "0" "0" == "0.0 0.0 eq eq"
#guard M "-0" "0" == "-0.0 0.0 eq eq"
#guard M "-0" "-0" == "-0.0 -0.0 eq eq"
#guard M "nan" "-0" == "NaN -0.0 eq eq"
#guard M "-inf" "-0" == "-1.0 -0.0 eq eq"
#guard M "-inf" "1" == "-1.0 0.0 eq eq"
#guard M "-inf" "-1" == "-1.0 -0.0 eq eq"
#guard M "-inf" "nan" == "-1.0 0.0 eq eq"
#guard M "inf" "2" == "-Infinity Infinity eq eq"
#guard M "inf" "-1" == "Infinity -Infinity eq eq"
#guard M "inf" "inf" == "Infinity NaN eq eq"
#guard M "1" "inf" == "NaN NaN eq eq"

/-! ## `e^z − 1`: values, from 400-bit computations -/

private def F (s : String) : AzFloat := (AzFloat.ofDecimalString s 53).get!
private def M53 (a b : String) : String := sh (expM1PrecRound ⟨F a, F b⟩ 53 53 .Nearest .Nearest)

#guard M53 "1.1" "2.3" == "-3.0016037856990585 2.2402222623010695 lt gt"
#guard M53 "0" "1e-5" == "-4.999999999958334e-11 9.999999999833334e-6 lt lt"
#guard M53 "0.02" "0.2" == "-0.0001347639709285072 0.20268271749934028 lt lt"
#guard sh (expM1PrecRound ⟨-P 1000, P 0⟩ 10 10 .Nearest .Floor) == "-1.0 0.0 lt lt"
#guard sh (expM1PrecRound ⟨P 1000, P 1⟩ 10 10 .Nearest .Nearest) == "-Infinity Infinity lt gt"
#guard sh (expM1GaussianRatPrecRound (Q "10000000000000+2i") 10 10 .Nearest .Nearest)
  == "-Infinity Infinity lt gt"
#guard sh (expM1GaussianRatPrecRound (Q "1/1000-i/500") 53 53 .Nearest .Nearest)
  == "0.000998498166375342 -0.00200199966566635 gt lt"

/-! ## `e^z` and `e^z − 1` without precisions -/

#guard toString (exp ⟨F "1.1", F "2.3"⟩) == "-2.0016037856990585+2.2402222623010695i"
#guard toString (expM1 ⟨F "1.1", F "2.3"⟩) == "-3.0016037856990585+2.2402222623010695i"
#guard sh (expPrecRound (C "1" "1") 0 10 .Nearest .Nearest) == "NaN NaN eq eq"
