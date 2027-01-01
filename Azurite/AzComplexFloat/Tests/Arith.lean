/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.GaussianRat
import Azurite.AzGaussianRat.Parse

/-!
# Tests for the arithmetic on `AzComplexFloat`: signed zeros, infinities and `NaN`

Two operands with parts from `±0`, `±1`, `2`, `±∞`, `NaN`, at 10 bits, to nearest and in `Floor` mode.  The
strings hold the two parts and the two comparisons.  All 80640 such cases, of which this is a sample,
agree with Malachite's `ComplexFloat` (2026-12-25).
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

/-! ## Sums -/

#guard sh (addPrecRound (C "0" "1") (C "0" "-1") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (addPrecRound (C "0" "2") (C "0" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 -Infinity eq eq"
#guard sh (addPrecRound (C "-0" "nan") (C "-0" "-0") 10 10 .Nearest .Nearest)
  == "-0.0 NaN eq eq"
#guard sh (addPrecRound (C "-1" "2") (C "1" "1") 10 10 .Nearest .Nearest)
  == "0.0 3.0 eq eq"
#guard sh (addPrecRound (C "-1" "inf") (C "1" "nan") 10 10 .Nearest .Nearest)
  == "0.0 NaN eq eq"
#guard sh (addPrecRound (C "0" "0") (C "0" "1") 10 10 .Floor .Floor)
  == "0.0 1.0 eq eq"
#guard sh (addPrecRound (C "-0" "1") (C "0" "-0") 10 10 .Floor .Floor)
  == "-0.0 1.0 eq eq"
#guard sh (addPrecRound (C "1" "-0") (C "-0" "-0") 10 10 .Floor .Floor)
  == "1.0 -0.0 eq eq"
#guard sh (addPrecRound (C "2" "0") (C "-0" "-0") 10 10 .Floor .Floor)
  == "2.0 -0.0 eq eq"
#guard sh (addPrecRound (C "inf" "0") (C "2" "-0") 10 10 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sh (addPrecRound (C "inf" "0") (C "nan" "-0") 10 10 .Floor .Floor)
  == "NaN -0.0 eq eq"
#guard sh (addPrecRound (C "-inf" "-1") (C "-inf" "1") 10 10 .Floor .Floor)
  == "-Infinity -0.0 eq eq"
#guard sh (addPrecRound (C "1" "-0") (C "inf" "nan") 10 10 .Nearest .Nearest)
  == "Infinity NaN eq eq"
#guard sh (addPrecRound (C "1" "-1") (C "nan" "inf") 10 10 .Nearest .Nearest)
  == "NaN Infinity eq eq"
#guard sh (addPrecRound (C "inf" "-0") (C "1" "2") 10 10 .Nearest .Nearest)
  == "Infinity 2.0 eq eq"
#guard sh (addPrecRound (C "nan" "-0") (C "1" "-inf") 10 10 .Nearest .Nearest)
  == "NaN -Infinity eq eq"
#guard sh (addPrecRound (C "nan" "1") (C "2" "0") 10 10 .Nearest .Nearest)
  == "NaN 1.0 eq eq"
#guard sh (addPrecRound (C "0" "nan") (C "-inf" "0") 10 10 .Floor .Floor)
  == "-Infinity NaN eq eq"
#guard sh (addPrecRound (C "1" "inf") (C "-0" "-inf") 10 10 .Floor .Floor)
  == "1.0 NaN eq eq"
#guard sh (addPrecRound (C "-1" "-0") (C "-inf" "nan") 10 10 .Floor .Floor)
  == "-Infinity NaN eq eq"
#guard sh (addPrecRound (C "0" "-1") (C "1" "-inf") 10 10 .Nearest .Nearest)
  == "1.0 -Infinity eq eq"
#guard sh (addPrecRound (C "-inf" "nan") (C "-1" "-inf") 10 10 .Nearest .Nearest)
  == "-Infinity NaN eq eq"
#guard sh (addPrecRound (C "nan" "nan") (C "-inf" "inf") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (addPrecRound (C "0" "nan") (C "2" "-1") 10 10 .Floor .Floor)
  == "2.0 NaN eq eq"
#guard sh (addPrecRound (C "inf" "0") (C "-1" "nan") 10 10 .Floor .Floor)
  == "Infinity NaN eq eq"

/-! ## Differences -/

#guard sh (subPrecRound (C "0" "-inf") (C "-0" "-0") 10 10 .Nearest .Nearest)
  == "0.0 -Infinity eq eq"
#guard sh (subPrecRound (C "-0" "-1") (C "-0" "-1") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (subPrecRound (C "-0" "2") (C "-0" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 Infinity eq eq"
#guard sh (subPrecRound (C "-0" "nan") (C "0" "1") 10 10 .Nearest .Nearest)
  == "-0.0 NaN eq eq"
#guard sh (subPrecRound (C "1" "-0") (C "1" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 Infinity eq eq"
#guard sh (subPrecRound (C "nan" "0") (C "-1" "0") 10 10 .Nearest .Nearest)
  == "NaN 0.0 eq eq"
#guard sh (subPrecRound (C "0" "1") (C "-0" "0") 10 10 .Floor .Floor)
  == "0.0 1.0 eq eq"
#guard sh (subPrecRound (C "1" "2") (C "1" "-0") 10 10 .Floor .Floor)
  == "-0.0 2.0 eq eq"
#guard sh (subPrecRound (C "1" "2") (C "1" "1") 10 10 .Floor .Floor)
  == "-0.0 1.0 eq eq"
#guard sh (subPrecRound (C "inf" "1") (C "1" "1") 10 10 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sh (subPrecRound (C "inf" "-1") (C "1" "-1") 10 10 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sh (subPrecRound (C "-inf" "2") (C "1" "2") 10 10 .Floor .Floor)
  == "-Infinity -0.0 eq eq"
#guard sh (subPrecRound (C "0" "0") (C "2" "nan") 10 10 .Nearest .Nearest)
  == "-2.0 NaN eq eq"
#guard sh (subPrecRound (C "0" "-0") (C "-0" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 Infinity eq eq"
#guard sh (subPrecRound (C "1" "-inf") (C "-inf" "1") 10 10 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sh (subPrecRound (C "-1" "inf") (C "0" "1") 10 10 .Nearest .Nearest)
  == "-1.0 Infinity eq eq"
#guard sh (subPrecRound (C "-1" "inf") (C "0" "nan") 10 10 .Nearest .Nearest)
  == "-1.0 NaN eq eq"
#guard sh (subPrecRound (C "2" "2") (C "-1" "nan") 10 10 .Nearest .Nearest)
  == "3.0 NaN eq eq"
#guard sh (subPrecRound (C "2" "inf") (C "1" "-inf") 10 10 .Nearest .Nearest)
  == "1.0 Infinity eq eq"
#guard sh (subPrecRound (C "-inf" "-inf") (C "2" "-1") 10 10 .Floor .Floor)
  == "-Infinity -Infinity eq eq"
#guard sh (subPrecRound (C "inf" "-inf") (C "2" "0") 10 10 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sh (subPrecRound (C "-inf" "1") (C "nan" "1") 10 10 .Nearest .Nearest)
  == "NaN 0.0 eq eq"
#guard sh (subPrecRound (C "-inf" "2") (C "-1" "-1") 10 10 .Nearest .Nearest)
  == "-Infinity 3.0 eq eq"
#guard sh (subPrecRound (C "-0" "1") (C "0" "-1") 10 10 .Floor .Floor)
  == "-0.0 2.0 eq eq"
#guard sh (subPrecRound (C "1" "0") (C "1" "1") 10 10 .Floor .Floor)
  == "-0.0 -1.0 eq eq"

/-! ## Products -/

#guard sh (mulPrecRound (C "0" "0") (C "2" "1") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "0" "-1") (C "0" "0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "-0" "1") (C "0" "-0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "-0" "-1") (C "-0" "0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "1" "0") (C "-0" "0") 10 10 .Nearest .Nearest)
  == "-0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "-1" "-0") (C "0" "1") 10 10 .Nearest .Nearest)
  == "0.0 -1.0 eq eq"
#guard sh (mulPrecRound (C "-1" "2") (C "-0" "-0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulPrecRound (C "2" "-0") (C "2" "-0") 10 10 .Nearest .Nearest)
  == "4.0 -0.0 eq eq"
#guard sh (mulPrecRound (C "0" "0") (C "-0" "-1") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (mulPrecRound (C "0" "-0") (C "-0" "-0") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (mulPrecRound (C "0" "1") (C "-1" "-0") 10 10 .Floor .Floor)
  == "-0.0 -1.0 eq eq"
#guard sh (mulPrecRound (C "2" "-1") (C "0" "0") 10 10 .Floor .Floor)
  == "0.0 -0.0 eq eq"
#guard sh (mulPrecRound (C "0" "0") (C "-inf" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (mulPrecRound (C "-inf" "0") (C "1" "inf") 10 10 .Nearest .Nearest)
  == "NaN -Infinity eq eq"
#guard sh (mulPrecRound (C "-1" "2") (C "2" "-inf") 10 10 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sh (mulPrecRound (C "-1" "inf") (C "-inf" "nan") 10 10 .Floor .Floor)
  == "NaN -Infinity eq eq"
#guard sh (mulPrecRound (C "-1" "-inf") (C "-inf" "-0") 10 10 .Floor .Floor)
  == "NaN Infinity eq eq"
#guard sh (mulPrecRound (C "inf" "1") (C "1" "-1") 10 10 .Floor .Floor)
  == "Infinity -Infinity eq eq"
#guard sh (mulPrecRound (C "inf" "-inf") (C "0" "nan") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (mulPrecRound (C "nan" "2") (C "-0" "1") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (mulPrecRound (C "1" "0") (C "nan" "-0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (mulPrecRound (C "-0" "-inf") (C "1" "-inf") 10 10 .Floor .Floor)
  == "-Infinity NaN eq eq"
#guard sh (mulPrecRound (C "-0" "nan") (C "1" "-inf") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (mulPrecRound (C "1" "-inf") (C "2" "0") 10 10 .Floor .Floor)
  == "NaN -Infinity eq eq"
#guard sh (mulPrecRound (C "-1" "1") (C "nan" "-inf") 10 10 .Floor .Floor)
  == "Infinity Infinity eq eq"

/-! ## Squares -/

#guard sh (sqrPrecRound (C "0" "0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (sqrPrecRound (C "0" "-0") 10 10 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "0" "-1") 10 10 .Nearest .Nearest)
  == "-1.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "1" "-0") 10 10 .Nearest .Nearest)
  == "1.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "-1" "1") 10 10 .Nearest .Nearest)
  == "0.0 -2.0 eq eq"
#guard sh (sqrPrecRound (C "2" "2") 10 10 .Nearest .Nearest)
  == "0.0 8.0 eq eq"
#guard sh (sqrPrecRound (C "0" "-0") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "0" "2") 10 10 .Floor .Floor)
  == "-4.0 0.0 eq eq"
#guard sh (sqrPrecRound (C "-0" "2") 10 10 .Floor .Floor)
  == "-4.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "-1" "-1") 10 10 .Floor .Floor)
  == "-0.0 2.0 eq eq"
#guard sh (sqrPrecRound (C "2" "0") 10 10 .Floor .Floor)
  == "4.0 0.0 eq eq"
#guard sh (sqrPrecRound (C "2" "2") 10 10 .Floor .Floor)
  == "-0.0 8.0 eq eq"
#guard sh (sqrPrecRound (C "0" "-inf") 10 10 .Nearest .Nearest)
  == "-Infinity NaN eq eq"
#guard sh (sqrPrecRound (C "-0" "nan") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (sqrPrecRound (C "-inf" "0") 10 10 .Nearest .Nearest)
  == "Infinity NaN eq eq"
#guard sh (sqrPrecRound (C "1" "-inf") 10 10 .Floor .Floor)
  == "-Infinity -Infinity eq eq"
#guard sh (sqrPrecRound (C "-1" "inf") 10 10 .Floor .Floor)
  == "-Infinity -Infinity eq eq"
#guard sh (sqrPrecRound (C "2" "nan") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (sqrPrecRound (C "inf" "-1") 10 10 .Floor .Floor)
  == "Infinity -Infinity eq eq"
#guard sh (sqrPrecRound (C "nan" "0") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (sqrPrecRound (C "-1" "-inf") 10 10 .Nearest .Nearest)
  == "-Infinity Infinity eq eq"
#guard sh (sqrPrecRound (C "-inf" "1") 10 10 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sh (sqrPrecRound (C "nan" "-inf") 10 10 .Nearest .Nearest)
  == "-Infinity NaN eq eq"
#guard sh (sqrPrecRound (C "-1" "0") 10 10 .Floor .Floor)
  == "1.0 -0.0 eq eq"
#guard sh (sqrPrecRound (C "-inf" "-inf") 10 10 .Floor .Floor)
  == "NaN Infinity eq eq"

/-! ## Quotients -/

#guard sh (divPrecRound (C "-0" "0") (C "0" "inf") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (divPrecRound (C "1" "-0") (C "-inf" "nan") 10 10 .Nearest .Nearest)
  == "-0.0 0.0 eq eq"
#guard sh (divPrecRound (C "-1" "-1") (C "0" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sh (divPrecRound (C "2" "2") (C "inf" "2") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (divPrecRound (C "0" "-0") (C "-inf" "0") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (divPrecRound (C "0" "1") (C "-1" "-0") 10 10 .Floor .Floor)
  == "-0.0 -1.0 eq eq"
#guard sh (divPrecRound (C "-0" "0") (C "2" "2") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (divPrecRound (C "1" "-1") (C "inf" "nan") 10 10 .Floor .Floor)
  == "0.0 -0.0 eq eq"
#guard sh (divPrecRound (C "-1" "0") (C "-1" "-0") 10 10 .Floor .Floor)
  == "1.0 -0.0 eq eq"
#guard sh (divPrecRound (C "-1" "0") (C "inf" "2") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (divPrecRound (C "-1" "-0") (C "2" "-0") 10 10 .Floor .Floor)
  == "-0.5 -0.0 eq eq"
#guard sh (divPrecRound (C "2" "-0") (C "nan" "-inf") 10 10 .Floor .Floor)
  == "0.0 0.0 eq eq"
#guard sh (divPrecRound (C "0" "-inf") (C "inf" "-0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "-0" "nan") (C "2" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "2" "2") (C "-0" "inf") 10 10 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sh (divPrecRound (C "inf" "nan") (C "inf" "0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "-inf" "inf") (C "-1" "0") 10 10 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sh (divPrecRound (C "nan" "0") (C "-inf" "-0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "0" "-0") (C "nan" "inf") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (divPrecRound (C "-0" "nan") (C "1" "2") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "1" "nan") (C "2" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "2" "inf") (C "nan" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divPrecRound (C "0" "-inf") (C "2" "2") 10 10 .Floor .Floor)
  == "-Infinity -Infinity eq eq"
#guard sh (divPrecRound (C "1" "nan") (C "0" "-0") 10 10 .Floor .Floor)
  == "Infinity NaN eq eq"
#guard sh (divPrecRound (C "-1" "2") (C "-inf" "inf") 10 10 .Floor .Floor)
  == "0.0 -0.0 eq eq"
