/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.GaussianRat
import Azurite.AzComplexFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for the operations of `AzComplexFloat` with Gaussian rationals

As in `Tests/Arith.lean`, a sample of cases that all agree with Malachite's `ComplexFloat`
(2026-12-25); at 10 bits, the strings hold the two parts and the two comparisons.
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

#guard sh (addGaussianRatPrecRound (C "0" "nan") (Q "-i") 10 10 .Nearest .Nearest)
  == "0.0 NaN eq eq"
#guard sh (addGaussianRatPrecRound (C "-0" "-inf") (Q "0") 10 10 .Nearest .Nearest)
  == "-0.0 -Infinity eq eq"
#guard sh (addGaussianRatPrecRound (C "1" "-0") (Q "1") 10 10 .Nearest .Nearest)
  == "2.0 -0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "0") (Q "3") 10 10 .Nearest .Nearest)
  == "Infinity 0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "-0") (Q "-1") 10 10 .Nearest .Nearest)
  == "Infinity -0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "1") (Q "-i") 10 10 .Nearest .Nearest)
  == "Infinity 0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "-1" "2") (Q "1") 10 10 .Floor .Floor)
  == "-0.0 2.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "-0") (Q "0") 10 10 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "2" "-inf") (Q "-1/2") 10 10 .Nearest .Nearest)
  == "1.5 -Infinity eq eq"
#guard sh (addGaussianRatPrecRound (C "-inf" "-1") (Q "-1") 10 10 .Nearest .Nearest)
  == "-Infinity -1.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "0" "nan") (Q "1") 10 10 .Floor .Floor)
  == "1.0 NaN eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "2") (Q "-1/2") 10 10 .Floor .Floor)
  == "Infinity 2.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "inf" "nan") (Q "1-i") 10 10 .Floor .Floor)
  == "Infinity NaN eq eq"
#guard sh (addGaussianRatPrecRound (C "-0" "0") (Q "1") 10 10 .Nearest .Nearest)
  == "1.0 0.0 eq eq"
#guard sh (addGaussianRatPrecRound (C "-0" "inf") (Q "-1/2") 10 10 .Nearest .Nearest)
  == "-0.5 Infinity eq eq"
#guard sh (addGaussianRatPrecRound (C "2" "-inf") (Q "1-i") 10 10 .Floor .Floor)
  == "3.0 -Infinity eq eq"
#guard sh (addGaussianRatPrecRound (C "nan" "1") (Q "5i/7") 10 10 .Floor .Floor)
  == "NaN 1.713 eq lt"

/-! ## Differences -/

#guard sh (subGaussianRatPrecRound (C "0" "1") (Q "0") 10 10 .Nearest .Nearest)
  == "0.0 1.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "-1" "0") (Q "-1/2") 10 10 .Nearest .Nearest)
  == "-0.5 0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "-1" "1") (Q "i") 10 10 .Nearest .Nearest)
  == "-1.0 0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "-inf" "1") (Q "i") 10 10 .Nearest .Nearest)
  == "-Infinity 0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "0" "-0") (Q "-1/2") 10 10 .Floor .Floor)
  == "0.5 -0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "-0" "-inf") (Q "5i/7") 10 10 .Floor .Floor)
  == "-0.0 -Infinity eq eq"
#guard sh (subGaussianRatPrecRound (C "1" "inf") (Q "1+i") 10 10 .Floor .Floor)
  == "-0.0 Infinity eq eq"
#guard sh (subGaussianRatPrecRound (C "nan" "-0") (Q "0") 10 10 .Floor .Floor)
  == "NaN -0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "-0" "-inf") (Q "-1/2") 10 10 .Nearest .Nearest)
  == "0.5 -Infinity eq eq"
#guard sh (subGaussianRatPrecRound (C "2" "inf") (Q "1+i") 10 10 .Nearest .Nearest)
  == "1.0 Infinity eq eq"
#guard sh (subGaussianRatPrecRound (C "nan" "2") (Q "3") 10 10 .Nearest .Nearest)
  == "NaN 2.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "nan" "nan") (Q "5i/7") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (subGaussianRatPrecRound (C "inf" "-0") (Q "1-i") 10 10 .Floor .Floor)
  == "Infinity 1.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "0" "inf") (Q "-2/3+i/3") 10 10 .Nearest .Nearest)
  == "0.667 Infinity gt eq"
#guard sh (subGaussianRatPrecRound (C "nan" "-0") (Q "0") 10 10 .Nearest .Nearest)
  == "NaN -0.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "1" "2") (Q "-i") 10 10 .Floor .Floor)
  == "1.0 3.0 eq eq"
#guard sh (subGaussianRatPrecRound (C "inf" "2") (Q "3") 10 10 .Floor .Floor)
  == "Infinity 2.0 eq eq"

/-! ## Products -/

#guard sh (mulGaussianRatPrecRound (C "-0" "0") (Q "1-i") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-0" "-0") (Q "1-i") 10 10 .Nearest .Nearest)
  == "-0.0 0.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-0" "-0") (Q "-2/3+i/3") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-0" "-1") (Q "5i/7") 10 10 .Nearest .Nearest)
  == "0.714 -0.0 lt eq"
#guard sh (mulGaussianRatPrecRound (C "1" "-0") (Q "-i") 10 10 .Nearest .Nearest)
  == "0.0 -1.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "0" "2") (Q "-1") 10 10 .Floor .Floor)
  == "-0.0 -2.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-1" "0") (Q "i") 10 10 .Floor .Floor)
  == "-0.0 -1.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "2" "-0") (Q "1") 10 10 .Floor .Floor)
  == "2.0 -0.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-0" "nan") (Q "0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "2" "inf") (Q "1/3-2i/3") 10 10 .Nearest .Nearest)
  == "Infinity Infinity eq eq"
#guard sh (mulGaussianRatPrecRound (C "nan" "0") (Q "-1/2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "nan" "-inf") (Q "0") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "nan" "1") (Q "i") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "-1" "0") (Q "i") 10 10 .Nearest .Nearest)
  == "-0.0 -1.0 eq eq"
#guard sh (mulGaussianRatPrecRound (C "-inf" "1") (Q "1") 10 10 .Nearest .Nearest)
  == "-Infinity NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "0" "nan") (Q "-1/2") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (mulGaussianRatPrecRound (C "-0" "inf") (Q "-1") 10 10 .Floor .Floor)
  == "NaN -Infinity eq eq"

/-! ## Quotients -/

#guard sh (divGaussianRatPrecRound (C "1" "0") (Q "i") 10 10 .Nearest .Nearest)
  == "0.0 -1.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "2" "2") (Q "1+i") 10 10 .Nearest .Nearest)
  == "2.0 0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "0" "0") (Q "1/3-2i/3") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "0" "-0") (Q "5i/7") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "1" "0") (Q "-1/2") 10 10 .Floor .Floor)
  == "-2.0 -0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "1" "-1") (Q "1-i") 10 10 .Floor .Floor)
  == "1.0 -0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "-1" "0") (Q "1") 10 10 .Floor .Floor)
  == "-1.0 0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "2" "0") (Q "-i") 10 10 .Floor .Floor)
  == "-0.0 2.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "-1" "inf") (Q "-2/3+i/3") 10 10 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sh (divGaussianRatPrecRound (C "2" "inf") (Q "1-i") 10 10 .Nearest .Nearest)
  == "-Infinity Infinity eq eq"
#guard sh (divGaussianRatPrecRound (C "nan" "-1") (Q "1+i") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (divGaussianRatPrecRound (C "0" "-inf") (Q "i") 10 10 .Floor .Floor)
  == "-Infinity NaN eq eq"
#guard sh (divGaussianRatPrecRound (C "nan" "-inf") (Q "3") 10 10 .Floor .Floor)
  == "NaN -Infinity eq eq"
#guard sh (divGaussianRatPrecRound (C "-1" "-inf") (Q "-2/3+i/3") 10 10 .Nearest .Nearest)
  == "-Infinity Infinity eq eq"
#guard sh (divGaussianRatPrecRound (C "0" "0") (Q "-1") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "-1" "1") (Q "-1/2") 10 10 .Floor .Floor)
  == "2.0 -2.0 eq eq"
#guard sh (divGaussianRatPrecRound (C "inf" "-1") (Q "0") 10 10 .Floor .Floor)
  == "Infinity -Infinity eq eq"

/-! ## Quotients of a Gaussian rational -/

#guard sh (gaussianRatDivPrecRound (Q "-2/3+i/3") (C "-0" "-inf") 10 10 .Nearest .Nearest)
  == "-0.0 -0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "-1") (C "-1" "-inf") 10 10 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "i") (C "inf" "-1") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "-1/2") (C "-inf" "0") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "5i/7") (C "0" "-inf") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "5i/7") (C "-0" "1") 10 10 .Floor .Floor)
  == "0.714 -0.0 lt eq"
#guard sh (gaussianRatDivPrecRound (Q "5i/7") (C "-0" "2") 10 10 .Floor .Floor)
  == "0.357 -0.0 lt eq"
#guard sh (gaussianRatDivPrecRound (Q "5i/7") (C "-inf" "nan") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "-1/2") (C "-inf" "nan") 10 10 .Nearest .Nearest)
  == "0.0 0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "5i/7") (C "-0" "inf") 10 10 .Floor .Floor)
  == "0.0 -0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "-1/2") (C "1" "-inf") 10 10 .Floor .Floor)
  == "-0.0 -0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "1/3-2i/3") (C "-inf" "2") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "0") (C "nan" "2") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (gaussianRatDivPrecRound (Q "-1/2") (C "-0" "1") 10 10 .Nearest .Nearest)
  == "0.0 0.5 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "1/3-2i/3") (C "nan" "2") 10 10 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sh (gaussianRatDivPrecRound (Q "1") (C "2" "2") 10 10 .Floor .Floor)
  == "0.25 -0.25 eq eq"
#guard sh (gaussianRatDivPrecRound (Q "1-i") (C "-inf" "-inf") 10 10 .Floor .Floor)
  == "-0.0 0.0 eq eq"

/-! ## Fused multiply-add -/

#guard sh (addMulGaussianRatPrecRound (C "-1" "-0") (C "0" "0") (Q "3") 10 10 .Nearest .Nearest)
  == "-1.0 0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-0" "1") (C "1" "1") (Q "1+i") 10 10 .Nearest .Nearest)
  == "0.0 3.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "inf" "0") (C "-1" "-0") (Q "1") 10 10 .Nearest .Nearest)
  == "Infinity 0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "inf" "0") (C "0" "1") (Q "i") 10 10 .Floor .Floor)
  == "Infinity 0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-0" "nan") (C "-0" "-0") (Q "1+i") 10 10 .Floor .Floor)
  == "-0.0 NaN eq eq"
#guard sh (addMulGaussianRatPrecRound (C "0" "0") (C "-0" "-0") (Q "-2/3+i/3") 10 10 .Floor .Floor)
  == "0.0 -0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-1" "-0") (C "-0" "-1") (Q "0") 10 10 .Floor .Floor)
  == "-1.0 -0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-1" "-0") (C "1" "0") (Q "3") 10 10 .Floor .Floor)
  == "2.0 -0.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-1" "-inf") (C "0" "1") (Q "0") 10 10 .Floor .Floor)
  == "-1.0 -Infinity eq eq"
#guard sh (addMulGaussianRatPrecRound (C "1" "2") (C "0" "-inf") (Q "1-i") 10 10 .Floor .Floor)
  == "-Infinity -Infinity eq eq"
#guard sh (addMulGaussianRatPrecRound (C "inf" "inf") (C "-0" "1") (Q "0") 10 10 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-inf" "1") (C "1" "-inf") (Q "-1/2") 10 10 .Floor .Floor)
  == "NaN Infinity eq eq"
#guard sh (addMulGaussianRatPrecRound (C "nan" "2") (C "nan" "-0") (Q "-i") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-0" "1") (C "0" "1") (Q "1+i") 10 10 .Nearest .Nearest)
  == "-1.0 2.0 eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-0" "nan") (C "2" "inf") (Q "1-i") 10 10 .Nearest .Nearest)
  == "Infinity NaN eq eq"
#guard sh (addMulGaussianRatPrecRound (C "-1" "-inf") (C "2" "-1") (Q "-2/3+i/3") 10 10 .Floor .Floor)
  == "-2.0 -Infinity eq eq"
#guard sh (addMulGaussianRatPrecRound (C "inf" "0") (C "nan" "-0") (Q "3") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"

/-! ## Fused multiply-subtract -/

#guard sh (subMulGaussianRatPrecRound (C "-0" "1") (C "-0" "2") (Q "-1") 10 10 .Nearest .Nearest)
  == "0.0 3.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "2" "-1") (C "1" "0") (Q "1-i") 10 10 .Nearest .Nearest)
  == "1.0 0.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "0" "0") (C "1" "-0") (Q "-1") 10 10 .Nearest .Nearest)
  == "1.0 0.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "-0" "1") (C "1" "-1") (Q "-2/3+i/3") 10 10 .Nearest .Nearest)
  == "0.3335 0.0 gt eq"
#guard sh (subMulGaussianRatPrecRound (C "2" "-1") (C "2" "1") (Q "1-i") 10 10 .Nearest .Nearest)
  == "-1.0 0.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "-1" "-0") (C "0" "-0") (Q "-2/3+i/3") 10 10 .Floor .Floor)
  == "-1.0 -0.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "inf" "0") (C "-0" "-0") (Q "1+i") 10 10 .Floor .Floor)
  == "Infinity 0.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "0" "0") (C "1" "-0") (Q "-i") 10 10 .Floor .Floor)
  == "-0.0 1.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "-inf" "1") (C "0" "inf") (Q "0") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (subMulGaussianRatPrecRound (C "inf" "inf") (C "1" "nan") (Q "3") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (subMulGaussianRatPrecRound (C "nan" "2") (C "-1" "0") (Q "1/3-2i/3") 10 10 .Floor .Floor)
  == "NaN 1.332 eq lt"
#guard sh (subMulGaussianRatPrecRound (C "inf" "inf") (C "-1" "-1") (Q "1/3-2i/3") 10 10 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sh (subMulGaussianRatPrecRound (C "nan" "2") (C "nan" "2") (Q "1") 10 10 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sh (subMulGaussianRatPrecRound (C "inf" "inf") (C "2" "2") (Q "-i") 10 10 .Nearest .Nearest)
  == "Infinity Infinity eq eq"
#guard sh (subMulGaussianRatPrecRound (C "1" "2") (C "-0" "-0") (Q "1-i") 10 10 .Floor .Floor)
  == "1.0 2.0 eq eq"
#guard sh (subMulGaussianRatPrecRound (C "2" "-1") (C "1" "inf") (Q "-1/2") 10 10 .Floor .Floor)
  == "NaN Infinity eq eq"
#guard sh (subMulGaussianRatPrecRound (C "inf" "inf") (C "-1" "-inf") (Q "1+i") 10 10 .Floor .Floor)
  == "NaN Infinity eq eq"

/-! ## Conversions, comparisons and real functions -/

#guard (ofAzGaussianInt (Q "1000-48i").num).toAzGaussianRat? == some (Q "1000-48i")
#guard (ofAzGaussianInt (Q "1000-48i").num).re.precision? == some 7
#guard sh (ofAzGaussianIntRound (Q "12-13i").num 10 3 .Nearest .Floor) == "12.0 -14.0 eq lt"
#guard sh (ofAzGaussianRatRound (Q "1/4-3i/2") 10 10 .Nearest .Nearest) == "0.25 -1.5 eq eq"
#guard (ofAzGaussianRat? (Q "1/3")).isNone
#guard (ofAzGaussianRat? (Q "1/4-3i/2")).bind toAzGaussianRat? == some (Q "1/4-3i/2")
#guard toAzGaussianRat? (C "-0" "2") == some (Q "2i")
#guard (toAzGaussianRat? (C "1" "inf")).isNone
#guard eqGaussianRat (C "-0" "2") (Q "2i")
#guard !eqGaussianRat (C "nan" "2") (Q "2i")
#guard partialCompareAbsGaussianRat (C "1" "-1") (Q "-1+i") == some .eq
#guard partialCompareAbsGaussianRat (C "nan" "-inf") (Q "3") == some .gt
#guard partialCompareAbsGaussianRat (C "nan" "1") (Q "3") == none
#guard eqAbsGaussianRat (C "2" "-0") (Q "6/5-8i/5")
#guard toString (absGaussianRatPrecRound (Q "3/5+4i/5") 10 .Nearest).1 == "1.0"
#guard toString (argGaussianRatPrecRound (Q "0") 10 .Nearest).1 == "0.0"
#guard
  let r := polarFormGaussianRatPrecRound (Q "-3") 10 53 .Nearest .Nearest
  (toString r.1, toString r.2.1, r.2.2.1, r.2.2.2) == ("3.0", "3.141592653589793", .eq, .lt)

/-! ## Operators -/

#guard toString (C "1" "2" + Q "1/2") == "2.0+2.0i"
#guard toString (C "1" "2" - Q "i") == "1.0+1.0i"
#guard toString (C "1" "2" * Q "i") == "-2.0+1.0i"
#guard toString (C "1" "2" / Q "i") == "2.0-1.0i"
#guard toString (Q "4i" / C "1" "1") == "2.0+2.0i"
