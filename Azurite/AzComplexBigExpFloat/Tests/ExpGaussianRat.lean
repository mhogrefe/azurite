/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.ExpGaussianRat
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.ToString
import Azurite.AzGaussianRat.Parts
import Azurite.AzRat.Parse
import Azurite.AzComplexBigExpFloat.Exp
import Azurite.AzComplexBigExpFloat.GaussianRat

/-!
# Tests for `e^w` and `e^w − 1` for Gaussian rationals `w`

Float inputs are decimal spellings rounded to nearest at 53 bits.  The expected values were computed
independently, at 400 bits.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def X (s : String) : AzBigExpFloat := (AzBigExpFloat.ofDecimalString s 53).get!
private def C (a b : String) : AzComplexBigExpFloat := ⟨X a, X b⟩
private def Q (a b : String) : AzGaussianRat := .ofParts (AzRat.parse a).get! (AzRat.parse b).get!
private def D (r : Rounded) : String × String × Ordering × Ordering :=
  (toString r.1.re, toString r.1.im, r.2.1, r.2.2)
private def N (f : Nat → Nat → RoundingMode → RoundingMode → Rounded) := D (f 53 53 .Nearest .Nearest)
private def P2 (e : Int) : AzBigExpFloat := .powerOf2 (AzInt.ofInt e)

/-! ## Values -/

#guard N (expM1GaussianRatPrecRound (Q "1/3" "-2/7"))
  == ("0.33903510838011164", "-0.39334338634345756", .lt, .gt)
#guard N (expGaussianRatPrecRound (Q "1/3" "-2/7"))
  == ("1.3390351083801117", "-0.39334338634345756", .gt, .gt)
#guard N (expM1GaussianRatPrecRound (Q "0" "5/6"))
  == ("-0.32758775591694334", "0.7401768531960371", .lt, .gt)
#guard N (expGaussianRatPrecRound (Q "0" "5/6"))
  == ("0.6724122440830567", "0.7401768531960371", .lt, .gt)
#guard N (expM1GaussianRatPrecRound (Q "-12345/1001" "22/1001"))
  == ("-0.9999955956103597", "9.681536116859858e-8", .gt, .lt)
#guard N (expGaussianRatPrecRound (Q "-12345/1001" "22/1001"))
  == ("4.404389640284917e-6", "9.681536116859858e-8", .gt, .lt)
#guard N (expM1GaussianRatPrecRound (Q "1/3" "0"))
  == ("0.3956124250860895", "0.0", .lt, .eq)
#guard N (expGaussianRatPrecRound (Q "1/3" "0"))
  == ("1.3956124250860895", "0.0", .lt, .eq)
#guard N (expGaussianRatPrecRound (Q "-500" "1/3"))
  == ("6.732417965100271e-218", "2.3311236172047346e-218", .lt, .lt)
#guard N (expM1GaussianRatPrecRound (Q "1/1000" "-1/500"))
  == ("0.000998498166375342", "-0.00200199966566635", .gt, .lt)
#guard N (expGaussianRatPrecRound (Q "1/1000" "-1/500"))
  == ("1.0009984981663753", "-0.00200199966566635", .lt, .lt)

/-! ## Agreement with the functions of a float at dyadic arguments -/

private def agree (a b : String) : Bool :=
  let z := C a b
  let w := (toAzGaussianRat? z).get!
  N (expGaussianRatPrecRound w) == N (expPrecRound z)
    && N (expM1GaussianRatPrecRound w) == N (expM1PrecRound z)
    && D (expM1GaussianRatPrecRound w 20 90 .Floor .Ceiling) == D (expM1PrecRound z 20 90 .Floor .Ceiling)

#guard agree "1.1" "2.3"
#guard agree "0.02" "0.2"
#guard agree "-40" "1e-30"
#guard agree "5e-61" "1e-30"
#guard agree "1e-300" "-3"
#guard agree "0" "1e-100"
#guard agree "-1e30" "2"
#guard agree "0" "0"

/-! ## Far left -/

#guard (D (expM1GaussianRatPrecRound (Q "-1501/3" "2") 53 53 .Floor .Nearest)).1 == "-1.0000000000000002"
#guard (D (expM1GaussianRatPrecRound (Q "-1501/3" "1") 53 53 .Ceiling .Nearest)).1 == "-0.9999999999999999"
#guard (D (expGaussianRatPrecRound (Q "1" "1") 0 53 .Floor .Nearest)) == ("NaN", "NaN", .eq, .eq)
