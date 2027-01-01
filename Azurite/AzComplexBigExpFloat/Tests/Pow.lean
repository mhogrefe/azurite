/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Pow
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `z ^ w` on `AzComplexBigExpFloat`

The entry functions, the powers of the zero without a sign, and Gaussian integers.  The finite powers have their own tests
(`Tests/PowComplex.lean`, `Tests/PowReal.lean`), and the special values are in `AzComplexFloat/Tests/Pow.lean`.
-/

open Azurite

private def c (a b : Int) : AzComplexBigExpFloat := ⟨.ofAzInt (AzInt.ofInt a), .ofAzInt (AzInt.ofInt b)⟩
private def g (a b : Int) : AzGaussianInt := ⟨AzInt.ofInt a, AzInt.ofInt b⟩
private def out (r : AzComplexBigExpFloat.Rounded) : String := s!"{r.1.re} {r.1.im}"

#guard out ((c 0 0).powPrecRound (c 2 1) 9 9 .Nearest .Nearest) == "0.0 0.0"
#guard out ((c 0 0).powPrecRound (c (-1) 0) 9 9 .Nearest .Nearest) == "NaN NaN"
#guard out ((c 0 0).powPrecRound (c (-2) 1) 9 9 .Nearest .Nearest) == "NaN NaN"
#guard out ((c 0 0).powPrecRound (c 0 1) 9 9 .Nearest .Nearest) == "NaN NaN"
#guard out ((c 0 0).powPrecRound (c 0 0) 9 9 .Nearest .Nearest) == "1.0 0.0"
#guard out ((c 0 1).powPrecRound (c 0 1) 53 53 .Nearest .Nearest) == "0.2078795763507619 0.0"
#guard out ((c 3 4).powPrecRound (c 1 2) 0 9 .Nearest .Nearest) == "NaN NaN"
#guard out ((c 2 1).powGaussianIntPrecRound (g 3 0) 9 9 .Nearest .Nearest) == "2.0 11.0"
#guard out (AzComplexBigExpFloat.gaussianIntPowPrecRound (g 2 1) (c 3 0) 9 9 .Nearest .Nearest) == "2.0 11.0"
#guard out (AzComplexBigExpFloat.gaussianIntPowGaussianIntPrecRound (g 1 1) (g (-4) 0) 9 9 .Nearest .Nearest)
  == "-0.25 0.0"
#guard AzComplexBigExpFloat.gaussianIntPowGaussianIntPrecRound (g 3 (-2)) (g 1 5) 60 60 .Floor .Ceiling
  == (c 3 (-2)).powPrecRound (c 1 5) 60 60 .Floor .Ceiling
