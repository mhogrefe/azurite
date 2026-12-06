/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Misc
import Azurite.AzFloat.Conversion

/-! Tests of the constants and the remaining arithmetic on `AzFloat`, mainly the signs of exact
zeros (Malachite's special cases). -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

private def Q (n : Int) : AzRat := AzRat.ofAzInts (AzInt.ofInt n) 1

private def S (r : AzFloat × Ordering) : String := toString r.1

private def nz : AzFloat := zero false

-- Constants.
#guard S (piPrecRound 10 .Nearest) == "3.14"
#guard (piPrecRound 10 .Floor).2 == .lt
#guard S (ePrecRound 10 .Nearest) == "2.72" -- 87/32
#guard S (sqrt2PrecRound 10 .Nearest) == "1.414"
#guard S (ln2PrecRound 10 .Nearest) == "0.693"

-- A float plus or minus a rational.
#guard S (addRatPrecRound nz (Q 0) 10 .Nearest) == "-0.0"
#guard S (addRatPrecRound 0 (Q 0) 10 .Floor) == "0.0"
#guard S (addRatPrecRound (F "1") (Q (-1)) 10 .Nearest) == "0.0"
#guard S (addRatPrecRound (F "1") (Q (-1)) 10 .Floor) == "-0.0"
#guard S (subRatPrecRound nz (Q 0) 10 .Nearest) == "-0.0"
#guard S (subRatPrecRound (F "2") (Q 2) 10 .Floor) == "-0.0"
#guard S (ratSubPrecRound (Q 0) 0 10 .Nearest) == "-0.0"
#guard S (ratSubPrecRound (Q 0) nz 10 .Nearest) == "0.0"
#guard S (ratSubPrecRound (Q 3) (F "3") 10 .Nearest) == "0.0"

-- Products and quotients with rationals.
#guard S (mulRatPrecRound nz (Q 2) 10 .Nearest) == "-0.0"
#guard S (mulRatPrecRound 0 (Q (-2)) 10 .Nearest) == "-0.0"
#guard S (mulRatPrecRound nz (Q (-2)) 10 .Nearest) == "0.0"
#guard S (mulRatPrecRound nz (Q 0) 10 .Nearest) == "-0.0"
#guard S (divRatPrecRound nz (Q 2) 10 .Nearest) == "-0.0"
#guard S (divRatPrecRound (F "-1") (Q 0) 10 .Nearest) == "-Infinity"
#guard S (divRatPrecRound posInfinity (Q 0) 10 .Nearest) == "Infinity"
#guard S (divRatPrecRound negInfinity (Q 0) 10 .Nearest) == "-Infinity"
#guard S (divRatPrecRound nan (Q 0) 10 .Nearest) == "NaN"
#guard S (divRatPrecRound nz (Q 0) 10 .Nearest) == "NaN"
#guard S (ratDivPrecRound (Q 1) nz 10 .Nearest) == "-Infinity"
#guard S (ratDivPrecRound (Q 1) 0 10 .Nearest) == "Infinity"
#guard S (ratDivPrecRound (Q (-1)) nz 10 .Nearest) == "Infinity"
#guard S (ratDivPrecRound (Q 0) (F "-2") 10 .Nearest) == "-0.0"
#guard S (ratDivPrecRound (Q (-1)) posInfinity 10 .Nearest) == "-0.0"
#guard S (ratDivPrecRound (Q 1) negInfinity 10 .Nearest) == "-0.0"
#guard S (ratDivPrecRound (Q 0) nz 10 .Nearest) == "NaN"

-- Fused operations.
#guard S (addMulPrecRound nz nz (F "1") 10 .Nearest) == "-0.0"
#guard S (addMulPrecRound 0 nz (F "1") 10 .Nearest) == "0.0"
#guard S (addMulPrecRound 0 nz (F "1") 10 .Floor) == "-0.0"
#guard S (addMulPrecRound (F "1") (F "-1") (F "1") 10 .Nearest) == "0.0"
#guard S (addMulPrecRound (F "1") (F "-1") (F "1") 10 .Floor) == "-0.0"
#guard S (subMulPrecRound nz 0 (F "1") 10 .Nearest) == "-0.0"
#guard S (subMulPrecRound nz nz (F "1") 10 .Nearest) == "0.0"
#guard S (addMulRatPrecRound nz (F "3") (Q 0) 10 .Nearest) == "0.0"
#guard S (addMulRatPrecRound nz nz (Q 2) 10 .Nearest) == "-0.0"
#guard S (mulAddMulPrecRound nz (F "1") nz (F "1") 10 .Nearest) == "-0.0"
#guard S (mulAddMulPrecRound nz (F "1") 0 (F "1") 10 .Nearest) == "0.0"
#guard S (mulSubMulPrecRound nz (F "1") 0 (F "1") 10 .Nearest) == "-0.0"
#guard S (mulAddMulPrecRound (F "2") (F "3") (F "-1") (F "6") 10 .Floor) == "-0.0"
#guard S (mulAddMulRatPrecRound nz (F "1") nz (Q 1) 10 .Nearest) == "-0.0"

-- Sums and products of lists.
#guard S (sumPrecRound [] 10 .Nearest) == "0.0"
#guard S (sumPrecRound [nz, nz] 10 .Nearest) == "-0.0"
#guard S (sumPrecRound [nz, 0] 10 .Nearest) == "0.0"
#guard S (sumPrecRound [nz, 0] 10 .Floor) == "-0.0"
#guard S (sumPrecRound [F "1", F "-1"] 10 .Floor) == "-0.0"
#guard S (sumPrecRound [F "1", F "2", F "3.5"] 10 .Nearest) == "6.5"
#guard S (productPrecRound [nz, F "3"] 10 .Nearest) == "-0.0"
#guard S (productPrecRound [nz, F "-3"] 10 .Nearest) == "0.0"
#guard S (productPrecRound [F "-2", F "3", F "-4"] 10 .Nearest) == "24.0"
#guard S (productPrecRound [] 10 .Nearest) == "1.0"

-- Remainder and roundings keep the sign of `x`.
#guard S (remPrecRound (F "-5") (F "5") 10 .Nearest) == "-0.0"
#guard S (remPrecRound (F "5") (F "-5") 10 .Nearest) == "0.0"
#guard S (remPrecRound nz (F "3") 10 .Nearest) == "-0.0"
#guard S (remPrecRound (F "7") (F "3") 10 .Nearest) == "1.0"
#guard S (roundToIntegerThenPrecRound (F "-0.3") .Down 10 .Nearest) == "-0.0"
#guard S (roundToIntegerThenPrecRound (F "2.5") .Nearest 10 .Nearest) == "2.0"
#guard toString (roundToIntegerPrecRound (F "-0.3") 10 .Down).1 == "-0.0"
#guard S (setPrecRound nz 5 .Nearest) == "-0.0"
#guard S (setPrecRound (F "3.14159") 5 .Nearest) == "3.1"
#guard S (sqrtRatPrecRound (Q 0) 10 .Nearest) == "0.0"
#guard S (rsqrtRatPrecRound (Q 0) 10 .Nearest) == "Infinity"

end Azurite.AzFloat
