/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Elementary
import Azurite.AzFloat.Conversion

/-! Tests of the exponentials, logarithms and powers on `AzFloat`: values, overflow and underflow,
and Malachite's signed-zero special cases. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

/-- `2^e` at precision 1. -/
private def P (e : Int) : AzFloat := ofBig (AzBigExpFloat.powerOf2 (AzInt.ofInt e))

private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

private def S (r : AzFloat × Ordering) : String := toString r.1

private def nz : AzFloat := zero false

-- Values.
#guard D (expPrecRound (F "1") 20 .Nearest) == ("2.71828", .lt) -- 712581/2^18
#guard D (lnPrecRound (F "2") 20 .Nearest) == ("0.693147", .lt) -- 726817/2^20
#guard D (cbrtPrecRound (F "-27") 10 .Nearest) == ("-3.0", .eq)
#guard D (powPrecRound (F "2") (F "10") 20 .Nearest) == ("1024.0", .eq)
#guard D (log2PrecRound (F "8") 10 .Nearest) == ("3.0", .eq)
#guard D (recipPrecRound (F "4") 10 .Nearest) == ("0.25", .eq)

-- Overflow and underflow of `eˣ` at `x = ±2^40`.
#guard D (expPrecRound (P 40) 10 .Nearest) == ("Infinity", .gt)
#guard (expPrecRound (P 40) 10 .Down).2 == .lt
#guard (expPrecRound (P 40) 10 .Down).1.exponent?.map AzInt.toInt == some 1073741823
#guard D (expPrecRound (-P 40) 10 .Nearest) == ("0.0", .lt)
#guard D (expPrecRound (-P 40) 10 .Floor) == ("0.0", .lt)
#guard (expPrecRound (-P 40) 10 .Up).1.exponent?.map AzInt.toInt == some (-1073741823)
#guard D (expM1PrecRound (-P 40) 10 .Nearest) == ("-1.0", .lt)

-- `f(±0) = ±0`.
#guard S (expM1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (expM1PrecRound 0 10 .Nearest) == "0.0"
#guard S (lnP1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (log2P1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (log10P1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (logBaseP1PrecRound nz 3 10 .Nearest) == "-0.0"
#guard S (pow2M1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (pow10M1PrecRound nz 10 .Nearest) == "-0.0"
#guard S (powBaseM1PrecRound 3 nz 10 .Nearest) == "-0.0"
#guard S (cbrtPrecRound nz 10 .Nearest) == "-0.0"
#guard S (logBasePow2P1PrecRound nz (AzInt.ofInt 1) 10 .Nearest) == "-0.0"
#guard S (logBasePow2P1PrecRound nz (AzInt.ofInt (-1)) 10 .Nearest) == "0.0"
#guard S (logBasePow2P1PrecRound 0 (AzInt.ofInt (-1)) 10 .Nearest) == "-0.0"
#guard S (logBaseFloatP1PrecRound nz (F "2") 10 .Nearest) == "-0.0"
#guard S (logBaseFloatP1PrecRound nz (F "0.5") 10 .Nearest) == "0.0"
-- Exact zeros of `log_b` with a float base have the sign of `ln x / ln b`.
#guard S (logBaseFloatPrecRound (F "1") (F "2") 10 .Nearest) == "0.0"
#guard S (logBaseFloatPrecRound (F "1") (F "0.5") 10 .Nearest) == "-0.0"
#guard S (logBaseFloatPrecRound (F "1") 0 10 .Nearest) == "-0.0"
#guard S (logBaseFloatPrecRound (F "1") posInfinity 10 .Nearest) == "0.0"
#guard S (logBaseFloatPrecRound (F "3") 0 10 .Nearest) == "-0.0"
#guard S (logBaseFloatPrecRound (F "3") nz 10 .Nearest) == "-0.0"
#guard S (logBaseFloatPrecRound (F "0.5") 0 10 .Nearest) == "0.0"
#guard S (logBaseFloatPrecRound (F "0.5") posInfinity 10 .Nearest) == "-0.0"
#guard S (logBaseFloatPrecRound (F "3") posInfinity 10 .Nearest) == "0.0"
#guard S (logBaseFloatP1PrecRound (F "1") 0 10 .Nearest) == "-0.0"
#guard S (logBaseFloatP1PrecRound (F "-0.5") posInfinity 10 .Nearest) == "-0.0"
#guard S (logBaseFloatP1PrecRound (F "1") posInfinity 10 .Nearest) == "0.0"
#guard S (logBaseRatFloatPrecRound 1 0 10 .Nearest) == "-0.0"
#guard S (logBaseRatFloatPrecRound 1 (F "0.5") 10 .Nearest) == "-0.0"
#guard S (logBaseRatFloatPrecRound 1 (F "2") 10 .Nearest) == "0.0"
#guard S (logBaseRatFloatPrecRound (AzRat.ofAzInts (AzInt.ofInt 1) (AzInt.ofInt 3)) posInfinity
  10 .Nearest) == "-0.0"
-- The base `1` gives the one-sided limits (`AzBigExpFloat` gives `NaN`).
#guard S (logBaseFloatPrecRound (F "2") (F "1") 10 .Nearest) == "Infinity"
#guard S (logBaseFloatPrecRound (F "0.5") (F "1") 10 .Nearest) == "-Infinity"
#guard S (logBaseFloatPrecRound nz (F "1") 10 .Nearest) == "-Infinity"
#guard S (logBaseFloatPrecRound posInfinity (F "1") 10 .Nearest) == "Infinity"
#guard S (logBaseFloatPrecRound (F "1") (F "1") 10 .Nearest) == "NaN"
#guard S (logBaseFloatP1PrecRound (F "1") (F "1") 10 .Nearest) == "Infinity"
#guard S (logBaseRatFloatPrecRound (AzRat.ofAzInts (AzInt.ofInt 2) 1) (F "1") 10 .Nearest)
  == "Infinity"
#guard (AzBigExpFloat.logBaseFloatPrecRound (F "2").big (F "1").big 10 .Nearest).1.isNaN
#guard (AzBigExpFloat.logBaseFloatP1PrecRound (F "1").big (F "1").big 10 .Nearest).1.isNaN
#guard (AzBigExpFloat.logBaseRatFloatPrecRound (AzRat.ofAzInts (AzInt.ofInt 2) 1) (F "1").big 10
  .Nearest).1.isNaN

-- Other zeros and infinities.
#guard S (expPrecRound nz 10 .Nearest) == "1.0"
#guard S (expPrecRound negInfinity 10 .Nearest) == "0.0"
#guard S (lnPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (lnPrecRound (F "1") 10 .Floor) == "0.0"
#guard S (log10PrecRound nz 10 .Nearest) == "-Infinity"
#guard S (rsqrtPrecRound nz 10 .Nearest) == "Infinity"
#guard S (rsqrtPrecRound posInfinity 10 .Nearest) == "0.0"
#guard S (recipPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (recipPrecRound 0 10 .Nearest) == "Infinity"
#guard S (recipPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (recipPrecRound posInfinity 10 .Nearest) == "0.0"

-- `x^y` at signed zeros and infinities.
#guard S (powPrecRound nz (F "3") 10 .Nearest) == "-0.0"
#guard S (powPrecRound nz (F "-3") 10 .Nearest) == "-Infinity"
#guard S (powPrecRound nz (F "2") 10 .Nearest) == "0.0"
#guard S (powPrecRound nz (F "-2") 10 .Nearest) == "Infinity"
#guard S (powPrecRound 0 (F "-3") 10 .Nearest) == "Infinity"
#guard S (powIntPrecRound nz (AzInt.ofInt (-3)) 10 .Nearest) == "-Infinity"
#guard S (powIntPrecRound 0 (AzInt.ofInt (-3)) 10 .Nearest) == "Infinity"
#guard S (powIntPrecRound nan 0 10 .Nearest) == "1.0"
#guard S (powPrecRound nan 0 10 .Nearest) == "1.0"
#guard S (powRatPrecRound nz (AzRat.ofAzInts (AzInt.ofInt (-3)) 1) 10 .Nearest) == "-Infinity"
#guard S (powBasePrecRound 0 (F "-3") 10 .Nearest) == "Infinity"
#guard S (powPrecRound nz (F "0.5") 10 .Nearest) == "0.0"
#guard S (powPrecRound negInfinity (F "-3") 10 .Nearest) == "-0.0"
#guard S (powPrecRound negInfinity (F "3") 10 .Nearest) == "-Infinity"
#guard S (powPrecRound negInfinity (F "-2") 10 .Nearest) == "0.0"
#guard S (powPrecRound (F "-2") (F "3") 10 .Nearest) == "-8.0"
#guard S (powPrecRound (F "-2") (F "0.5") 10 .Nearest) == "NaN"
#guard S (powPrecRound nan nz 10 .Nearest) == "1.0"
#guard S (powRatPrecRound nz (AzRat.ofAzInts (AzInt.ofInt 3) 1) 10 .Nearest) == "-0.0"
#guard S (powRatPrecRound nz (AzRat.ofAzInts (AzInt.ofInt (-3)) 1) 10 .Nearest) == "-Infinity"
#guard S (powRatPrecRound nz (AzRat.ofAzInts (AzInt.ofInt 1) 3) 10 .Nearest) == "0.0"
#guard S (powIntPrecRound nz (AzInt.ofInt 5) 10 .Nearest) == "-0.0"
#guard S (powIntPrecRound nz (AzInt.ofInt (-5)) 10 .Nearest) == "-Infinity"
#guard S (powIntPrecRound nz (AzInt.ofInt 4) 10 .Nearest) == "0.0"
#guard S (powIntExactPrecRound nz (AzInt.ofInt 5) 10 .Nearest) == "-0.0"
-- A negative base to an odd power underflows to `−0`.
#guard D (powIntPrecRound (-P (-600000000)) (AzInt.ofInt 3) 10 .Nearest) == ("-0.0", .gt)

end Azurite.AzFloat
