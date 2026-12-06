/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Hyperbolic
import Azurite.AzFloat.Conversion

/-! Tests of the hyperbolic functions on `AzFloat`: Malachite's signed zeros and infinities. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

private def Q (n : Int) : AzRat := AzRat.ofAzInts (AzInt.ofInt n) 1

private def S (r : AzFloat × Ordering) : String := toString r.1

private def nz : AzFloat := zero false

-- Odd functions keep the sign of a zero argument.
#guard S (sinhPrecRound nz 10 .Nearest) == "-0.0"
#guard S (sinhPrecRound 0 10 .Nearest) == "0.0"
#guard S (tanhPrecRound nz 10 .Nearest) == "-0.0"
#guard S (asinhPrecRound nz 10 .Nearest) == "-0.0"
#guard S (atanhPrecRound nz 10 .Nearest) == "-0.0"
#guard S (gdPrecRound nz 10 .Nearest) == "-0.0"
#guard S (gdInvPrecRound nz 10 .Nearest) == "-0.0"
#guard (sinhCoshPrecRound nz 10 .Nearest).1.1.isNegZero
#guard S (sinhCoshPrecRound nz 10 .Nearest).2 == "1.0"

-- Zeros at the infinities.
#guard S (cschPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (cschPrecRound posInfinity 10 .Nearest) == "0.0"
#guard S (acschPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (acothPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (sechPrecRound negInfinity 10 .Nearest) == "0.0"

-- Poles at `±0` and `±1`.
#guard S (cschPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (cschPrecRound 0 10 .Nearest) == "Infinity"
#guard S (cothPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (acschPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (asechPrecRound nz 10 .Nearest) == "Infinity"
#guard S (atanhPrecRound (F "-1") 10 .Nearest) == "-Infinity"
#guard S (acothPrecRound (F "1") 10 .Nearest) == "Infinity"

-- Even functions and exact zeros.
#guard S (coshPrecRound nz 10 .Nearest) == "1.0"
#guard S (sechPrecRound nz 10 .Nearest) == "1.0"
#guard S (acoshPrecRound (F "1") 10 .Nearest) == "0.0"
#guard S (asechPrecRound (F "1") 10 .Floor) == "0.0"
#guard S (acoshPrecRound nz 10 .Nearest) == "NaN"
#guard S (acothPrecRound nz 10 .Nearest) == "NaN"
#guard S (tanhPrecRound negInfinity 10 .Nearest) == "-1.0"
#guard S (cothPrecRound negInfinity 10 .Nearest) == "-1.0"

-- Rational arguments.
#guard S (sinhRatPrecRound (Q 0) 10 .Nearest) == "0.0"
#guard S (acoshRatPrecRound (Q 1) 10 .Nearest) == "0.0"
#guard S (cschRatPrecRound (Q 0) 10 .Nearest) == "Infinity"

-- Overflow: `cosh(2^40)` is far beyond the exponent range.
#guard S (coshPrecRound (F "1099511627776") 10 .Nearest) == "Infinity"
#guard (coshPrecRound (F "1099511627776") 10 .Down).1.exponent?.map AzInt.toInt ==
  some 1073741823
#guard S (sinhPrecRound (F "-1099511627776") 10 .Nearest) == "-Infinity"
-- Underflow: `sech(2^40)` is below the smallest positive value.
#guard S (sechPrecRound (F "1099511627776") 10 .Nearest) == "0.0"

end Azurite.AzFloat
