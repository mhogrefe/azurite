/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Arith
import Azurite.AzFloat.Conversion

/-! Tests of the core of `AzFloat` (Malachite's `Float`): arithmetic, the overflow and underflow
rules at the exponent bounds `±(2^30 − 1)`, signed zeros, conversions and decimal strings. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

/-- `2^e` at precision 1. -/
private def P (e : Int) : AzFloat := ofBig (AzBigExpFloat.powerOf2 (AzInt.ofInt e))

private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

private def E (x : AzFloat) : Option Int := x.exponent?.map AzInt.toInt

-- Ordinary arithmetic is that of `AzBigExpFloat`.
#guard D (addPrecRound (F "1.5") (F "2.25") 10 .Nearest) == ("3.75", .eq)
#guard D (mulPrecRound (F "3") (F "7") 3 .Floor) == ("2.0e1", .lt)
#guard D (mulPrecRound (F "3") (F "7") 3 .Ceiling) == ("24.0", .gt)
#guard D (divPrecRound (F "1") (F "3") 5 .Nearest) == ("0.33", .lt)
#guard D (sqrtPrecRound (F "2") 10 .Down) == ("1.414", .lt)
#guard toString (F "1.5" - F "0.25") == "1.25"

-- The exponent bounds: `2^(2^30 − 2)` has the largest exponent, `2^(−2^30)` the smallest.
#guard E (P 1073741822) == some 1073741823
#guard E (P (-1073741824)) == some (-1073741823)
#guard (P 1073741823).isInfinite
#guard (P (-1073741825)).isZero

-- Overflow: `2^(2^30 − 2) · 2 = 2^(2^30 − 1)`.
#guard D (mulPrecRound (P 1073741822) (P 1) 10 .Nearest) == ("Infinity", .gt)
#guard D (mulPrecRound (P 1073741822) (P 1) 10 .Up) == ("Infinity", .gt)
#guard D (mulPrecRound (P 1073741822) (P 1) 10 .Ceiling) == ("Infinity", .gt)
#guard (mulPrecRound (P 1073741822) (P 1) 10 .Floor).2 == .lt
#guard E (mulPrecRound (P 1073741822) (P 1) 10 .Floor).1 == some 1073741823
#guard E (mulPrecRound (P 1073741822) (P 1) 10 .Down).1 == some 1073741823
#guard (mulPrecRound (P 1073741822) (P 1) 10 .Down).1.precision? == some 10
#guard D (mulPrecRound (P 1073741822) (-P 1) 10 .Nearest) == ("-Infinity", .lt)
#guard D (mulPrecRound (P 1073741822) (-P 1) 10 .Floor) == ("-Infinity", .lt)
#guard (mulPrecRound (P 1073741822) (-P 1) 10 .Ceiling).2 == .gt
#guard E (mulPrecRound (P 1073741822) (-P 1) 10 .Ceiling).1 == some 1073741823
-- The largest finite value at precision 10 is `(1 − 2^(−10)) · 2^(2^30 − 1)`: adding it to itself
-- overflows, and it is above `2^(2^30 − 2)`.
#guard (addPrecRound (mulPrecRound (P 1073741822) (P 1) 10 .Down).1
  (mulPrecRound (P 1073741822) (P 1) 10 .Down).1 10 .Nearest).1.isInfinite
#guard (P 1073741822).lt (mulPrecRound (P 1073741822) (P 1) 10 .Down).1

-- Underflow: `2^(−2^30) / 2 = 2^(−2^30 − 1)`, exactly half the smallest positive value.
#guard D (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Nearest) == ("0.0", .lt)
#guard D (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Down) == ("0.0", .lt)
#guard D (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Floor) == ("0.0", .lt)
#guard (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Up).2 == .gt
#guard E (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Up).1 == some (-1073741823)
#guard E (mulPrecRound (P (-1073741824)) (P (-1)) 10 .Ceiling).1 == some (-1073741823)
#guard D (mulPrecRound (P (-1073741824)) (-P (-1)) 10 .Nearest) == ("-0.0", .gt)
#guard D (mulPrecRound (P (-1073741824)) (-P (-1)) 10 .Ceiling) == ("-0.0", .gt)
#guard (mulPrecRound (P (-1073741824)) (-P (-1)) 10 .Floor).2 == .lt
#guard E (mulPrecRound (P (-1073741824)) (-P (-1)) 10 .Floor).1 == some (-1073741823)
-- `Nearest` just above the midpoint (`(3/4) · 2^(−2^30)`) goes to the smallest positive value.
#guard (mulPrecRound (P (-1073741824)) (F "0.75") 10 .Nearest).2 == .gt
#guard E (mulPrecRound (P (-1073741824)) (F "0.75") 10 .Nearest).1 == some (-1073741823)
-- At precision 1, `(3/5) · 2^(−2^30)` and `(2/3) · 2^(−2^30)` round to the midpoint
-- `2^(−2^30 − 1)` from above, so `Nearest` goes away from zero; `(2/5) · 2^(−2^30)` rounds to it
-- from below and goes to zero.
#guard (mulPrecRound (P (-1073741824)) (F "0.6") 1 .Nearest).2 == .gt
#guard E (mulPrecRound (P (-1073741824)) (F "0.6") 1 .Nearest).1 == some (-1073741823)
#guard (divPrecRound (P (-1073741824)) (F "1.5") 1 .Nearest).2 == .gt
#guard E (divPrecRound (P (-1073741824)) (F "1.5") 1 .Nearest).1 == some (-1073741823)
#guard (mulPrecRound (P (-1073741824)) (F "-0.6") 1 .Nearest).2 == .lt
#guard E (mulPrecRound (P (-1073741824)) (F "-0.6") 1 .Nearest).1 == some (-1073741823)
#guard D (mulPrecRound (P (-1073741824)) (F "0.4") 1 .Nearest) == ("0.0", .lt)
#guard D (mulPrecRound (P (-1073741824)) (F "-0.4") 1 .Nearest) == ("-0.0", .gt)
-- Far below the range, `Nearest` gives zero.
#guard D (mulPrecRound (P (-1073741824)) (P (-100)) 10 .Nearest) == ("0.0", .lt)

-- An exponent beyond a signed 64-bit integer overflows (or underflows) the range.
#guard ((ofDecimalStringRound "1e100000000000000000000" 10 .Nearest).map (·.1.isInfinite))
  == some true
#guard ((ofDecimalStringRound "-1e-100000000000000000000" 10 .Nearest).map (·.1.isNegZero))
  == some true

-- Signed zeros.
#guard toString (zero false) == "-0.0"
#guard toString (-(zero true)) == "-0.0"
#guard toString (-(zero false)) == "0.0"
#guard toString (abs (zero false)) == "0.0"
#guard toString (zero true + zero true) == "0.0"
#guard toString (zero false + zero false) == "-0.0"
#guard toString (zero true + zero false) == "0.0"
#guard toString (addPrecRound (zero true) (zero false) 10 .Floor).1 == "-0.0"
#guard toString (addPrecRound (F "1") (F "-1") 10 .Nearest).1 == "0.0"
#guard toString (addPrecRound (F "1") (F "-1") 10 .Floor).1 == "-0.0"
#guard toString (subPrecRound (F "1") (F "1") 10 .Floor).1 == "-0.0"
#guard toString (subPrecRound (zero false) (zero true) 10 .Nearest).1 == "-0.0"
#guard toString (zero false * F "3") == "-0.0"
#guard toString (zero false * F "-3") == "0.0"
#guard toString (F "-3" / posInfinity) == "-0.0"
#guard toString (sqrt (zero false)) == "-0.0"
#guard toString (sqrt (zero true)) == "0.0"
#guard (zero false).eqIEEE (zero true)
#guard zero false != zero true
#guard (zero false).signBit? == some false

-- Special values.
#guard toString (posInfinity + negInfinity) == "NaN"
#guard toString (zero true * posInfinity) == "NaN"
#guard toString (F "1" / zero false) == "-Infinity"
#guard toString (F "-1" / zero false) == "Infinity"
#guard toString (F "1" / zero true) == "Infinity"
#guard toString (posInfinity / zero false) == "-Infinity"
#guard toString (zero false / zero false) == "NaN"
#guard toString (sqrt (F "-1")) == "NaN"
#guard !nan.eqIEEE nan

-- Conversions and strings.
#guard toString (ofAzNat (AzNat.ofNat 12345)) == "12345.0"
#guard toString (ofAzInt (AzInt.ofInt (-7))) == "-7.0"
#guard D (ofAzRatRound (AzRat.ofAzInts (AzInt.ofInt 1) (AzInt.ofInt 3)) 10 .Nearest) ==
  ("0.3335", .gt)
#guard (F "2.5").toAzRat? == AzRat.fromSci "2.5"
#guard toString (F "-0.0") == "-0.0"
#guard toString (F "0.0") == "0.0"
#guard toString (F "NaN") == "NaN"
#guard toString (F "-Infinity") == "-Infinity"
#guard toString (F "3.14159") == "3.14159"

end Azurite.AzFloat
