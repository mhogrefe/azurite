/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for the shortest round-tripping decimal output

Expected strings computed by hand from the rule (the nearest `p`-digit decimal must convert
back to the float at its precision); the 53-bit cases agree with the shortest round-trip
renderings of the corresponding `f64` values.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
private def F (s : String) (p : Nat) : AzBigExpFloat := ofAzRat (Q s) p

#guard toString nan == "NaN"
#guard toString posInfinity == "Infinity"
#guard toString negInfinity == "-Infinity"
#guard toString zero == "0.0"
#guard toString one == "1.0"
#guard toString two == "2.0"
#guard toString negOne == "-1.0"
#guard toString oneHalf == "0.5"
#guard toString (F "3/2" 2) == "1.5"
#guard toString (F "-3/2" 2) == "-1.5"
#guard toString (F "255" 8) == "255.0"
#guard toString (F "1000000" 20) == "1.0e6"                  -- one digit suffices
#guard toString (F "1/10" 53) == "0.1"
#guard toString (F "1/3" 53) == "0.3333333333333333"
#guard toString (F "22/7" 53) == "3.142857142857143"
#guard toString (F "1/3" 10) == "0.3335"                     -- 683/2048 at 10 bits
#guard toString (F "1/3" 1) == "0.2"                         -- 1/4 at 1 bit: 0.2 rounds to 1/4
#guard toString (F "22/7" 1) == "4.0"
#guard toString (one <<< (100 : Nat)) == "1.0e30"            -- 2^100 at precision 1
#guard toString (F "1267650600228229401496703205376" 53) == "1.2676506002282294e30"
#guard toString (one >>> (20 : Nat)) == "1.0e-6"             -- 2^-20 at precision 1
#guard toString (one >>> (17 : Nat)) == "8.0e-6"             -- 2^-17 ≈ 7.6e-6 at precision 1
#guard toString (F "617/500000" 53) == "0.001234"
#guard toString (F "18446744073709551616" 65) == "18446744073709551616.0"
#guard shortestDecimalPrecision (F "1/3" 53) == 16
#guard shortestDecimalPrecision (F "1/10" 53) == 1
#guard shortestDecimalPrecision one == 1
#guard shortestDecimalPrecision (F "1/3" 10) == 4

-- the galloping search: least `p ∈ [1, hi]` with `pred p`, for thresholds near and far from the top
#guard searchLeastFromTop (fun p => decide (5 ≤ p)) 0 100 == 5
#guard searchLeastFromTop (fun p => decide (99 ≤ p)) 0 100 == 99
#guard searchLeastFromTop (fun p => decide (100 ≤ p)) 0 100 == 100
#guard searchLeastFromTop (fun p => decide (1 ≤ p)) 0 100 == 1
#guard searchLeastFromTop (fun p => decide (1 ≤ p)) 0 1 == 1
#guard searchLeastFromTop (fun p => decide (37 ≤ p)) 0 3000 == 37
#guard toDecimalAt (F "1/3" 53) 3 == some "0.333"
#guard toDecimalAt (F "1/3" 53) 20 == some "0.33333333333333331483"
#guard toDecimalAt one 3 == some "1.0"
#guard toDecimalAt nan 3 == none

-- huge exponents: the digits come from a bracket of `|x| · 10^(p−1−L)`, never the exact rational
private def PI (b : Nat) (e : Int) (p : Nat) : AzBigExpFloat :=
  (powIntLimPrecRound (ofAzNat (AzNat.ofNat b)) (AzInt.ofInt e) p .Nearest).1
#guard isBigDecimal (PI 3 20000 53)
#guard !isBigDecimal (PI 3 2000 53)
#guard bigDecimalExponent 53 == 3337
#guard isBigDecimal (PI 10 5000 10)
#guard !isBigDecimal (PI 10 900 10)
-- `3^20000` at 53 bits is within reach of the exact path too: both give the same digits
#guard toString (PI 3 20000 53) == "2.66130342721742e9542"
#guard decimalSciAt (PI 3 20000 53) 20
  == (PI 3 20000 53).toAzRat?.bind (·.toSciNumber (decimalOptions 20))
#guard toString (-(PI 3 20000 53)) == "-2.66130342721742e9542"
#guard toString (PI 10 5000 10) == "1.0e5000"
#guard toString (PI 10 (10 ^ 15) 53) == "1.0e1000000000000000"
#guard toString (PI 10 (-(10 ^ 15)) 53) == "1.0e-1000000000000000"
#guard toString (PI 3 (10 ^ 20) 53) == "3.1826605833743396e47712125471966243729"
#guard toString (PI 3 (10 ^ 6) 20) == "1.79771e477121"
-- and they read back (`ofDecimalString_toDecimalString`): `ofSciRound` never forms `10^|e|`
private def rtBig (x : AzBigExpFloat) : Bool :=
  ofDecimalString (toString x) (x.precision?.getD 1) == some x
#guard rtBig (PI 3 20000 53)
#guard rtBig (-(PI 3 20000 53))
#guard rtBig (PI 10 (10 ^ 15) 53)
#guard rtBig (PI 10 (-(10 ^ 15)) 53)
#guard rtBig (PI 3 (10 ^ 20) 53)
#guard rtBig (PI 3 (-(10 ^ 20)) 53)
#guard rtBig (PI 3 (10 ^ 6) 20)
