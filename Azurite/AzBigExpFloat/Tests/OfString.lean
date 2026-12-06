/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Add
import Azurite.AzBigExpFloat.Div
import Azurite.AzBigExpFloat.HexString
import Azurite.AzBigExpFloat.Mul
import Azurite.AzBigExpFloat.Rsqrt
import Azurite.AzBigExpFloat.Sqrt
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for decimal input
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
private def F (s : String) (p : Nat) : AzBigExpFloat := ofAzRat (Q s) p
private def R (s : String) (p : Nat) (m : RoundingMode := .Nearest) : Option (AzBigExpFloat × Ordering) :=
  ofDecimalStringRound s p m
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-! ## Values and tags -/

#guard (R "0.1" 53).map D == some ("0.1", .gt) -- binary64 0.1 is above 1/10
#guard R "0.1" 53 .Floor
  == some ((subPrecRound (F "1/10" 53) (F "1/10" 53).ulp?.get! 53 .Nearest).1, .lt)
#guard (R "1.5e-30" 53).map D == some ("1.5e-30", .lt)
#guard (R "-2" 5).map D == some ("-2.0", .eq)
#guard (R "+2.50" 4).map D == some ("2.5", .eq)
#guard (R "1E3" 1).map D == some ("1.0e3", .gt)
#guard (R "0" 7).map D == some ("0.0", .eq)
#guard (R "0.000" 7).map D == some ("0.0", .eq)
#guard (R "123456789" 20).map D == some ("1.234568e8", .lt) -- 27 bits, rounded down

/-! ## Special values and rejections -/

#guard (R "NaN" 3).map D == some ("NaN", .eq)
#guard (R "Infinity" 3).map D == some ("Infinity", .eq)
#guard (R "-Infinity" 3).map D == some ("-Infinity", .eq)
#guard R "inf" 3 == none
#guard R "1/3" 3 == none
#guard R "1.2.3" 3 == none
#guard R "" 3 == none
#guard R "0x10" 3 == none

/-! ## Round trips through `toString` -/

private def rt (x : AzBigExpFloat) : Bool :=
  ofDecimalString (toString x) (x.precision?.getD 1) == some x

#guard rt (F "1/3" 53)
#guard rt (F "1/10" 53)
#guard rt (sqrt (F "2" 53))
#guard rt (sqrt (F "2" 1000))
#guard rt (F "1000000" 20)
#guard rt (one >>> 17 |> fun x => setPrec x 1)
#guard rt (one <<< 1000)
#guard rt (F "-1/3" 2)
#guard rt (F "12676506002282294014967032053760" 53)
#guard ofDecimalString "NaN" 5 == some nan
#guard ofDecimalString "-Infinity" 5 == some (infinity false)
#guard ofDecimalString (toString zero) 5 == some zero

/-! ## Exponents beyond a signed 64-bit integer (Malachite's `BigExponentFloat` examples) -/

private def HX (o : Option (AzBigExpFloat × Ordering)) : Option (String × Ordering) :=
  o.map fun r => (toHexString r.1, r.2)
private def PW (e : Int) (p : Nat) (m : RoundingMode := .Nearest) : AzBigExpFloat × Ordering :=
  powIntLimPrecRound (ofAzNat (AzNat.ofNat 10)) (AzInt.ofInt e) p m

#guard HX (R "1.0e100000000000000000000" 10) == some ("0x8.2cE+83048202372184058696#10", .lt)
#guard HX (R "1e1000000000000000000000" 53)
  == some ("0x4.fdc8fb51b2a60E+830482023721840586967#53", .gt)
#guard HX (R "-2.5e-30000000000000000000" 20 .Floor)
  == some ("-0x2.51304E-24914460711655217609#20", .lt)
#guard R "0e99999999999999999999999" 20 == some (zero, .eq)
#guard R "1e+" 20 == none
#guard R "1e99999999999999999999x" 20 == none

/-! ## Large exponents within a signed 64-bit integer: `10^|e|` is never formed -/

#guard HX (R "1.0e1000000000000000" 53) == HX (some (PW (10 ^ 15) 53))
#guard HX (R "-1.0e-1000000000000000" 53 .Floor)
  == HX (some (-(PW (-(10 ^ 15)) 53 .Ceiling).1, .lt))
#guard HX (R "1e1000000" 10) == HX (some (PW (10 ^ 6) 10))
#guard (R "123.456e-1000000" 30 .Up).map (·.2) == some .gt
-- the exact path and the certified loop agree across the threshold `sciExactExponent`
#guard sciExactExponent (AzNat.ofNat 7) 53 == 18080
private def X7 (e : Int) : AzBigExpFloat × Ordering :=
  ofAzRatRound (AzRat.ofSciParts 10 true (AzNat.ofNat 7) e) 53 .Nearest
#guard (List.range 12).all fun k => R s!"7e{18075 + k}" 53 == some (X7 (18075 + k))
#guard (List.range 12).all fun k => R s!"7e-{18075 + k}" 53 == some (X7 (-(18075 + k : Nat)))
