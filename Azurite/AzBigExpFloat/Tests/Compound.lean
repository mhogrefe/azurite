/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.Compound
import Azurite.AzBigExpFloat.ToString
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.HexString
import Azurite.AzBigExpFloat.CompoundRat
import Azurite.AzRat.Parse

/-!
# Tests for the compound function `(1 + x)^n`

Expected values from exact rational arithmetic, given as exactly representable decimal inputs or
as decimal output.
-/

open Azurite Azurite.AzBigExpFloat

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!

private def R (x : AzBigExpFloat) (n : Int) (p : Nat) (m : RoundingMode := .Nearest) :
    AzBigExpFloat × Ordering :=
  compoundPrecRound x (AzInt.ofInt n) p m

/-! ## Malachite's examples and ordinary values -/

#guard D (R (X "3" 2) 2 10) == ("16.0", .eq)
#guard R (X "2" 2) (-2) 10 .Floor == (X "0.111083984375" 10, .lt)
#guard R (X "2" 2) (-2) 10 .Ceiling == (X "0.1112060546875" 10, .gt)
-- `1.05^30` with the double nearest to `0.05`
#guard R (X "0.05" 53) 30 53 == (X "4.32194237515066248533912585116922855377197265625" 53, .gt)
#guard D (R (X "0.75" 2) 5 4 .Floor) == ("16.0", .lt)
#guard R (X "-1" 53 >>> 20) (-7) 53 == (X "1.00000667574568069539964199066162109375" 53, .lt)
-- far from one: `(1 + 2^1000)^(±2)`
#guard R (X "1" 53 <<< 1000) 2 53 == (X "1" 53 <<< 2000, .lt)
#guard R (X "1" 53 <<< 1000) (-2) 53 == (X "1" 53 >>> 2000, .gt)

/-! ## Around the near-one threshold -/

-- `(1 + 2^−60)^3`: near one at 53 bits, through the exact `1 + x` at 60 bits
#guard R (X "1" 53 >>> 60) 3 53 == (X "1" 53, .lt)
#guard R (X "1" 53 >>> 60) 3 53 .Ceiling
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "1" 53 >>> 60) 3 60
  == (X "1.0000000000000000034694469519536141888238489627838134765625" 60, .gt)
#guard R (X "1" 53 >>> 60) 3 60 .Floor
  == (X "1.00000000000000000173472347597680709441192448139190673828125" 60, .lt)
-- the four sign combinations near one
#guard R (X "-1" 53 >>> 60) (-3) 53 == (X "1" 53, .lt)
#guard R (X "-1" 53 >>> 60) (-3) 53 .Ceiling
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "1" 53 >>> 60) (-3) 53 == (X "1" 53, .gt)
#guard R (X "1" 53 >>> 60) (-3) 53 .Floor
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)
#guard R (X "-1" 53 >>> 60) 3 53 .Floor
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)
-- a tiny `x` is never added to `1` exactly
#guard R (X "1" 53 >>> 1000000) 1000 53 .Up
  == (X "1.0000000000000002220446049250313080847263336181640625" 53, .gt)
#guard R (X "-1" 53 >>> 1000000) 1000 53 .Down
  == (X "0.99999999999999988897769753748434595763683319091796875" 53, .lt)

/-! ## Special values -/

#guard D (R nan 0 10) == ("1.0", .eq)
#guard D (R nan 3 10) == ("NaN", .eq)
#guard D (R (infinity false) 0 10) == ("NaN", .eq)
#guard D (R (infinity true) 0 10) == ("1.0", .eq)
#guard D (R (infinity true) 2 10) == ("Infinity", .eq)
#guard D (R (infinity true) (-2) 10) == ("0.0", .eq)
#guard D (R zero (-5) 10) == ("1.0", .eq)
#guard D (R (X "-1.5" 10) 0 10) == ("NaN", .eq)
#guard D (R (X "-1.5" 10) 2 10) == ("NaN", .eq)
#guard D (R negOne 0 10) == ("1.0", .eq)
#guard D (R negOne 3 10) == ("0.0", .eq)
#guard D (R negOne (-3) 10) == ("Infinity", .eq)
#guard D (R (X "-0.5" 10) 0 10) == ("1.0", .eq)
#guard toString (compound (X "0.5" 53) (AzInt.ofInt 2)) == "2.25"

/-! ## Huge exponents (2026-12-13): never the exact `1 + x` -/

/-- `2^k` at precision `1`. -/
private def P2 (k : Int) : AzBigExpFloat :=
  shiftLeft (setPrecRound one 1 .Nearest).1 (AzInt.ofInt k)

private def H (r : AzBigExpFloat × Ordering) : String × Ordering := (toHexString r.1, r.2)

-- Malachite's rows: `x = 0x1.0E+300000000 = 2^1200000000`, `n = 10^6`, precision `10`
#guard H (R (P2 1200000000) 1000000 10 .Floor) == ("0x1.000E+300000000000000#10", .lt)
#guard H (R (P2 1200000000) 1000000 10 .Ceiling) == ("0x1.008E+300000000000000#10", .gt)
#guard H (R (P2 1200000000) 1000000 10 .Nearest) == ("0x1.000E+300000000000000#10", .lt)
-- negative `n`: the exact end `2^(nE)` of the bracket is above the value
#guard H (R (P2 (10 ^ 20)) (-3) 10 .Floor) == ("0xf.fcE-75000000000000000001#10", .lt)
#guard H (R (P2 (10 ^ 20)) (-3) 10 .Ceiling) == ("0x1.000E-75000000000000000000#10", .gt)
#guard H (R (P2 (10 ^ 20)) 3 10 .Nearest) == ("0x1.000E+75000000000000000000#10", .lt)
-- not a power of two: `(1 + 3·2^200)^2` rounds like `9·2^400` nudged up
#guard H (R (shiftLeft (X "3" 2) (AzInt.ofInt 200)) 2 10 .Ceiling) == ("0x9.04E+100#10", .gt)
#guard H (R (shiftLeft (X "3" 2) (AzInt.ofInt 200)) 2 10 .Floor) == ("0x9.00E+100#10", .lt)
-- `x ≤ −2` gives `NaN`, `n = 0` gives `1`
#guard D (R (-(P2 (10 ^ 20))) 3 10) == ("NaN", .eq)
#guard D (R (-(P2 (10 ^ 20))) 0 10) == ("NaN", .eq)
#guard D (R (P2 (10 ^ 20)) 0 10) == ("1.0", .eq)

/-! ## The rational compound function `(1 + q)^n` -/

private def Q (s : String) : AzRat := (AzRat.parse s).get!

private def RQ (q : String) (n : Int) (p : Nat) (m : RoundingMode := .Nearest) :
    AzBigExpFloat × Ordering :=
  compoundRatPrecRound (Q q) (AzInt.ofInt n) p m

#guard D (RQ "1/2" 2 10) == ("2.25", .eq)
#guard D (RQ "-1/2" 3 10) == ("0.125", .eq)
#guard D (RQ "-1/2" (-3) 10) == ("8.0", .eq)
-- `(4/3)² = 16/9 = 910.2…/512`
#guard RQ "1/3" 2 10 .Floor == (X "1.77734375" 10, .lt)
#guard RQ "1/3" 2 10 .Ceiling == (X "1.779296875" 10, .gt)
#guard RQ "1/3" 2 10 .Nearest == (X "1.77734375" 10, .lt)
-- `(3/4)^(−1) = 4/3`
#guard RQ "-1/4" (-1) 10 .Floor == (X "1.33203125" 10, .lt)
-- special values: `q = −1`, `n = 0`, `q < −1`
#guard D (RQ "-1" 2 10) == ("0.0", .eq)
#guard D (RQ "-1" (-2) 10) == ("Infinity", .eq)
#guard D (RQ "-1" 0 10) == ("1.0", .eq)
#guard D (RQ "5" 0 10) == ("1.0", .eq)
#guard D (RQ "-3/2" 2 10) == ("NaN", .eq)
#guard D (RQ "-3/2" 0 10) == ("NaN", .eq)
-- huge `n`: never the exact power; `2^(10^6)` exactly, `(4/3)^(10^6)` in `[2^415037, 2^415038)`
#guard H (RQ "1" 1000000 10) == ("0x1.000E+250000#10", .eq)
#guard (RQ "1/3" 1000000 10).1.exponent? == some (AzInt.ofInt 415038)
#guard (RQ "1/3" (-1000000) 10).1.exponent? == some (AzInt.ofInt (-415037))
