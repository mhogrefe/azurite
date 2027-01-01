/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.DigitConstants
import Azurite.AzBigExpFloat.HexString
import Azurite.AzBigExpFloat.ToString
import Azurite.AzFloat.Conversion
import Azurite.AzFloat.Misc

/-!
# Tests for the constants of Liouville, Champernowne, and Copeland and Erdős

The digits can be read off in decimal for base 10, and in hexadecimal for base 16.  For 32 bases up to `2^64 − 1`, 2,625 results for random precisions
and rounding modes agreed with fractions computed from the digits (2026-12-27).
-/

open Azurite Azurite.AzBigExpFloat

/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)
/-- A result as its hexadecimal output and its comparison tag. -/
private def X (r : AzBigExpFloat × Ordering) : String × Ordering := (toHexString r.1, r.2)

/-! ## Base 10 -/

#guard D (liouvilleConstantPrecRound 1 .Nearest) == ("0.1", .gt)
#guard D (liouvilleConstantPrecRound 20 .Floor) == ("0.110001", .lt)
#guard D (liouvilleConstantPrecRound 53 .Nearest) == ("0.110001", .gt)
#guard D (liouvilleConstantPrecRound 100 .Ceiling) == ("0.1100010000000000000000010000001", .gt)
#guard D (liouvilleConstantPrecRound 300 .Nearest) == ("0.110001000000000000000001", .lt)
#guard D (champernowneConstantPrecRound 1 .Nearest) == ("0.1", .gt)
#guard D (champernowneConstantPrecRound 20 .Floor) == ("0.1234567", .lt)
#guard D (champernowneConstantPrecRound 53 .Nearest) == ("0.12345678910111213", .lt)
#guard D (champernowneConstantPrecRound 100 .Ceiling) == ("0.1234567891011121314151617181921", .gt)
#guard D (champernowneConstantPrecRound 300 .Nearest)
  == ("0.12345678910111213141516171819202122232425262728293031323334353637383940414243444546474849504", .lt)
#guard D (copelandErdosConstantPrecRound 1 .Nearest) == ("0.2", .gt)
#guard D (copelandErdosConstantPrecRound 20 .Floor) == ("0.235711", .lt)
#guard D (copelandErdosConstantPrecRound 53 .Nearest) == ("0.23571113171923294", .gt)
#guard D (copelandErdosConstantPrecRound 100 .Ceiling) == ("0.2357111317192329313741434753597", .gt)
#guard D (copelandErdosConstantPrecRound 300 .Nearest)
  == ("0.2357111317192329313741434753596167717379838997101103107109113127131137139149151157163167173", .lt)

/-! ## Other bases -/

#guard X (liouvilleConstantBasePrecRound 16 100 .Floor) == ("0x0.11000100000000000000000100#100", .lt)
#guard X (liouvilleConstantBasePrecRound 16 100 .Ceiling) == ("0x0.11000100000000000000000102#100", .gt)
#guard X (champernowneConstantBasePrecRound 16 100 .Floor) == ("0x0.123456789abcdef10111213140#100", .lt)
#guard X (champernowneConstantBasePrecRound 16 100 .Ceiling) == ("0x0.123456789abcdef10111213142#100", .gt)
#guard X (copelandErdosConstantBasePrecRound 16 100 .Floor) == ("0x0.2357bd1113171d1f25292b2f34#100", .lt)
#guard X (copelandErdosConstantBasePrecRound 16 100 .Ceiling) == ("0x0.2357bd1113171d1f25292b2f38#100", .gt)
#guard X (liouvilleConstantBasePrecRound 2 3 .Nearest) == ("0x0.c#3", .lt)
#guard X (liouvilleConstantBasePrecRound 2 24 .Floor) == ("0x0.c40001#24", .lt)
#guard X (liouvilleConstantBasePrecRound 2 24 .Ceiling) == ("0x0.c40002#24", .gt)
#guard X (liouvilleConstantBasePrecRound 2 64 .Nearest) == ("0x0.c400010000000000#64", .lt)
#guard X (liouvilleConstantBasePrecRound 2 120 .Down) == ("0x0.c40001000000000000000000000001#120", .lt)
#guard D (liouvilleConstantBasePrecRound 2 53 .Nearest) == ("0.7656250596046448", .lt)
#guard D (liouvilleConstantBasePrecRound 3 53 .Nearest) == ("0.445816186560468", .gt)
#guard D (liouvilleConstantBasePrecRound 7 53 .Nearest) == ("0.1632738059822013", .lt)
#guard D (liouvilleConstantBasePrecRound 60 53 .Nearest) == ("0.016944444465877916", .gt)
#guard D (liouvilleConstantBasePrecRound 1000 53 .Nearest) == ("0.001001000000000001", .gt)
#guard D (liouvilleConstantBasePrecRound 18446744073709551615 53 .Nearest) == ("5.421010862427522e-20", .lt)
#guard D (champernowneConstantBasePrecRound 2 53 .Nearest) == ("0.8622401258680545", .lt)
#guard D (champernowneConstantBasePrecRound 3 53 .Nearest) == ("0.598958167538434", .gt)
#guard D (champernowneConstantBasePrecRound 7 53 .Nearest) == ("0.19443553508624054", .gt)
#guard D (champernowneConstantBasePrecRound 60 53 .Nearest) == ("0.017236426314277506", .lt)
#guard D (champernowneConstantBasePrecRound 1000 53 .Nearest) == ("0.001002003004005006", .lt)
#guard D (champernowneConstantBasePrecRound 18446744073709551615 53 .Nearest) == ("5.421010862427522e-20", .lt)
#guard D (copelandErdosConstantBasePrecRound 2 53 .Nearest) == ("0.7341215154082861", .lt)
#guard D (copelandErdosConstantBasePrecRound 3 53 .Nearest) == ("0.8017494929695451", .gt)
#guard D (copelandErdosConstantBasePrecRound 7 53 .Nearest) == ("0.3619462159864119", .lt)
#guard D (copelandErdosConstantBasePrecRound 60 53 .Nearest) == ("0.03419036936918553", .gt)
#guard D (copelandErdosConstantBasePrecRound 1000 53 .Nearest) == ("0.002003005007011013", .lt)
#guard D (copelandErdosConstantBasePrecRound 18446744073709551615 53 .Nearest) == ("1.0842021724855044e-19", .lt)

/-! ## Base `2^k + 1`

Champernowne's constant is extremely close to the short number `b/(b − 1)² = 2^(−k) + 2^(−2k)`, but smaller. -/

#guard X (champernowneConstantBasePrecRound 17 80 .Floor) == ("0x0.10ffffffffffffff9e3d4#80", .lt)
#guard X (champernowneConstantBasePrecRound 17 80 .Nearest) == ("0x0.10ffffffffffffff9e3d4#80", .lt)
#guard X (champernowneConstantBasePrecRound 257 80 .Floor) == ("0x0.0100fffffffffffffffffe#80", .lt)
#guard X (champernowneConstantBasePrecRound 257 80 .Nearest) == ("0x0.0101000000000000000000#80", .gt)
#guard X (champernowneConstantBasePrecRound 4294967297 80 .Floor) == ("0x1.00000000fffffffffffeE-8#80", .lt)
#guard X (champernowneConstantBasePrecRound 4294967297 80 .Nearest) == ("0x1.00000001000000000000E-8#80", .gt)
#guard X (champernowneConstantBasePrecRound 9223372036854775809 80 .Floor) == ("0x2.0000000000000003fffcE-16#80", .lt)
#guard X (champernowneConstantBasePrecRound 9223372036854775809 80 .Nearest) == ("0x2.00000000000000040000E-16#80", .gt)

/-! ## `NaN`, and the bounded type -/

#guard D (liouvilleConstantBasePrecRound 0 10 .Nearest) == ("NaN", .eq)
#guard D (liouvilleConstantBasePrecRound 1 10 .Nearest) == ("NaN", .eq)
#guard D (liouvilleConstantBasePrecRound 10 0 .Nearest) == ("NaN", .eq)
#guard D (champernowneConstantBasePrecRound 0 10 .Nearest) == ("NaN", .eq)
#guard D (champernowneConstantBasePrecRound 1 10 .Nearest) == ("NaN", .eq)
#guard D (champernowneConstantBasePrecRound 10 0 .Nearest) == ("NaN", .eq)
#guard D (copelandErdosConstantBasePrecRound 0 10 .Nearest) == ("NaN", .eq)
#guard D (copelandErdosConstantBasePrecRound 1 10 .Nearest) == ("NaN", .eq)
#guard D (copelandErdosConstantBasePrecRound 10 0 .Nearest) == ("NaN", .eq)
#guard (let r := AzFloat.liouvilleConstantPrecRound 53 .Nearest; (toString r.1, r.2)) == ("0.110001", .gt)
#guard (let r := AzFloat.liouvilleConstantBasePrecRound 3 53 .Nearest; (toString r.1, r.2)) == ("0.445816186560468", .gt)
#guard (let r := AzFloat.champernowneConstantPrecRound 53 .Nearest; (toString r.1, r.2)) == ("0.12345678910111213", .lt)
#guard (let r := AzFloat.champernowneConstantBasePrecRound 3 53 .Nearest; (toString r.1, r.2)) == ("0.598958167538434", .gt)
#guard (let r := AzFloat.copelandErdosConstantPrecRound 53 .Nearest; (toString r.1, r.2)) == ("0.23571113171923294", .gt)
#guard (let r := AzFloat.copelandErdosConstantBasePrecRound 3 53 .Nearest; (toString r.1, r.2)) == ("0.8017494929695451", .gt)
#guard (let r := AzFloat.liouvilleConstantBasePrecRound 1 53 .Nearest; (toString r.1, r.2)) == ("NaN", .eq)
