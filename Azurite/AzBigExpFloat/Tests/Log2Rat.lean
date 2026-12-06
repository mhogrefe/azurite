/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Log2
import Azurite.AzBigExpFloat.Log2Rat
import Azurite.AzBigExpFloat.Conversion
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse
import Azurite.AzBigExpFloat.Ln
import Azurite.AzBigExpFloat.OfString

/-!
# Tests for `log₂` of a rational

`log₂ (22/7) = 1.65207669657969314875739372949396215006220489971562728763550992…`,
`log₂ (1/3) = −1.58496250072115618145373894394781650875981440769248106045575265…`.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

-- special values
#guard toString (log2Rat (Q "0") 53) == "-Infinity"
#guard toString (log2Rat (Q "-2") 53) == "NaN"
#guard toString (log2Rat (Q "-1/8") 53) == "NaN"

-- exact powers of two
#guard D (log2RatPrecRound (Q "1") 53 .Nearest) == ("0.0", .eq)
#guard D (log2RatPrecRound (Q "8") 53 .Nearest) == ("3.0", .eq)
#guard D (log2RatPrecRound (Q "1/8") 53 .Nearest) == ("-3.0", .eq)
#guard D (log2RatPrecRound (Q "1/1267650600228229401496703205376") 53 .Floor) == ("-1.0e2", .eq)
#guard D (log2RatPrecRound (Q "1267650600228229401496703205376") 3 .Nearest) == ("1.0e2", .lt)

-- agreement with the float logarithm on exactly representable inputs
#guard log2Rat (Q "10") 53 == log2 (X "10" 53)
#guard log2Rat (Q "3") 200 == log2 (X "3" 200)
#guard log2RatPrecRound (Q "5" ) 53 .Ceiling == log2PrecRound (X "5" 53) 53 .Ceiling

-- known values at 53 bits (exact rationals, unlike `X "0.3333333333333333" 53`)
#guard toString (log2Rat (Q "1/3") 53) == "-1.584962500721156"
#guard toString (log2Rat (Q "22/7") 53) == "1.6520766965796931"
#guard toString (log2Rat (Q "3/2") 53) == "0.5849625007211562"
#guard toString (log2Rat (Q "1000000/7") 53) == "17.12421364726657"

-- directed rounding brackets the exact value
#guard (log2RatPrecRound (Q "22/7") 53 .Floor).2 == .lt
#guard (log2RatPrecRound (Q "22/7") 53 .Ceiling).2 == .gt

-- high precision, against 80-digit expansions rounded to 200 bits
private def tenPow79 : String := "1".pushn '0' 79
private def ref10 : AzRat :=
  Q ("3321928094887362347870319429489390175864" ++ "8313930245806120547563958159347766086252/"
    ++ tenPow79)
private def ref3 : AzRat :=
  Q ("1584962500721156181453738943947816508759" ++ "8144076924810604557526545410982277943586/"
    ++ tenPow79)
#guard toString (log2Rat (Q "10") 200)
  == "3.321928094887362347870319429489390175864831393024580612054757"
#guard toString (log2Rat (Q "1/3") 200)
  == "-1.584962500721156181453738943947816508759814407692481060455753"

-- precomputed constants: the same results
#guard log2RatWith (LnConsts.forPrecision 53) (Q "10") 53 == log2Rat (Q "10") 53
#guard log2RatWith (LnConsts.forPrecision 53) (Q "1/3") 53 == log2Rat (Q "1/3") 53
#guard log2RatWith (LnConsts.forPrecision 53) (Q "8") 53 == log2Rat (Q "8") 53
#guard log2RatPrecRoundWith (LnConsts.forPrecision 53) (Q "10") 53 .Floor
  == log2RatPrecRound (Q "10") 53 .Floor
