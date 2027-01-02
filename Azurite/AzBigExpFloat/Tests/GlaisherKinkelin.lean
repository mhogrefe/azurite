/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.GlaisherKinkelin
import Azurite.AzBigExpFloat.ToString

/-!
# Tests for the Glaisher–Kinkelin constant

`A = 1.28242 71291 00622 63687 53425 68869 79172 77676 88927 32500 11920 63740 02174 04063 …`
at several precisions and in the directed modes, `p = 0`, the fuel as an argument, the
enclosure of `ln A = 0.24875 44770 33784 26254 …`, the parameters, and the first term
`|t₁| = |B₄|/(2·3·4 n²) = 1/(720 n²)` of the expansion.
-/

open Azurite Azurite.AzBigExpFloat

private def A (p : Nat) (m : RoundingMode := .Nearest) := glaisherKinkelinPrecRound p m
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

-- special values
#guard D (A 0) == ("NaN", .eq)

-- the constant
#guard D (A 1) == ("1.0", .lt)
#guard D (A 10) == ("1.283", .gt)
#guard D (A 24) == ("1.2824271", .lt)
#guard D (A 53) == ("1.2824271291006226", .lt)
#guard toString (glaisherKinkelin 64) == "1.2824271291006226369"
#guard D (A 113) == ("1.2824271291006226368753425688697916", .lt)
#guard D (A 200)
  == ("1.28242712910062263687534256886979172776768892732500119206374", .gt)
#guard D (A 300) == ("1.28242712910062263687534256886979172776768892732500119206374002174"
  ++ "0406308858826461129736492", .gt)

-- directed modes
#guard D (A 53 .Floor) == ("1.2824271291006226", .lt)
#guard D (A 53 .Ceiling) == ("1.2824271291006228", .gt)
#guard D (A 53 .Down) == ("1.2824271291006226", .lt)
#guard D (A 53 .Up) == ("1.2824271291006228", .gt)

-- the fuel as an argument
#guard D (glaisherKinkelinPrecRoundFuel 0 53 .Nearest) == ("1.2824271291006226", .lt)
#guard glaisherKinkelinPrecRoundFuel (gammaFuel 53) 53 .Nearest == A 53

-- the enclosure of `ln A` at level 64
#guard (toString (glaisherKinkelinLnEncl 64).1, toString (glaisherKinkelinLnEncl 64).2)
  == ("0.24875447703378426254725299354850376023671123",
    "0.24875447703378426254725315596935139950551203")

-- the parameters: at most `hyperTerms w` terms at `n = 2^(hyperLog w)`
#guard (hyperLog 64, hyperTerms 64, hyperLog 1000, hyperTerms 1000, hyperLog 2048, hyperTerms 2048)
  == (7, 7, 10, 79, 14, 116)

-- the product `∏_{k<n} k^k`: `108` at `n = 4` and `4^4 5^5 6^6 7^7 · 108` at `n = 8`, exact when it
-- has at most `V` bits
#guard toString (hyperLow 64 2) == "108.0"
#guard valData (hyperLow 100 3) == some (true, 3319766398771200000, 1)
#guard (valData (hyperLow 8 3)).isSome && lt (hyperLow 8 3) (hyperLow 100 3)

-- `|t₁| = 1/720` at `n = 1`, from the tangent number `T₂ = 2`
#guard toString (glaisherTermEncl 64 (AzNat.tangentNumbers 2) (Encl.nat 1) 1
  (Encl.exact one)).1 == "0.0013888888888888888887"
