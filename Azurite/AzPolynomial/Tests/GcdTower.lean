/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.GcdTower

/-! Tests of `Azurite.AzPolynomial.GcdTower`. -/

namespace Azurite.AzPolynomial

section Tests

private def pp (s : String) : AzPolynomial AzInt := (parseAzPolynomial s).get!

/-! ### Level 1: `AzPolynomial AzInt` — `ngcdPoly` must agree with the
`ℤ`-specific `gcdNormalizedInt` (same inputs as `Gcd.lean`'s test suite). -/

private def agreesInt (p q : String) : Bool :=
  ngcdPoly (pp p) (pp q) == gcdNormalizedInt (pp p) (pp q)

#guard agreesInt "x^3+3*x^2-4" "x^3-2*x^2-5*x+6"      -- equal-degree pre-step
#guard agreesInt "2*x^3+6*x^2-8" "x^3-2*x^2-5*x+6"    -- content in one input
#guard agreesInt "2*x^3+6*x^2-8" "2*x^3-4*x^2-10*x+12" -- content in both
#guard agreesInt "2*x+2" "4*x+4"                       -- proportional
#guard agreesInt "-3*x-3" "6"                          -- constant argument
#guard agreesInt "0" "-2*x"                            -- zero + sign
#guard agreesInt "-2*x" "0"
#guard agreesInt "0" "0"
#guard agreesInt "x-1" "x^2-1"                         -- swapped degrees
#guard agreesInt "x^2+1" "x-1"                         -- coprime
-- and the absolute values, for good measure
#guard toChars (ngcdPoly (pp "x^3+3*x^2-4") (pp "x^3-2*x^2-5*x+6")) == "x^2+x-2"
#guard toChars (ngcdPoly (pp "2*x^3+6*x^2-8") (pp "2*x^3-4*x^2-10*x+12"))
        == "2*x^2+2*x-4"
#guard toChars (ngcdPoly (pp "0") (pp "-2*x")) == "2*x"

/-! ### Level 2: `AzPolynomial (AzPolynomial AzInt)` = `ℤ[x][T]`.

`N l` builds the outer polynomial with ascending `ℤ[x]` coefficients parsed
from `l`; the tower `NormalizedGcd`/`ExactDiv` instances resolve by
typeclass recursion. -/

private def N (l : List String) : AzPolynomial (AzPolynomial AzInt) :=
  normalize ((l.map (fun s => pp s)).toArray)

-- (T−x)(T+x) vs (T+x)²: gcd = T+x (equal degrees, pre-step path)
#guard NormalizedGcd.ngcd (N ["-x^2", "0", "1"]) (N ["x^2", "2*x", "1"])
        == N ["x", "1"]
-- content-only gcd: gcd(2x·T, 4x²) = 2x (constant branch)
#guard NormalizedGcd.ngcd (N ["0", "2*x"]) (N ["4*x^2"]) == N ["2*x"]
-- polynomial content: gcd(x·T + x², x·T) = x (pre-step degenerates to a constant)
#guard NormalizedGcd.ngcd (N ["x^2", "x"]) (N ["0", "x"]) == N ["x"]
-- sign normalization through the tower: gcd(−T−x, T+x) = T+x
#guard NormalizedGcd.ngcd (N ["-x", "-1"]) (N ["x", "1"]) == N ["x", "1"]
-- gcd P 0 = normalize P (unit part of the leading ℤ[x]-coefficient divided out)
#guard NormalizedGcd.ngcd (N ["-x", "-2"]) (N []) == N ["x", "2"]
#guard NormalizedGcd.ngcd (N []) (N []) == N []
-- the tower `ExactDiv` (bundled instance, two levels up from `AzInt`):
-- (T²−x²) /ₑ (T+x) = T−x
#guard Azurite.ExactDiv.exactDiv (N ["-x^2", "0", "1"]) (N ["x", "1"])
        == N ["-x", "1"]

end Tests

end Azurite.AzPolynomial
