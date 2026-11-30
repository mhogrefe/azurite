/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.Gcd

/-! Tests of `Azurite.AzMvPolynomial.Gcd`. -/

namespace Azurite

section Tests

private instance fact1Le26 : Fact (1 ≤ 26) := ⟨by omega⟩
private instance fact2Le26 : Fact (2 ≤ 26) := ⟨by omega⟩
private instance fact3Le26 : Fact (3 ≤ 26) := ⟨by omega⟩

/-- Parse a 1-variable (`x`) integer polynomial. -/
private def p1 (s : String) : AzMvPolynomial 1 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 1) s).getD 0
/-- Parse a 2-variable (`x`, `y`) integer polynomial. -/
private def p2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 2) s).getD 0
/-- Parse a 3-variable (`x`, `y`, `z`) integer polynomial. -/
private def p3 (s : String) : AzMvPolynomial 3 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 3) s).getD 0

/-- Render the gcd of two parsed 2-variable polynomials. -/
private def g2 (p q : String) : String :=
  (AzMvPolynomial.gcd (p2 p) (p2 q)).toStrWith (XyzVar 2)

-- gcd((x−y)(x+y), (x+y)²) = x+y (equal x-degrees: pre-step path)
#guard g2 "x^2-y^2" "x^2+2*x*y+y^2" == "x+y"
-- monomials with content: gcd(2xy, 4x²) = 2x
#guard g2 "2*x*y" "4*x^2" == "2*x"
-- content-only gcd (no common variable part): gcd(6x, 4y) = 2
#guard g2 "6*x" "4*y" == "2"
-- coprime pair: gcd(x+1, y+1) = 1
#guard g2 "x+1" "y+1" == "1"
-- equal inputs: gcd(P, P) = normalized P (content kept)
#guard g2 "2*x+2*y" "2*x+2*y" == "2*x+2*y"
-- sign normalization: gcd(−x−y, x+y) = x+y (positively normalized)
#guard g2 "-x-y" "x+y" == "x+y"
-- content × primitive both nontrivial: gcd(4(x−y)(x+y), 6(x+y)²) = 2(x+y)
#guard g2 "4*x^2-4*y^2" "6*x^2+12*x*y+6*y^2" == "2*x+2*y"
-- equal x-degrees with non-proportional leading coefficients
#guard g2 "x^2+x*y" "x^2-y^2" == "x+y"
-- gcd P 0 = normalized P; gcd 0 0 = 0
#guard g2 "-2*x-4*y" "0" == "2*x+4*y"
#guard g2 "0" "0" == "0"
-- three variables: gcd((x+y+z)(x−z), (x+y+z)(y+z)) = x+y+z
#guard (AzMvPolynomial.gcd (p3 "x^2+x*y-y*z-z^2")
        (p3 "x*y+x*z+y^2+2*y*z+z^2")).toStrWith (XyzVar 3) == "x+y+z"
-- one variable: agrees with the univariate normalized gcd
#guard (AzMvPolynomial.gcd (p1 "x^2-1") (p1 "x^2+2*x+1")).toStrWith (XyzVar 1)
        == "x+1"
-- zero variables: the `AzInt` collapse
#guard AzMvPolynomial.gcd
        (AzMvPolynomial.C (-6 : AzInt) : AzMvPolynomial 0 AzInt .Degrevlex)
        (AzMvPolynomial.C (4 : AzInt))
        == AzMvPolynomial.C (2 : AzInt)
-- boundary conversions round-trip
#guard AzMvPolynomial.ofNested 2 (AzMvPolynomial.toNested 2
        (p2 "3*x^2*y-2*x+5")) == p2 "3*x^2*y-2*x+5"
#guard AzMvPolynomial.ofNested 3 (AzMvPolynomial.toNested 3
        (p3 "x*y*z-7*z^3+y")) == p3 "x*y*z-7*z^3+y"

/-! Normalized representative; gcd symmetry sanity. -/

#guard (AzMvPolynomial.normalized (p2 "-2*x-4*y")).toStrWith (XyzVar 2)
        == "2*x+4*y"
#guard (AzMvPolynomial.normalized (p2 "0")).toStrWith (XyzVar 2) == "0"
#guard AzMvPolynomial.gcd (p2 "2*x*y") (p2 "4*x^2")
        == AzMvPolynomial.gcd (p2 "4*x^2") (p2 "2*x*y")

/-! Content and primitive part (with respect to `x`; the content's
variables shift down, so the old `y` prints as `x` via `XyzVar 1`). -/

-- cont(6x² + 4xy) = 2, pp = 3x² + 2xy
#guard (AzMvPolynomial.content (p2 "6*x^2+4*x*y")).toStrWith (XyzVar 1) == "2"
#guard (AzMvPolynomial.primitivePart (p2 "6*x^2+4*x*y")).toStrWith (XyzVar 2)
        == "3*x^2+2*x*y"
-- polynomial content: cont(2xy + 4y²) = 2y (prints as `2*x` after the shift)
#guard (AzMvPolynomial.content (p2 "2*x*y+4*y^2")).toStrWith (XyzVar 1)
        == "2*x"
#guard (AzMvPolynomial.primitivePart (p2 "2*x*y+4*y^2")).toStrWith (XyzVar 2)
        == "x+2*y"
-- sign-keeping primitive part: cont(−2x − 4y) = 2, pp = −x − 2y
#guard (AzMvPolynomial.content (p2 "-2*x-4*y")).toStrWith (XyzVar 1) == "2"
#guard (AzMvPolynomial.primitivePart (p2 "-2*x-4*y")).toStrWith (XyzVar 2)
        == "-x-2*y"
-- constants and zero
#guard (AzMvPolynomial.content (p2 "5")).toStrWith (XyzVar 1) == "5"
#guard (AzMvPolynomial.content (p2 "0")).toStrWith (XyzVar 1) == "0"
#guard (AzMvPolynomial.primitivePart (p2 "0")).toStrWith (XyzVar 2) == "0"

/-! Primitivity. -/

#guard AzMvPolynomial.isPrimitive (p2 "3*x+2*y") == true
#guard AzMvPolynomial.isPrimitive (p2 "6*x+4*y") == false      -- content 2
#guard AzMvPolynomial.isPrimitive (p2 "-x-y") == true          -- content 1
#guard AzMvPolynomial.isPrimitive (p2 "0") == false

/-! Coprimality (fraction-field sense: shared content is a unit over ℚ). -/

#guard AzMvPolynomial.coprime (p2 "x+1") (p2 "y+1") == true
#guard AzMvPolynomial.coprime (p2 "2*x") (p2 "2*y") == true    -- content 2 is a unit over ℚ
#guard AzMvPolynomial.coprime (p2 "2*x") (p2 "2") == true
#guard AzMvPolynomial.coprime (p2 "x*y") (p2 "x+y") == true
-- a shared factor of positive degree still makes them non-coprime
#guard AzMvPolynomial.coprime (p2 "x^2-y^2") (p2 "x^2+2*x*y+y^2") == false
#guard AzMvPolynomial.coprime (p2 "x*y") (p2 "x") == false
-- zero handling matches the univariate test
#guard AzMvPolynomial.coprime (p2 "0") (p2 "5") == true
#guard AzMvPolynomial.coprime (p2 "0") (p2 "x") == false
#guard AzMvPolynomial.coprime (p2 "0") (p2 "0") == false

/-! Gcd and gcd-free part: the canonical pair `(g, P/g)`. -/

#guard (let (g, f) := AzMvPolynomial.gcdGcdFreePart
          (p2 "x^2-y^2") (p2 "x^2+2*x*y+y^2");
        g.toStrWith (XyzVar 2) == "x+y" && f.toStrWith (XyzVar 2) == "x-y")
-- content-scaled: the free part keeps `P`'s remaining content and sign
#guard (let (g, f) := AzMvPolynomial.gcdGcdFreePart
          (p2 "4*x^2-4*y^2") (p2 "6*x^2+12*x*y+6*y^2");
        g.toStrWith (XyzVar 2) == "2*x+2*y"
          && f.toStrWith (XyzVar 2) == "2*x-2*y")
-- gcd P 0 = normalized P, free part carries the unit: (−2x)/(2x) = −1
#guard (let (g, f) := AzMvPolynomial.gcdGcdFreePart (p2 "-2*x") (p2 "0");
        g.toStrWith (XyzVar 2) == "2*x" && f.toStrWith (XyzVar 2) == "-1")
#guard (let (g, f) := AzMvPolynomial.gcdGcdFreePart (p2 "0") (p2 "0");
        g.toStrWith (XyzVar 2) == "0" && f.toStrWith (XyzVar 2) == "0")

/-! Squarefreeness (gradient-gcd is a nonzero constant; content ignored). -/

#guard AzMvPolynomial.isSquarefree (p2 "x^2-y^2") == true
#guard AzMvPolynomial.isSquarefree (p2 "x*y+1") == true
#guard AzMvPolynomial.isSquarefree (p2 "5") == true              -- nonzero constant
#guard AzMvPolynomial.isSquarefree (p2 "4*x") == true            -- content 4 is a unit over ℚ
#guard AzMvPolynomial.isSquarefree (p2 "x^2") == false           -- perfect square
#guard AzMvPolynomial.isSquarefree (p2 "x^2+2*x*y+y^2") == false -- (x+y)²
#guard AzMvPolynomial.isSquarefree (p2 "x^2*y") == false         -- square factor x²
#guard AzMvPolynomial.isSquarefree (p2 "0") == false
-- n = 1 agrees with the univariate test
#guard AzMvPolynomial.isSquarefree (p1 "x^2-1") == true
#guard AzMvPolynomial.isSquarefree (p1 "x^2-2*x+1") == false     -- (x-1)²

/-! Lifting a univariate polynomial into `AzMvPolynomial` (via variable `x`)
preserves coprimality (`coprime_toAzMvPolynomial`). -/

private def up (s : String) : AzPolynomial AzInt :=
  (AzPolynomial.parseAzPolynomial s).getD 0
private def lift2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (up s).toAzMvPolynomial (0 : Fin 2) .Degrevlex

-- coprime univariate ⟺ coprime lifts, on the same inputs
#guard AzMvPolynomial.coprime (lift2 "x^2+1") (lift2 "x-1")
        == AzPolynomial.coprime (up "x^2+1") (up "x-1")           -- true = true
#guard AzMvPolynomial.coprime (lift2 "x^2-1") (lift2 "x-1")
        == AzPolynomial.coprime (up "x^2-1") (up "x-1")           -- false = false (share x−1)
#guard AzMvPolynomial.coprime (lift2 "2*x") (lift2 "2")
        == AzPolynomial.coprime (up "2*x") (up "2")               -- true = true (content cleared)
#guard AzMvPolynomial.coprime (lift2 "6*x^2-6") (lift2 "4*x-4")
        == AzPolynomial.coprime (up "6*x^2-6") (up "4*x-4")       -- false = false (share x−1)
-- and the concrete values
#guard AzMvPolynomial.coprime (lift2 "x^2+1") (lift2 "x-1") == true
#guard AzMvPolynomial.coprime (lift2 "x^2-1") (lift2 "x-1") == false

end Tests

end Azurite
