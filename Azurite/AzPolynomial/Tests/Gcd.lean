/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Gcd

/-! Tests of `Azurite.AzPolynomial.Gcd`. -/

namespace Azurite.AzPolynomial

section Tests

private def pp (s : String) : AzPolynomial AzInt := (parseAzPolynomial s).get!
private def pq (s : String) : AzPolynomial AzRat := (parseAzPolynomial s).get!

/- Test inputs.
`P₁ = (X−1)(X+2)²` and `Q₁ = (X−1)(X+2)(X−3)`: equal degrees, exercising the
`p = q` pre-step; `gcd = (X−1)(X+2) = X²+X−2` and the gcd-free part of `P₁`
with respect to `Q₁` is `X+2`.
`P₂ = (X−1)³(X+1)` and `Q₂ = (X−1)²(X+5)`: higher multiplicity;
`gcd = (X−1)² = X²−2X+1` and the gcd-free part is `(X−1)(X+1) = X²−1`. -/
private def P₁ : AzPolynomial AzInt := pp "x^3+3*x^2-4"
private def Q₁ : AzPolynomial AzInt := pp "x^3-2*x^2-5*x+6"
private def P₂ : AzPolynomial AzInt := pp "x^4-2*x^3+2*x-1"
private def Q₂ : AzPolynomial AzInt := pp "x^3+3*x^2-9*x+5"

-- ── Algorithm 10.1, `ℤ`-normalized outputs (`a_p·sResP_j/s_j`,
--    `a_p·sResV_{j−1}/lcof`) ──
#guard (let (g, f) := gcdGcdFreePartInt P₁ Q₁; toChars g == "x^2+x-2" && toChars f == "x+2")
-- the leading coefficient `a_p = 2` enters both outputs
#guard (let (g, f) := gcdGcdFreePartInt (pp "2*x^3+6*x^2-8") Q₁; toChars g == "2*x^2+2*x-4" && toChars f == "2*x+4")
#guard (let (g, f) := gcdGcdFreePartInt P₂ Q₂; toChars g == "x^2-2*x+1" && toChars f == "x^2-1")
-- coprime: constant gcd, gcd-free part `= P`
#guard (let (g, f) := gcdGcdFreePartInt (pp "x^2+1") (pp "x-1"); toChars g == "1" && toChars f == "x^2+1")
-- degenerate: zero and proportional inputs
#guard (let (g, f) := gcdGcdFreePartInt (pp "x^2+1") (pp "0"); toChars g == "x^2+1" && toChars f == "1")
#guard (let (g, f) := gcdGcdFreePartInt (pp "3*x^2+3") (pp "x^2+1"); toChars g == "3*x^2+3" && toChars f == "1")

-- ── Algorithm 10.1, generic-domain branch: raw subresultant outputs,
--    proportional to the normalized ones (`−5(X²+X−2)`, `−5(X+2)`) ──
#guard (let (g, f) := gcdGcdFreePartRaw P₁ Q₁; toChars g == "-5*x^2-5*x+10" && toChars f == "-5*x-10")

-- ── gcd only, via the non-extended Algorithm 8.21 ──
#guard toChars (gcdSubresultant P₁ Q₁) == "-5*x^2-5*x+10"
#guard toChars (gcdSubresultant (pp "x^2+1") (pp "x-1")) == "-2"

-- ── `gcdNormalizedInt`: exactly Mathlib's normalized `ℤ[X]` gcd ──
-- primitive part independent of input scaling; content gcd reinstated
#guard toChars (gcdNormalizedInt P₁ Q₁) == "x^2+x-2"
#guard toChars (gcdNormalizedInt (pp "2*x^3+6*x^2-8") Q₁) == "x^2+x-2"
#guard toChars (gcdNormalizedInt (pp "2*x^3+6*x^2-8") (pp "2*x^3-4*x^2-10*x+12"))
        == "2*x^2+2*x-4"
-- proportional and constant arguments: `gcd(2X+2, 4X+4) = 2X+2`,
-- `gcd(−3X−3, 6) = 3`
#guard toChars (gcdNormalizedInt (pp "2*x+2") (pp "4*x+4")) == "2*x+2"
#guard toChars (gcdNormalizedInt (pp "-3*x-3") (pp "6")) == "3"
-- zero conventions and sign normalization; swapped degrees
#guard toChars (gcdNormalizedInt (pp "0") (pp "-2*x")) == "2*x"
#guard toChars (gcdNormalizedInt (pp "0") (pp "0")) == "0"
#guard toChars (gcdNormalizedInt (pp "x-1") (pp "x^2-1")) == "x-1"

-- ── `gcdMonic`: exactly Mathlib's monic `K[X]` gcd (over `AzRat`) ──
#guard toChars (gcdMonic (pq "2*x^2+2*x-4") (pq "x^2+3*x+2")) == "x+2"
#guard toChars (gcdMonic (pq "x^3+3*x^2-4") (pq "x^3-2*x^2-5*x+6")) == "x^2+x-2"
#guard toChars (gcdMonic (pq "0") (pq "2*x+4")) == "x+2"
#guard toChars (gcdMonic (pq "0") (pq "0")) == "0"

-- ── the `GcdImpl` typeclass: uniform `gcd`/`gcdGcdFreePart`, dispatched by
--    coefficient type; the pair is the canonical `(g, P/g)` ──
#guard toChars (gcd P₁ Q₁) == "x^2+x-2"
#guard toChars (gcd (pq "x^3+3*x^2-4") (pq "x^3-2*x^2-5*x+6")) == "x^2+x-2"
#guard (let (g, f) := gcdGcdFreePart P₁ Q₁; toChars g == "x^2+x-2" && toChars f == "x+2")
-- content-scaled `P`: the canonical free part keeps `P`'s content
#guard (let (g, f) := gcdGcdFreePart (pp "2*x^3+6*x^2-8") Q₁; toChars g == "x^2+x-2" && toChars f == "2*x+4")
-- field: monic gcd, free part carries `P`'s leading coefficient
#guard (let (g, f) := gcdGcdFreePart (pq "2*x^2+2*x-4") (pq "x^2+3*x+2"); toChars g == "x+2" && toChars f == "2*x-2")
-- zero conventions: `gcd P 0 = normalize P` with unit free part
#guard (let (g, f) := gcdGcdFreePart (pp "0") (pp "0"); toChars g == "0" && toChars f == "0")
#guard (let (g, f) := gcdGcdFreePart (pp "-2*x") (pp "0"); toChars g == "2*x" && toChars f == "-1")

/-! Predicates. -/

-- coprimality over `AzInt` (`ℚ[X]`-sense) and over `AzRat`
#guard coprime (pp "x^2+1") (pp "x-1") == true
#guard coprime P₁ Q₁ == false                        -- share `(X−1)(X+2)`
#guard coprime (pp "x^2+x") (pp "x^2+x") == false
#guard coprime (pq "x^2+1/2") (pq "x-1/3") == true   -- works over `AzRat` too
#guard coprime (pq "x^2-1") (pq "2*x-2") == false
-- equal degrees (pre-step); proportional pair; constants; zero
#guard coprime (pp "x^2+1") (pp "x^2-1") == true
#guard coprime (pp "2*x") (pp "2") == true
#guard coprime (pp "2*x+2") (pp "3*x+3") == false    -- proportional: preStep = 0
#guard coprime (pp "5") (pp "x^17-3") == true
#guard coprime (pp "0") (pp "7") == true
#guard coprime (pp "0") (pp "x+1") == false
#guard coprime (pp "0") (pp "0") == false
-- squarefreeness (separability)
#guard isSquarefree (pp "x^2-1") == true
#guard isSquarefree (pp "x^2-2*x+1") == false        -- `(X−1)²`
#guard isSquarefree P₂ == false                      -- `(X−1)³(X+1)`
#guard isSquarefree (pp "x^3-x") == true
#guard isSquarefree (pq "x^2-1/4") == true
#guard isSquarefree (pq "4*x^2-4*x+1") == false      -- `(2X−1)²`
#guard isSquarefree (pp "42") == true                -- nonzero constant
#guard isSquarefree (0 : AzPolynomial AzInt) == false
-- primitivity
#guard isPrimitive (pp "3*x^2+2*x+5") == true
#guard isPrimitive (pp "6*x^2+4*x+10") == false      -- content 2
#guard isPrimitive (pp "-x-7") == true
#guard isPrimitive (0 : AzPolynomial AzInt) == false
#guard isPrimitive (pq "2*x+4") == true              -- any nonzero over a field
#guard isPrimitive (0 : AzPolynomial AzRat) == false

end Tests

end Azurite.AzPolynomial
