/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.NormLengthMeasure

/-! Tests of `Azurite.AzPolynomial.NormLengthMeasure`. -/

namespace Azurite.AzPolynomial

section Tests

private def pp (s : String) : AzPolynomial AzInt := (parseAzPolynomial s).get!
private def pq (s : String) : AzPolynomial AzRat := (parseAzPolynomial s).get!

-- ∥3x² − 4x + 5∥² = 9 + 16 + 25
#guard normSq (pp "3*x^2-4*x+5") == (AzInt.parse "50").get!

-- Len(3x² − 4x + 5) = 3 + 4 + 5
#guard length (pp "3*x^2-4*x+5") == (AzInt.parse "12").get!

-- Mea(x² − 4) = 1 · 2 · 2 with roots ±2
#guard measure (pp "x^2-4") [(AzInt.parse "2").get!, (AzInt.parse "-2").get!]
    == (AzInt.parse "4").get!

-- roots inside the unit disc contribute 1: Mea(x² − x) = 1
#guard measure (pp "x^2-x") [(AzInt.parse "0").get!, (AzInt.parse "1").get!]
    == (AzInt.parse "1").get!

-- the leading coefficient multiplies: Mea(3x − 6) = 3 · 2
#guard measure (pp "3*x-6") [(AzInt.parse "2").get!] == (AzInt.parse "6").get!

-- Mahler-style: Mea(4x² − 1) = 4 · 1 · 1 with roots ±1/2
#guard measure (pq "4*x^2-1") [(AzRat.parse "1/2").get!, (AzRat.parse "-1/2").get!]
    == (AzRat.parse "4").get!

-- rational coefficients
#guard normSq (pq "x^2-1/2") == (AzRat.parse "5/4").get!
#guard length (pq "x^2-1/2") == (AzRat.parse "3/2").get!

-- zero polynomial
#guard normSq (0 : AzPolynomial AzInt) == 0
#guard length (0 : AzPolynomial AzInt) == 0
#guard measure (0 : AzPolynomial AzInt) [] == 0

end Tests

end Azurite.AzPolynomial
