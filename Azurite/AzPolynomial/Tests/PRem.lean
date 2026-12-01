/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.PRem

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R]

/-! ### Tests over `AzInt` -/

-- `(x^2 + 1)` mod `(x + 1)`:
--   Euclidean division in AzRat gives remainder 2.
--   d = pRemExp = smallestEvenGe(2 - 1 + 1) = smallestEvenGe(2) = 2.
--   b = 1, so b^d * P = P, and the remainder is the same as the normal one: 2.
#guard toChars (pRem (parseAzPolynomial (R := AzInt) "x^2+1").get!
             (parseAzPolynomial (R := AzInt) "x+1").get!)
  == "2"

-- `(2*x^2 + 3*x + 1)` mod `(2*x + 1)`:
--   d = smallestEvenGe(2 - 1 + 1) = 2. b = 2. b^d * P = 4 * P.
--   4*P = (4x + 4)*(2x + 1), so remainder = 0.
#guard toChars (pRem (parseAzPolynomial (R := AzInt) "2*x^2+3*x+1").get!
             (parseAzPolynomial (R := AzInt) "2*x+1").get!)
  == "0"

-- `(x^3 + 1)` mod `(2*x^2 + 3*x + 1)`:
--   d = smallestEvenGe(3 - 2 + 1) = 2. b = 2.
--   4*(x^3 + 1) = (2x - 3)*(2x^2 + 3x + 1) + (7x + 7).
#guard toChars (pRem (parseAzPolynomial (R := AzInt) "x^3+1").get!
             (parseAzPolynomial (R := AzInt) "2*x^2+3*x+1").get!)
  == "7*x+7"

-- deg P < deg Q ⇒ pRem = P (with d = 0).
#guard toChars (pRem (parseAzPolynomial (R := AzInt) "x+1").get!
             (parseAzPolynomial (R := AzInt) "x^2+1").get!)
  == "x+1"

-- P = 0: pseudo-remainder is 0.
#guard toChars (pRem (0 : AzPolynomial AzInt) (parseAzPolynomial (R := AzInt) "x+1").get!)
  == "0"

-- Q = 0: by convention return P.
#guard toChars (pRem (parseAzPolynomial (R := AzInt) "x+1").get! (0 : AzPolynomial AzInt))
  == "x+1"

-- Exponent computations:
#guard pRemExp (parseAzPolynomial (R := AzInt) "x^3+1").get!
               (parseAzPolynomial (R := AzInt) "x+1").get! == 4 -- smallestEvenGe 3 = 4
#guard pRemExp (parseAzPolynomial (R := AzInt) "x^2+1").get!
               (parseAzPolynomial (R := AzInt) "x+1").get! == 2 -- smallestEvenGe 2 = 2
#guard pRemExp (parseAzPolynomial (R := AzInt) "x").get!
               (parseAzPolynomial (R := AzInt) "x^2+1").get! == 0 -- deg P < deg Q

end Azurite.AzPolynomial
