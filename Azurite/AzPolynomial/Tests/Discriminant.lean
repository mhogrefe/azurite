/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Discriminant

/-! Tests of `Azurite.AzPolynomial.Discriminant`. -/

namespace Azurite.AzPolynomial

section Tests

/-! #### Over `AzRat` (Field instance → Gauss) -/

-- P = X − 5, single root, disc = empty product = 1.
#guard
  (parseAzPolynomial (R := AzRat) "x-5").get!.discriminantMonic == 1

-- P = X² − 3X + 2 = (X−1)(X−2), disc = (1−2)² = 1.
#guard
  (parseAzPolynomial (R := AzRat) "x^2-3*x+2").get!.discriminantMonic == 1

-- P = X² + 1 (roots ±i), disc = (i − (−i))² = (2i)² = −4.
#guard
  (parseAzPolynomial (R := AzRat) "x^2+1").get!.discriminantMonic == -4

-- P = (X−1)² = X² − 2X + 1 (repeated root), disc = (1−1)² = 0.
#guard
  (parseAzPolynomial (R := AzRat) "x^2-2*x+1").get!.discriminantMonic == 0

-- P = X³ − 6X² + 11X − 6 = (X−1)(X−2)(X−3),
--   disc = (1−2)²(1−3)²(2−3)² = 4.
#guard
  (parseAzPolynomial (R := AzRat) "x^3-6*x^2+11*x-6").get!.discriminantMonic == 4

/-! #### Over `AzInt` (Domain + ExactDiv → Bareiss) -/

#guard
  (parseAzPolynomial (R := AzInt) "x^2-3*x+2").get!.discriminantMonic == 1

#guard
  (parseAzPolynomial (R := AzInt) "x^3-6*x^2+11*x-6").get!.discriminantMonic == 4

-- P = X² + 1 over AzInt: disc = −4.
#guard
  (parseAzPolynomial (R := AzInt) "x^2+1").get!.discriminantMonic == -4

end Tests

end Azurite.AzPolynomial
