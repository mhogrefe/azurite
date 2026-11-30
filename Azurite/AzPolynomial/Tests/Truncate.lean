/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Truncate

/-! Tests of `Azurite.AzPolynomial.Truncate`. -/

namespace Azurite.AzPolynomial

section Tests

-- Basic truncation: drop terms of degree > 2 from `x^5 - x^3 + 2x + 1`
#guard toChars (truncate 2 (parseAzPolynomial (R := AzInt) "x^5-x^3+2*x+1").get!)
  == "2*x+1"

-- Truncating at `i ≥ natDegree` is a no-op.
#guard toChars (truncate 10 (parseAzPolynomial (R := AzInt) "x^3-x+1").get!)
  == "x^3-x+1"

-- Truncating at `i = natDegree` is a no-op.
#guard toChars (truncate 3 (parseAzPolynomial (R := AzInt) "x^3+x^2+x+1").get!)
  == "x^3+x^2+x+1"

-- Truncating the zero polynomial yields zero.
#guard toChars (truncate 5 (0 : AzPolynomial AzInt)) == "0"

-- Renormalization test: `x^4 - x^3` truncated at 3 is `-x^3`.
#guard toChars (truncate 3 (parseAzPolynomial (R := AzInt) "x^4-x^3").get!)
  == "-x^3"

-- Renormalization test: `x^4 - x^3` truncated at 2 is `0`
-- (since `b_0 = b_1 = b_2 = 0`, the leading monomial is dropped entirely).
#guard truncate 2 (parseAzPolynomial (R := AzInt) "x^4-x^3").get!
  == (0 : AzPolynomial AzInt)

-- Truncating at 0 keeps only the constant term.
#guard toChars (truncate 0 (parseAzPolynomial (R := AzInt) "x^3+x^2+x+7").get!)
  == "7"

end Tests

end Azurite.AzPolynomial
