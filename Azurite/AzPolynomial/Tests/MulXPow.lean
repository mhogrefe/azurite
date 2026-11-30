/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.MulXPow

/-! Tests of `Azurite.AzPolynomial.MulXPow`. -/

namespace Azurite.AzPolynomial

section Tests
variable [DecidableEq R]

-- `(x + 1) * x = x^2 + x`
#guard toChars (mulXPow 1 (parseAzPolynomial (R := AzInt) "x+1").get!)
  == "x^2+x"

-- `(x^2 + 2*x + 3) * x^2 = x^4 + 2*x^3 + 3*x^2`
#guard toChars (mulXPow 2 (parseAzPolynomial (R := AzInt) "x^2+2*x+3").get!)
  == "x^4+2*x^3+3*x^2"

-- Shifting by 0 is a no-op.
#guard toChars (mulXPow 0 (parseAzPolynomial (R := AzInt) "x^3-5*x+7").get!)
  == "x^3-5*x+7"

-- Shifting the zero polynomial yields zero.
#guard toChars (mulXPow 5 (0 : AzPolynomial AzInt)) == "0"

-- Constant `7 * x^3 = 7*x^3`
#guard toChars (mulXPow 3 (parseAzPolynomial (R := AzInt) "7").get!)
  == "7*x^3"

end Tests

end Azurite.AzPolynomial
