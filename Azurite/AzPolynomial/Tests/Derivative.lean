/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Derivative

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [DecidableEq R]

-- Testing: AzInt is CharZero + NoZeroDivisors, so uses the fast path
#guard toChars (derivative (parseAzPolynomial (R := AzInt) "x^3+x").get!) == "3*x^2+1"
#guard toChars (derivative (parseAzPolynomial (R := AzInt) "2*x^2+3*x+5").get!) == "4*x+3"
#guard toChars (derivative (parseAzPolynomial (R := AzInt) "42").get!) == "0"
#guard toChars (derivative (0 : AzPolynomial AzInt)) == "0"
#guard toChars (derivative (parseAzPolynomial (R := AzInt) "x").get!) == "1"
#guard toChars (derivative (parseAzPolynomial (R := AzInt) "x^4").get!) == "4*x^3"

end Azurite.AzPolynomial
