/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.SMul

namespace Azurite.AzPolynomial

variable {R S : Type _} [Semiring R] [SMulZeroClass S R] [DecidableEq R]

-- Testing the implementation using Integer polynomials
#guard toChars ((2 : AzInt) • (parseAzPolynomial (R := AzInt) "x^2+1").get!) == "2*x^2+2"
#guard toChars ((-1 : AzInt) • (parseAzPolynomial (R := AzInt) "x^2+x").get!) == "-x^2-x"
#guard toChars ((0 : AzInt) • (parseAzPolynomial (R := AzInt) "x^2+1").get!) == "0"

end Azurite.AzPolynomial
