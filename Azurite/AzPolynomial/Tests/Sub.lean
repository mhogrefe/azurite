/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Sub

namespace Azurite.AzPolynomial

variable {R : Type _} [Ring R] [DecidableEq R]

-- Testing the implementation using Integer polynomials
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+1").get! - (parseAzPolynomial (R := AzInt) "x+2").get!) == "x^2-x-1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+x").get! - (parseAzPolynomial (R := AzInt) "x^2+1").get!) == "x-1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2").get! - (parseAzPolynomial (R := AzInt) "x^2").get!) == "0"
#guard toChars ((0 : AzPolynomial AzInt) - (parseAzPolynomial (R := AzInt) "x").get!) == "-x"

end Azurite.AzPolynomial
