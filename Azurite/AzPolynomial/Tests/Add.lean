/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Add

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [DecidableEq R]

-- Testing AzInt (uses add via default instance, normalizes same-size cancellation)
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+1").get! + (parseAzPolynomial (R := AzInt) "x+2").get!) == "x^2+x+3"
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2+x").get! + (parseAzPolynomial (R := AzInt) "-x^2+1").get!) == "x+1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x^2").get! + (parseAzPolynomial (R := AzInt) "-x^2").get!) == "0"
#guard toChars ((0 : AzPolynomial AzInt) + (parseAzPolynomial (R := AzInt) "x").get!) == "x"

-- Testing ℕ (uses addNoCancel via high-priority instance, never normalizes)
#guard toChars ((parseAzPolynomial (R := AzNat) "x^2+1").get! + (parseAzPolynomial (R := AzNat) "x+2").get!) == "x^2+x+3"
#guard toChars ((0 : AzPolynomial AzNat) + (parseAzPolynomial (R := AzNat) "x^2+1").get!) == "x^2+1"
#guard toChars ((parseAzPolynomial (R := AzNat) "3").get! + (parseAzPolynomial (R := AzNat) "5").get!) == "8"

end Azurite.AzPolynomial
