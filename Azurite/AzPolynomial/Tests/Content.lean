/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Content

/-! Tests of `Azurite.AzPolynomial.Content`. -/

namespace Azurite.AzPolynomial

section Tests

private def pp (s : String) : AzPolynomial AzInt := (parseAzPolynomial s).get!
private def nn (s : String) : AzNat := (AzNat.parse s).get!

-- cont(6x² − 4x + 10) = 2
#guard content (pp "6*x^2-4*x+10") == nn "2"
-- cont(3x² + 5) = 1 (coprime coefficients)
#guard content (pp "3*x^2+5") == nn "1"
-- cont(−12x³ − 18x) = 6 (sign-independent)
#guard content (pp "-12*x^3-18*x") == nn "6"
-- constant polynomial: cont(−7) = 7
#guard content (pp "-7") == nn "7"
-- zero polynomial: cont(0) = 0
#guard content (pp "0") == nn "0"
-- larger-than-word-size coefficients
#guard content (pp "36893488147419103232*x-55340232221128654848") == nn "18446744073709551616"

end Tests

end Azurite.AzPolynomial
