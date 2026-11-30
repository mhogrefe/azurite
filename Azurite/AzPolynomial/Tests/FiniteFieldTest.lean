/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.FiniteFieldTest

/-! Tests of `Azurite.AzPolynomial.FiniteFieldTest`. -/

section Tests

open Azurite Azurite.AzPolynomial

-- `3` proven prime through a random `GF(9)` certificate
#guard finiteFieldTest (AzNat.ofNat 3) 2 (AzNat.ofNat 8)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 2] 50 0 == some true

-- `7` proven prime through a random `GF(49)` certificate
#guard finiteFieldTest (AzNat.ofNat 7) 2 (AzNat.ofNat 48)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 2,
   AzNat.ofNat 3] 50 0 == some true

-- `15` proven composite (a random witness fails the Fermat check)
#guard finiteFieldTest (AzNat.ofNat 15) 1 (AzNat.ofNat 14)
  [AzNat.ofNat 2, AzNat.ofNat 7] 50 0 == some false

-- the base-2 pseudoprime `341 = 11·31`: a random witness betrays it
#guard finiteFieldTest (AzNat.ofNat 341) 1 (AzNat.ofNat 340)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 5, AzNat.ofNat 17]
  50 0 == some false

-- invalid certificate data is never conclusive
#guard finiteFieldTest (AzNat.ofNat 5) 1 (AzNat.ofNat 3)
  [AzNat.ofNat 3] 50 0 == none

end Tests
