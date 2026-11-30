/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Equiv.Prime.Pratt

/-! Tests of `Azurite.AzNat.Equiv.Prime.Pratt`. -/

section Tests

open Azurite Azurite.AzNat

-- proven primes, generated at runtime: the value carries `Nat.Prime`
#guard ((findProvenPrime 16 0 64 3).map (fun s => s.val.toNat))
  == some 2424833                       -- 37·2^16 + 1
#guard ((findProvenPrime 61 0 64 3).map (fun s => s.val.toNat))
  == some 122209679488325779457         -- 53·2^61 + 1
-- a 128-bit proven prime (k = 1171; the search scans ~600 candidates)
#guard (findProvenPrime 128 0 1024 3).isSome

end Tests
