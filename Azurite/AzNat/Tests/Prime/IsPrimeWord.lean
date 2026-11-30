/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.IsPrimeWord

/-! Tests of `Azurite.AzNat.Prime.IsPrimeWord`. -/

section Tests

open Azurite.AzNat

#guard isPrimeWord 0 == some false && isPrimeWord 1 == some false && isPrimeWord 2 == some true
#guard isPrimeWord 3 == some true && isPrimeWord 4 == some false && isPrimeWord 9 == some false
#guard isPrimeWord 25 == some false && isPrimeWord 97 == some true
#guard isPrimeWord 4294967291 == some true     -- the largest prime below 2^32
#guard isPrimeWord 4294836225 == some false    -- 65535²
#guard isPrimeWord 4294049777 == some false    -- 65521 · 65537
#guard isPrimeWord 4294967295 == some false && isPrimeWord 4294967296 == none
#guard ((List.range 100).filter fun k => isPrimeWord k.toUInt64 == some true) ==
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

end Tests
