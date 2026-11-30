/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.Primality

/-! Tests of `Azurite.AzNat.Prime.Primality`. -/

section Tests

open Azurite Azurite.AzNat

/-- Parse a decimal string into an `AzNat` (exercises the real parse path). -/
private def parse (s : String) : AzNat := (AzNat.parse s).get!

#guard isPrimeNaive (parse "0") == false
#guard isPrimeNaive (parse "1") == false
#guard isPrimeNaive (parse "2") == true
#guard isPrimeNaive (parse "3") == true
#guard isPrimeNaive (parse "4") == false
#guard isPrimeNaive (parse "5") == true
#guard isPrimeNaive (parse "7") == true
#guard isPrimeNaive (parse "9") == false       -- 3·3
#guard isPrimeNaive (parse "15") == false      -- 3·5
#guard isPrimeNaive (parse "17") == true
#guard isPrimeNaive (parse "25") == false      -- 5·5
#guard isPrimeNaive (parse "49") == false      -- 7·7
#guard isPrimeNaive (parse "97") == true
#guard isPrimeNaive (parse "100") == false
#guard isPrimeNaive (parse "221") == false     -- 13·17
#guard isPrimeNaive (parse "7919") == true     -- 1000th prime
#guard isPrimeNaive (parse "7917") == false    -- 3·7·13·29
#guard isPrimeNaive (parse "104729") == true   -- 10000th prime
#guard isPrimeNaive (parse "104730") == false

end Tests
