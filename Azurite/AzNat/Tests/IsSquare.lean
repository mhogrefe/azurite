/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.IsSquare

/-! Tests of `Azurite.AzNat.IsSquare`. -/

section Tests

open Azurite Azurite.AzNat

private def parse' (s : String) : AzNat := (AzNat.parse s).get!

#guard isSquare (parse' "0") == true
#guard isSquare (parse' "1") == true
#guard isSquare (parse' "4") == true
#guard isSquare (parse' "144") == true
#guard isSquare (parse' "2") == false
#guard isSquare (parse' "3") == false
#guard isSquare (parse' "5") == false

-- residues that PASS the mod-256 filter but fail the exact fallback
#guard isSquare (parse' "17") == false
#guard isSquare (parse' "257") == false

-- multi-limb: 10²⁴ = (10¹²)², and its neighbors
#guard isSquare (parse' "1000000000000000000000000") == true
#guard isSquare (parse' "1000000000000000000000001") == false
#guard isSquare (parse' "999999999999999999999999") == false

-- a 40-digit square: (12345678901234567890)²
#guard isSquare (parse' "152415787532388367501905199875019052100") == true
#guard isSquare (parse' "152415787532388367501905199875019052101") == false

end Tests
