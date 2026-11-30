/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Pow

/-! Tests of `Azurite.AzNat.Pow`. -/

namespace Azurite.AzNat

section Tests

#guard AzNat.toString ((AzNat.ofNat 3).pow 4) == "81"
#guard AzNat.toString ((AzNat.ofNat 2).pow 10) == "1024"
#guard AzNat.toString ((AzNat.ofNat 7).pow 0) == "1"
#guard AzNat.toString ((AzNat.ofNat 7).pow 1) == "7"
#guard AzNat.toString ((AzNat.ofNat 5).pow 3) == "125"
#guard AzNat.toString ((AzNat.ofNat 2).pow 64) == "18446744073709551616"
-- huge targets (48- and 302-digit numerals): kept as algorithm-level equality
-- against `AzNat.ofNat`, for readability, rather than a giant string literal
#guard (AzNat.ofNat 3).pow 100 = AzNat.ofNat (3 ^ 100)
#guard (AzNat.ofNat 2).pow 1000 = AzNat.ofNat (2 ^ 1000)

-- The sliding-window and binary algorithms agree across a range of exponents.
#guard (List.range 60).all (fun n => (AzNat.ofNat 3).pow n = (AzNat.ofNat 3).powBinary n)
#guard (List.range 40).all (fun n => (AzNat.ofNat 12345).pow n = (AzNat.ofNat 12345).powBinary n)

end Tests

end Azurite.AzNat
