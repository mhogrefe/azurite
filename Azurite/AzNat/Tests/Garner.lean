/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Garner

/-! Tests of `Azurite.AzNat.Garner`. -/

namespace Azurite

namespace AzNat

section Tests

private def parse' (s : String) : AzNat := (AzNat.parse s).get!

-- the classical example: x ≡ 2 (3), 3 (5), 2 (7) ↦ 23, and a reentry
#guard (garner [ofNat 3, ofNat 5, ofNat 7]
  [ofNat 2, ofNat 3, ofNat 2]).toString == "23"
#guard (garner [ofNat 3, ofNat 5, ofNat 7]
  [ofNat 1, ofNat 2, ofNat 3]).toString == "52"
-- multi-limb moduli: 2^67 and 2^67 − 1 are coprime (consecutive)
#guard (garner [parse' "147573952589676412928", parse' "147573952589676412927"]
    [parse' "5", parse' "7"]) % parse' "147573952589676412928" == ofNat 5
#guard (garner [parse' "147573952589676412928", parse' "147573952589676412927"]
    [parse' "5", parse' "7"]) % parse' "147573952589676412927" == ofNat 7

end Tests

end AzNat

end Azurite
