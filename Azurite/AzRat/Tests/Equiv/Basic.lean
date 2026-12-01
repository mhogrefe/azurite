/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Equiv.Basic

namespace Azurite.AzRat

-- `ofRat` computes (string-anchored via `toString`/`parse`; the `toRat`
-- direction is covered by the round-trip theorems above).
#guard (ofRat (3 / 4)).toString == "3/4"
#guard (ofRat (-7 / 12)).toString == "-7/12"
#guard (ofRat 0).toString == "0"
#guard (ofRat 5).toString == "5"
#guard parse ((ofRat (-2 / 9)).toString) == some (ofRat (-2 / 9))

end Azurite.AzRat
