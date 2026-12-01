/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Equiv.Conversion

-- The conversions compute (string-anchored via `AzRat.toString`).
#guard (Azurite.AzNat.ofNat 7).toAzRat.toString == "7"
#guard (Azurite.AzInt.ofInt (-5)).toAzRat.toString == "-5"
#guard (200 : UInt8).toAzRat.toString == "200"
#guard (-13 : Int64).toAzRat.toString == "-13"
