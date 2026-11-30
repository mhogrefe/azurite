/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.Pow

/-! Tests of `Azurite.AzInt.Pow`. -/

namespace Azurite.AzInt

section Tests

#guard toString ((Int64.toAzInt 2).pow 10) == "1024"
#guard toString ((Int64.toAzInt (-2)).pow 10) == "1024"
#guard toString ((Int64.toAzInt (-2)).pow 11) == "-2048"
#guard toString ((Int64.toAzInt (-3)).pow 3) == "-27"
#guard toString ((Int64.toAzInt (-7)).pow 2) == "49"
#guard toString ((Int64.toAzInt (-5)).pow 0) == "1"
#guard toString ((Int64.toAzInt 0).pow 5) == "0"
#guard toString ((Int64.toAzInt 0).pow 0) == "1"
#guard toString ((Int64.toAzInt (-2)).pow 30) == "1073741824"

end Tests

end Azurite.AzInt
