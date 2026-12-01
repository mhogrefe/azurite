/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Instances

namespace Azurite

#guard ((2 : AzRat) + 3).toString == "5"
#guard ((1 : AzRat) / 3 - 1 / 2).toString == "-1/6"
#guard ((-6 : AzRat) * (2 / 3)).toString == "-4"
#guard ((2 / 3 : AzRat) ^ 2).toString == "4/9"
#guard ((2 / 3 : AzRat) ^ (-2 : ℤ)).toString == "9/4"
#guard ((-1 / 2 : AzRat) ^ (-3 : ℤ)).toString == "-8"
#guard ((3 : ℕ) • (1 / 2 : AzRat)).toString == "3/2"
#guard ((-2 : ℤ) • (1 / 3 : AzRat)).toString == "-2/3"
#guard (((3 / 4 : ℚ) : AzRat)).toString == "3/4"
#guard ((-22 : ℤ) : AzRat).toString == "-22"
#guard (|(-5 : AzRat) / 2|).toString == "5/2"

end Azurite
