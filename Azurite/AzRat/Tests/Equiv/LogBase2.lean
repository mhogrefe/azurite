/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Equiv.LogBase2

open Real

namespace Azurite.AzRat

-- Computational sanity checks.
#guard (floorLogBase2Abs <$> parse "1/3") == some (-2)
#guard (floorLogBase2Abs <$> parse "1/8") == some (-3)
#guard (floorLogBase2Abs <$> parse "-22/7") == some 1
#guard (floorLogBase2Abs <$> parse "100") == some 6
#guard (ceilingLogBase2Abs <$> parse "1/3") == some (-1)
#guard (ceilingLogBase2Abs <$> parse "22/7") == some 2
#guard (ceilingLogBase2Abs <$> parse "100") == some 7
#guard (ceilingLogBase2Abs <$> parse "-4294967297") == some 33

end Azurite.AzRat
