/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.Reciprocal

namespace UInt64

#guard reciprocalTable.size = 256
#guard reciprocalTable[0]! = 2045     -- d_9 = 256
#guard reciprocalTable[255]! = 1024   -- d_9 = 511

end UInt64
