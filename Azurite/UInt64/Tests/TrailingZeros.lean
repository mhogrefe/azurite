/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.UInt64.TrailingZeros

namespace UInt64

#guard trailingZeros 1 = 0
#guard trailingZeros 2 = 1
#guard trailingZeros 96 = 5
#guard trailingZeros 0xFFFFFFFFFFFFFFFF = 0
#guard trailingZeros 0xFFFFFFFFFFFFFFFE = 1
#guard trailingZeros 0x8000000000000000 = 63
#guard trailingZeros 0x0123456780000000 = 31

end UInt64
