/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.Parse

namespace Azurite

#guard (AzInt.parse "0").isSome
#guard (AzInt.parse "123").isSome
#guard (AzInt.parse "-123").isSome
#guard AzInt.parse "-0" = none
#guard AzInt.parse "" = none
#guard (AzInt.parse "0b101").isSome
#guard (AzInt.parse "0x10").isSome
#guard (AzInt.parse "18446744073709551616").isSome  -- 2^64 fits as AzInt
#guard (AzInt.parse "-18446744073709551616").isSome
end Azurite
