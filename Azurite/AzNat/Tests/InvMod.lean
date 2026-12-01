/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.InvMod

namespace Azurite

namespace AzNat

#guard invMod (ofNat 3) (ofNat 7) == ofNat 5
#guard invMod (ofNat 10) (ofNat 17) == ofNat 12
#guard invMod (ofNat 1) (ofNat 2) == ofNat 1

end AzNat

end Azurite
