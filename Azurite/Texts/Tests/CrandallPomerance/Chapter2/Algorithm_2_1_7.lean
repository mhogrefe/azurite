/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CrandallPomerance.Chapter2.Algorithm_2_1_7

namespace Azurite

namespace CP

-- the book's classical example shape: x ≡ 2 (3), 3 (5), 2 (7) ↦ 23
#guard garner [3, 5, 7] [2, 3, 2] = 23
-- reentry at the same moduli with fresh residues
#guard garner [3, 5, 7] [1, 2, 3] = 52
-- r = 2, and unreduced inputs agree with their reductions
#guard garner [4, 9] [3, 4] = 31
#guard garner [4, 9] [7, 13] = 31

end CP

end Azurite
