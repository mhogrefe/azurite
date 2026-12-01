/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CohenLenstra.Impl_6_1

namespace Azurite

namespace CL

open Polynomial Finset

-- `p^k = 4`, `m = 2`: `(−1, 0)` is `ζ² = −1`, so `h = 2` (the paper's `h = l` would give `0`);
-- `(0, 1)` is `ζ`; `(1, 1)` is no power of `ζ`.
#guard findH (R := ℤ) 2 2 (fun i => if i = 0 then -1 else 0) = some 2
#guard findH (R := ℤ) 2 2 (fun i => if i = 1 then 1 else 0) = some 1
#guard findH (R := ℤ) 2 2 (fun i => if i < 2 then 1 else 0) = none
-- `p^k = 9`, `m = 6`: `−1` at positions `1, 4` is `ζ^(1 + 6) = ζ^7`.
#guard findH (R := ℤ) 3 2 (fun i => if i = 1 ∨ i = 4 then -1 else 0) = some 7

end CL

end Azurite
