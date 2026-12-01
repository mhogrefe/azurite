/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CohenLenstra.Impl_5_1

namespace Azurite

namespace CL

-- With `c_{p^k} = p^k`, `w(13) = 2² + 3 = 7` and `w(7) = 2 + 3 = 5`.
#guard qCost (fun p k => p ^ k) 13 = 7
#guard qCost (fun p k => p ^ k) 7 = 5
#guard qCost (fun p k => p ^ k) 2 = 0

-- The primes of the Fortran `t = 55440` are `2, 3, 5, 7, 11`, so the
-- standing assumption `v_p(f⁻f⁺) = v_p(n² − 1)` needs `B ≥ 11`.
#guard Nat.primeFactorsList 55440 = [2, 2, 2, 2, 3, 3, 5, 7, 11]

end CL

end Azurite
