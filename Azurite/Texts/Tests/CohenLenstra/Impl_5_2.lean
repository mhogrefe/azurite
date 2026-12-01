/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CohenLenstra.Impl_5_2

namespace Azurite

namespace CL

/-! Sanity guards (interpreter): `n = 1000003`, `B = 11` (so `F = 24`,
the `11`-smooth part of `n² − 1 = 2³·3·…`), `t = 60` with its `q`-primes
`{2, 3, 5, 7, 11, 13, 31, 61}`, `c_{p^k} = p^k`, `c_ftd = 1`: the
selection picks `t' = 12`, `s₁ = 2^(2+3−1)·3^(1+1) = 144`, `s̄₂ = {13}`,
so `s = 144·13 = 1872 > n^(1/2) ≈ 1000`; for `t' = 60` alone the greedy
pruning leaves `s̄₂ = {5}`.  For `n = 10007` (`F = 144`, `t = 12`) the
`n ∓ 1` side suffices: `t' = 2`, `s₁ = 144 > 10007^(1/2)`. -/

#guard s1 12 24 = 144
#guard selection_5_5 (fun p k => p ^ k) 1 1000003 24 60 [2, 3, 5, 7, 11, 13, 31, 61]
  = some (12, 144, [13])
#guard procedure_5_2 (fun p k => p ^ k) 1000003 24 60 [2, 3, 5, 7, 11, 13, 31, 61]
  = some (144, [5])
#guard 1000003 < (144 * s2OfList 12 1000003 [13]) ^ 2
#guard selection_5_5 (fun p k => p ^ k) 1 10007 144 12 [2, 3, 5, 7, 13]
  = some (2, 144, [])

end CL

end Azurite
