/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.APRCL.JacobiStage

namespace Azurite
namespace APRCL

open AzPolyMod CL

/-! ### Guards (`n = 1000003`, prime) -/

section Guards

private abbrev N₀ : AzNat := AzNat.ofNat 1000003

instance : Fact (1 < N₀.toNat) := ⟨by rw [AzNat.toNat_ofNat]; norm_num⟩

-- `p = 3, q = 7` (`k = 1`), `p = 3, q = 19` (`k = 2`), `p = 5, q = 11`, `p = 7, q = 29`
#guard (jOdd N₀ 3 1 7 (indexTable 7 3)).isSome
#guard (jOdd N₀ 3 2 19 (indexTable 19 2)).isSome
#guard (jOdd N₀ 5 1 11 (indexTable 11 2)).isSome
#guard (jOdd N₀ 7 1 29 (indexTable 29 2)).isSome
-- `p = 2`: `q = 7` (`k = 1`), `q = 13` (`k = 2`), `q = 17` (`k = 4`), `q = 41` (`k = 3`)
#guard (j2k1 N₀ 7).isSome
#guard (j2k2 N₀ 13 (indexTable 13 2)).isSome
#guard (j2k3 N₀ 4 17 (indexTable 17 3)).isSome
#guard (j2k3 N₀ 3 41 (indexTable 41 6)).isSome
#guard (jTest N₀ 2 4 17 (indexTable 17 3)).isSome

end Guards

end APRCL

end Azurite
