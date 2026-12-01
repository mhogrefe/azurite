/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Quad

namespace Azurite

namespace AzZMod

variable {m : AzNat} [NeZero m.toNat]

namespace QuadT

variable {u a : AzZMod m}

end QuadT

namespace QuadT

variable {u a : AzZMod m}

end QuadT

namespace NormOne

variable {u a : AzZMod m}

end NormOne

section Guards

private abbrev n101 : AzNat := AzNat.ofNat 101
private abbrev n103 : AzNat := AzNat.ofNat 103
private abbrev n15 : AzNat := AzNat.ofNat 15

-- `tryInv`
#guard tryInv (5 : AzZMod n101) = some 81
#guard tryInv (0 : AzZMod n101) = none
#guard tryInv (3 : AzZMod n15) = none
#guard tryInv (2 : AzZMod n15) = some 8

-- `n = 101 ≡ 1 (mod 4)`, `u = 0`, `a = 2` (a nonresidue): `α^(n+1) = N(α) = −a`
#guard (QuadT.alpha : QuadT n101 0 2) ^ 102 = QuadT.const (-2)
-- `n = 103 ≡ 3 (mod 4)`, `u = 1`, `a = 1`, `((u²+4)/n) = (5/103) = −1`: `α^(n+1) = −1`,
-- also via `(α²)^((n+1)/2)` with the norm-one squaring
#guard (QuadT.alpha : QuadT n103 1 1) ^ 104 = QuadT.const (-1)
#guard (NormOne.pow (⟨QuadT.alphaSq, QuadT.norm_alphaSq_one⟩ : NormOne n103 1 1) 52).1
  = QuadT.const (-1)
-- Remark (4.10): norm-one candidates, and Test (4.3)'s `x^(n+1) = 1` for prime `n`
#guard ((QuadT.normOneCandidate 1 : Option (NormOne n103 1 1)).map
  fun x => decide ((NormOne.pow x 104).1 = 1)) = some true
#guard ((QuadT.normOneCandidate 7 : Option (NormOne n101 0 2)).map
  fun x => decide ((NormOne.pow x 102).1 = 1)) = some true
#guard ((QuadT.normOneCandidate 3 : Option (NormOne n101 0 2)).map
  fun x => decide ((NormOne.pow x 51).1 = 1)) = some false

end Guards

end AzZMod

end Azurite
