/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.APRCL.Select

namespace Azurite

namespace APRCL

open CL

/-! ### Guards -/

#guard (selectionAz (fun p k => p ^ k) 1 (AzNat.ofNat 1000003) (llGenerate (AzNat.ofNat 1000003)) 60).isSome
#guard divisorsFast 12 = [1, 3, 2, 6, 4, 12] ∨ (divisorsFast 12).mergeSort = [1, 2, 3, 4, 6, 12]
#guard qPrimesFast 60 = CL.qPrimes 60
#guard aprclTestSel (AzNat.ofNat 1000003) = some true
#guard aprclTestSel (AzNat.ofNat 1000001) = some false
#guard aprclTestSel (AzNat.parse "1000000000000000003").get! = some true
#guard aprclTestSel (AzNat.parse "1000000000000000009").get! = some true
#guard aprclTestSel (AzNat.parse "170141183460469231731687303715884105727").get! = some true  -- 2^127 − 1

end APRCL

end Azurite
