/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.KroneckerSymbol
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `kroneckerSymbol`; expected values from Python (Jacobi symbols by
factoring and Euler's criterion). -/

private def K (x y : String) : ℤ := kroneckerSymbol (AzNat.parse x).get! (AzNat.parse y).get!

-- y = 0: 1 exactly for x = 1
#guard K "0" "0" = 0
#guard K "1" "0" = 1
#guard K "2" "0" = 0

-- odd y: the Jacobi symbol
#guard K "10" "5" = 0
#guard K "11" "5" = 1
#guard K "12" "5" = -1
#guard K "11" "7" = 1
#guard K "0" "1" = 1
#guard K "15" "1" = 1
#guard K "6" "9" = 0
#guard K "2" "15" = 1
#guard K "19" "45" = 1
#guard K "8" "21" = -1
#guard K "1001" "9907" = -1

-- (x/2): 0 for even x, 1 for x ≡ ±1, −1 for x ≡ ±3 (mod 8)
#guard K "0" "2" = 0
#guard K "2" "2" = 0
#guard K "1" "2" = 1
#guard K "7" "2" = 1
#guard K "5" "2" = -1

-- even y: (x/2)^v times the Jacobi symbol of the odd part
#guard K "11" "6" = 1
#guard K "4" "6" = 0
#guard K "5" "8" = -1
#guard K "3" "8" = -1
#guard K "3" "16" = 1
#guard K "5" "12" = -1
#guard K "3" "12" = 0
#guard K "13" "1024" = 1

-- multi-limb: y = 2^65, x = 2^64 + 1, and 100-bit x against y with v ≥ 70
#guard K "3" "36893488147419103232" = -1
#guard K "18446744073709551617" "6" = -1
#guard K "454911232961676339139289971781" "896458132964490686838152804433920" = -1
#guard K "850902429462863423267844418538" "689208067446913791370652008054784" = 0
#guard K "987628377558082410878553875183" "324231338107026267518738330812416" = 1

end Azurite.AzNat
