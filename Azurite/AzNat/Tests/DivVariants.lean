/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.DivVariants

namespace Azurite.AzNat

private def cdnm (x y : Nat) : Nat × Nat :=
  let r := ceilingDivNegMod (ofNat x) (ofNat y)
  (r.1.toNat, r.2.toNat)

-- Malachite's `checked_div`
#guard checkedDiv (ofNat 23) (ofNat 10) == some (ofNat 2)
#guard checkedDiv (ofNat 23) 0 == none
#guard checkedDiv 0 0 == none
#guard checkedDiv 0 (ofNat 5) == some 0
#guard (checkedDiv (ofNat (10 ^ 40)) (ofNat (10 ^ 20))).map toNat == some (10 ^ 20)

-- Malachite's `ceiling_div_neg_mod`: `x = q y − r`, `0 ≤ r < y`
#guard cdnm 23 10 == (3, 7)
#guard cdnm 20 10 == (2, 0)
#guard cdnm 0 10 == (0, 0)
#guard cdnm 1 10 == (1, 9)
#guard cdnm 9 10 == (1, 1)
#guard cdnm 10 1 == (10, 0)
#guard cdnm (10 ^ 40 + 1) (10 ^ 20) == (10 ^ 20 + 1, 10 ^ 20 - 1)
#guard cdnm (2 ^ 200 - 1) (2 ^ 100) == (2 ^ 100, 1)
#guard cdnm 5 0 == (0, 0)

-- Malachite's `neg_mod`: the second component of `ceiling_div_neg_mod`
#guard (negMod (ofNat 23) (ofNat 10)).toNat == 7
#guard (negMod (ofNat 20) (ofNat 10)).toNat == 0
#guard (negMod 0 (ofNat 10)).toNat == 0
#guard (negMod (ofNat 1) (ofNat 10)).toNat == 9
#guard (negMod (ofNat 5) 0).toNat == 0
#guard (negMod (ofNat (2 ^ 200 - 1)) (ofNat (2 ^ 100))).toNat == 1
#guard [(23, 10), (20, 10), (0, 3), (7, 1), (10 ^ 40 + 1, 10 ^ 20), (3 ^ 100, 7 ^ 20)].all
  fun (x, y) => negMod (ofNat x) (ofNat y) == (ceilingDivNegMod (ofNat x) (ofNat y)).2

end Azurite.AzNat
