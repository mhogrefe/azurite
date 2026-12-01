/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.SubMul
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def chk (x y z : Nat) : Bool :=
  let r := checkedSubMul (ofNat x) (ofNat y) (ofNat z)
  r.map toNat == (if y * z ≤ x then some (x - y * z) else none) &&
    (subMul (ofNat x) (ofNat y) (ofNat z)).toNat == x - y * z

-- Malachite's `checked_sub_mul` and `saturating_sub_mul` (here `subMul`): `x - y · z`.
#guard checkedSubMul (ofNat 100) (ofNat 3) (ofNat 4) == some (ofNat 88)
#guard checkedSubMul (ofNat 10) (ofNat 3) (ofNat 4) == none
#guard subMul (ofNat 10) (ofNat 3) (ofNat 4) == 0
#guard subMul (ofNat 100) (ofNat 3) (ofNat 4) == ofNat 88
#guard chk 12 3 4
#guard chk 0 0 0
#guard chk 0 5 0
#guard chk 7 0 5
#guard chk 0 1 1
-- one-limb factor, borrows across limbs
#guard chk (2 ^ 128) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chk ((2 ^ 64 - 1) ^ 2) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chk ((2 ^ 64 - 1) ^ 2 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chk (2 ^ 500) (2 ^ 300 - 1) (2 ^ 64 - 1)
#guard chk (2 ^ 300) (2 ^ 300 - 1) 1
#guard chk (2 ^ 300 - 1) (2 ^ 300 - 1) 1
#guard chk (2 ^ 300 - 2) (2 ^ 300 - 1) 1
#guard chk 5 (2 ^ 300) 3
#guard chk (3 ^ 400) 7 (5 ^ 150)
-- more limbs in the factors than in x (rejected without multiplying)
#guard chk (2 ^ 128 - 1) (2 ^ 64) (2 ^ 64)
#guard chk (2 ^ 1000) (2 ^ 600) (2 ^ 600)
-- multi-limb factors
#guard chk (3 ^ 400) (5 ^ 80) (7 ^ 70)
#guard chk (5 ^ 80 * 7 ^ 70) (5 ^ 80) (7 ^ 70)
#guard chk (5 ^ 80 * 7 ^ 70 - 1) (5 ^ 80) (7 ^ 70)
#guard chk (2 ^ 256) (2 ^ 128 - 1) (2 ^ 128 + 1)

end Azurite.AzNat
