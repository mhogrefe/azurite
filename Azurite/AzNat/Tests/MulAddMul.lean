/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MulAddMul
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def chk (x y z w : Nat) : Bool :=
  let a := ofNat x; let b := ofNat y; let c := ofNat z; let d := ofNat w
  (mulAddMul a b c d).toNat == x * y + z * w &&
    (checkedMulSubMul a b c d).map toNat ==
      (if z * w ≤ x * y then some (x * y - z * w) else none) &&
    (mulSubMul a b c d).toNat == x * y - z * w

-- Malachite's `mul_add_mul`, `checked_mul_sub_mul`, `saturating_mul_sub_mul` (here `mulSubMul`).
#guard mulAddMul (ofNat 2) (ofNat 3) (ofNat 4) (ofNat 5) == ofNat 26
#guard mulSubMul (ofNat 4) (ofNat 5) (ofNat 2) (ofNat 3) == ofNat 14
#guard mulSubMul (ofNat 2) (ofNat 3) (ofNat 4) (ofNat 5) == 0
#guard checkedMulSubMul (ofNat 2) (ofNat 3) (ofNat 4) (ofNat 5) == none
#guard chk 0 0 0 0
#guard chk 0 5 3 0
#guard chk 5 0 0 3
#guard chk 7 6 6 7
#guard chk (2 ^ 64 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chk (2 ^ 64) (2 ^ 64) (2 ^ 64 - 1) (2 ^ 64 + 1)
#guard chk (2 ^ 64 - 1) (2 ^ 64 + 1) (2 ^ 64) (2 ^ 64)
#guard chk (3 ^ 200) 5 (7 ^ 100) 11
#guard chk (3 ^ 200) (5 ^ 90) (7 ^ 100) (11 ^ 60)
#guard chk (3 ^ 200) (5 ^ 90) 13 (11 ^ 60)
#guard chk 13 (5 ^ 90) (3 ^ 200) (11 ^ 60)
#guard chk 5 7 (2 ^ 200) (2 ^ 200)
#guard chk (2 ^ 200) (2 ^ 200) 5 7
#guard chk (2 ^ 127) 2 (2 ^ 64) (2 ^ 64)
#guard chk (2 ^ 127) 2 (2 ^ 64) (2 ^ 64 + 1)

end Azurite.AzNat
