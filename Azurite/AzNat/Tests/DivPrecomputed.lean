/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.DivPrecomputed
import Azurite.AzNat.Instances

namespace Azurite.AzNat

/-- `divMod`, `div` and `mod` with the data of `v`, against `Nat`, for each dividend. -/
private def chk (v : Nat) (us : List Nat) : Bool :=
  let c := DivPrecomputed.make (ofNat v)
  us.all fun u =>
    let qr := c.divMod (ofNat u)
    qr.1.toNat == u / v && qr.2.toNat == u % v && (c.div (ofNat u)).toNat == u / v &&
      (c.mod (ofNat u)).toNat == u % v

private def us (v : Nat) : List Nat :=
  [0, 1, v - 1, v, v + 1, 2 * v - 1, 3 ^ 200, 7 ^ 333 + 5, v * (3 ^ 150) + (v - 1),
    v * v * v + 12345, 2 ^ 4000 - 1]

-- the divisor 0: `(0, U)`
#guard chk 0 [0, 1, 2 ^ 100]
-- one limb (with and without a normalization shift)
#guard chk 1 (us 1)
#guard chk 3 (us 3)
#guard chk 1155 (us 1155)
#guard chk (2 ^ 63) (us (2 ^ 63))
#guard chk (2 ^ 64 - 1) (us (2 ^ 64 - 1))
-- two limbs
#guard chk (2 ^ 64) (us (2 ^ 64))
#guard chk (2 ^ 64 + 1) (us (2 ^ 64 + 1))
#guard chk (2 ^ 127 + 12345) (us (2 ^ 127 + 12345))
#guard chk (2 ^ 128 - 1) (us (2 ^ 128 - 1))
-- three or more limbs (schoolbook and divide-and-conquer)
#guard chk (2 ^ 128) (us (2 ^ 128))
#guard chk (3 ^ 100) (us (3 ^ 100))
#guard chk (2 ^ 192 - 1) (us (2 ^ 192 - 1))
#guard chk (5 ^ 1000) (us (5 ^ 1000))
#guard chk (7 ^ 3000 + 1) (us (7 ^ 3000 + 1))
-- Newton–Barrett: a 1026-limb divisor and a dividend of 8 times its length
#guard useNewtonDivPre (ofNat (3 ^ 332000)).limbs.size (ofNat (3 ^ 41400)).limbs.size
#guard chk (3 ^ 41400) [3 ^ 332000 + 17]

end Azurite.AzNat
