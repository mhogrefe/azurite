/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.AddMul
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def chkAddMul (x y z : Nat) : Bool :=
  (addMul (ofNat x) (ofNat y) (ofNat z)).toNat == x + y * z

private def chkAddMulShl (x y z k : Nat) : Bool :=
  (addMulShl (ofNat x) (ofNat y) (ofNat z) k).toNat == x + y * z * 2 ^ k

-- Malachite's `add_mul`: `x + y · z`.  One-limb factors take the fused pass.
#guard chkAddMul 10 3 4
#guard chkAddMul 0 0 0
#guard chkAddMul 5 0 7
#guard chkAddMul 5 7 0
#guard chkAddMul 0 (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chkAddMul (2 ^ 64 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chkAddMul (2 ^ 200 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1)
#guard chkAddMul 1 (2 ^ 300 - 1) (2 ^ 64 - 1)
#guard chkAddMul (2 ^ 500 + 3) 7 (2 ^ 300 - 1)
#guard chkAddMul (3 ^ 100) (5 ^ 60) (7 ^ 50)
#guard chkAddMul 0 (2 ^ 128) (2 ^ 128)
#guard (addMul (ofNat 10) (ofNat 3) (ofNat 4)) == ofNat 22

-- Malachite's `add_mul_shl`: `x + y · z · 2^k`.
#guard chkAddMulShl 10 3 4 0
#guard chkAddMulShl 10 3 4 1
#guard chkAddMulShl 10 3 4 64
#guard chkAddMulShl 10 3 4 130
#guard chkAddMulShl (2 ^ 300 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1) 64
#guard chkAddMulShl (2 ^ 300 - 1) (2 ^ 64 - 1) (2 ^ 64 - 1) 100
#guard chkAddMulShl (2 ^ 100 + 1) (2 ^ 64 - 1) 3 200
#guard chkAddMulShl 5 (2 ^ 64 - 1) (2 ^ 64 - 1) 1000
#guard chkAddMulShl 0 (3 ^ 100) (5 ^ 80) 77
#guard chkAddMulShl (3 ^ 200) (3 ^ 100) (5 ^ 80) 77
#guard chkAddMulShl (3 ^ 200) (3 ^ 100) (5 ^ 80) 128
#guard chkAddMulShl (3 ^ 200) 0 (5 ^ 80) 128
#guard chkAddMulShl (3 ^ 200) (5 ^ 80) 1 63

end Azurite.AzNat
