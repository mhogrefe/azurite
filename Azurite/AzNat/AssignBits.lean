/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Bitwise
public import Azurite.AzNat.ModPow2
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ShiftRight

@[expose] public section

/-!
# Assigning a block of bits

`assignBits n i j m` replaces bits `i` through `j - 1` of `n` with the low `j - i` bits of `m`
(Malachite's `assign_bits`; it panics when `start > end`, and here `n` is returned unchanged
whenever `j ≤ i`).
-/

namespace Azurite.AzNat

/-- Replace bits `[i, j)` of `n` with the least significant `j - i` bits of `bits` (higher bits
of `bits` are ignored; missing ones are `0`). Returns `n` unchanged when `j ≤ i`. -/
def assignBits (n : AzNat) (i j : Nat) (bits : AzNat) : AzNat :=
  if j ≤ i then n
  else n.modPow2 i ||| (bits.modPow2 (j - i) <<< i) ||| ((n >>> j) <<< j)

end Azurite.AzNat
