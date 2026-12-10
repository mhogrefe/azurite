/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Mathlib.Data.Nat.Bits

@[expose] public section

/-!
# Counting ones

`countOnes n` is the number of `1` bits of `n` (its population count; Malachite's
`count_ones`). Each limb is split into 8 bytes, looked up in a 256-entry table.
-/

namespace Azurite.AzNat

/-- `onesTable[b]` is the number of ones of the byte `b`. Built once, from the bit list. -/
def onesTable : Array Nat := (Array.range 256).map fun b => (Nat.bits b).count true

/-- The number of ones in the low `k` bytes of `x`. -/
def countOnesLimbAux (x : UInt64) : Nat → Nat
  | 0 => 0
  | k + 1 => onesTable[(x &&& 0xff).toNat]! + countOnesLimbAux (x >>> 8) k

/-- The number of ones of a limb. -/
def countOnesLimb (x : UInt64) : Nat := countOnesLimbAux x 8

/-- The number of ones in the binary representation of `n`. -/
def countOnes (n : AzNat) : Nat := n.limbs.foldl (fun acc x => acc + countOnesLimb x) 0

end Azurite.AzNat
