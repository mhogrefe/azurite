/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.OfLimbs
public import Azurite.AzNat.Size
public import Azurite.AzNat.TestBit

@[expose] public section

/-!
# Conversion to and from lists of bits

* `toBitsAsc n`: the bits of `n`, least significant first, with no trailing `false` (`[]` for
  `0`); Malachite's `to_bits_asc`.
* `toBitsDesc n`: the same bits, most significant first; Malachite's `to_bits_desc`.
* `fromBitsAsc bs`: the number whose bits, least significant first, are `bs` (trailing `false`s
  allowed); Malachite's `from_bits_asc`.
* `fromBitsDesc bs`: the same with the most significant bit first; Malachite's `from_bits_desc`.
-/

namespace Azurite.AzNat

/-- Prepend bits `j - 1, …, 1, 0` of `n` (in ascending order) to `acc`. -/
def toBitsAscGo (n : AzNat) : Nat → List Bool → List Bool
  | 0, acc => acc
  | j + 1, acc => toBitsAscGo n j (n.testBit j :: acc)

/-- The bits of `n`, least significant first, with no trailing `false` (`[]` for `0`). -/
def toBitsAsc (n : AzNat) : List Bool := toBitsAscGo n n.size []

/-- Prepend bits `i, i + 1, …, i + k - 1` of `n` (in descending order) to `acc`. -/
def toBitsDescGo (n : AzNat) : Nat → Nat → List Bool → List Bool
  | _, 0, acc => acc
  | i, k + 1, acc => toBitsDescGo n (i + 1) k (n.testBit i :: acc)

/-- The bits of `n`, most significant first, with no leading `false` (`[]` for `0`). -/
def toBitsDesc (n : AzNat) : List Bool := toBitsDescGo n 0 n.size []

/-- Pack the bits `bs` into limbs: `cur` holds the `k < 64` bits of the current limb read so
far, and full limbs are pushed onto `limbs`. -/
def fromBitsAscGo : List Bool → Array UInt64 → UInt64 → Nat → Array UInt64
  | [], limbs, cur, _ => limbs.push cur
  | b :: bs, limbs, cur, k =>
    let cur' := if b then cur + ((1 : UInt64) <<< UInt64.ofNat k) else cur
    if k = 63 then fromBitsAscGo bs (limbs.push cur') 0 0
    else fromBitsAscGo bs limbs cur' (k + 1)

/-- The number whose bits, least significant first, are `bs`; trailing `false`s are allowed. -/
def fromBitsAsc (bs : List Bool) : AzNat := ofLimbs (fromBitsAscGo bs #[] 0 0)

/-- The number whose bits, most significant first, are `bs`; leading `false`s are allowed. -/
def fromBitsDesc (bs : List Bool) : AzNat := fromBitsAsc bs.reverse

end Azurite.AzNat
