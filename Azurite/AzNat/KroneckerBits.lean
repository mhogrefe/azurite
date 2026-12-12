/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.AzNat.Instances
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.GetBits
public import Azurite.AzNat.Size

@[expose] public section

/-!
# Kronecker substitution at bit granularity

`packBits b a` is `∑ aᵢ 2^(b i)`, built by halves (`lo + (hi <<< b h)`): `O(N log n)` limb
operations for `n` entries and `N` limbs in all.  A coefficient of a packed product is read with
`getBits` (`b` bits from bit `b k`: at most two limbs per output limb).  Unlike
`kroneckerPack`, whose blocks are whole limbs, the blocks here are exactly as wide as the
coefficients of the product need.
-/

namespace Azurite.AzNat

/-- `∑_{i < cnt} a[lo + i] · 2^(b i)`, as the low half plus the high half shifted. -/
def packBitsRange (b : Nat) (a : Array AzNat) (lo cnt : Nat) : AzNat :=
  if _h0 : cnt = 0 then 0
  else if _h1 : cnt = 1 then (a[lo]?).getD 0
  else
    let h := cnt / 2
    packBitsRange b a lo h + (packBitsRange b a (lo + h) (cnt - h) <<< (b * h))
termination_by cnt
decreasing_by all_goals omega

/-- `∑ aᵢ 2^(b i)`. -/
def packBits (b : Nat) (a : Array AzNat) : AzNat :=
  packBitsRange b a 0 a.size

/-- The largest bit length of an entry. -/
def maxSize (a : Array AzNat) : Nat :=
  a.foldl (fun m c => max m c.size) 0

end Azurite.AzNat
