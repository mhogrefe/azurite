/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Bitwise
public import Azurite.AzNat.CountOnes

@[expose] public section

/-!
# Hamming distance

`hammingDistance a b` is the number of bit positions at which `a` and `b` differ, i.e. the
number of ones of `a ^^^ b` (Malachite's `hamming_distance`). The limbs are XORed and counted
pairwise, without building `a ^^^ b`.
-/

namespace Azurite.AzNat

/-- Add the ones of `a.limbs[j] ^^^ b.limbs[j]` for `j = i, …, i + k - 1` (missing limbs read as
`0`) to `acc`. -/
def hammingDistanceLoop (a b : AzNat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, k + 1, acc =>
    hammingDistanceLoop a b (i + 1) k (acc + countOnesLimb (a.limbs.getD i 0 ^^^ b.limbs.getD i 0))

/-- The number of bit positions at which `a` and `b` differ. -/
def hammingDistance (a b : AzNat) : Nat :=
  hammingDistanceLoop a b 0 (max a.limbs.size b.limbs.size) 0

end Azurite.AzNat
