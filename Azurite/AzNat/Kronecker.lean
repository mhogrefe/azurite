/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.OfLimbs
public import Azurite.AzNat.Mul.ToomCook3

@[expose] public section

/-!
# Packing coefficients into one number (Kronecker substitution)

`kroneckerPack w a` is `∑ aᵢ · 2^(64 w i)`: the coefficients `w` limbs apart, so that a
product of polynomials becomes one product of numbers; `kroneckerCoeff w x k` reads the
`k`-th block of `w` limbs back.  Both only copy limbs.  The values are in
`Equiv/Kronecker.lean`.
-/

namespace Azurite.AzNat

/-- The limbs of the coefficients, each cut or padded to `w` limbs, one after the other. -/
def kroneckerLimbs (w : Nat) (a : Array AzNat) : Array UInt64 :=
  a.foldl (fun out c => out ++ truncatePad c.limbs w) (Array.mkEmpty (w * a.size))

/-- `∑ aᵢ · 2^(64 w i)`, for coefficients below `2^(64 w)`. -/
def kroneckerPack (w : Nat) (a : Array AzNat) : AzNat :=
  ofLimbs (kroneckerLimbs w a)

/-- The `k`-th block of `w` limbs: `⌊x / 2^(64 w k)⌋ mod 2^(64 w)`. -/
def kroneckerCoeff (w : Nat) (x : AzNat) (k : Nat) : AzNat :=
  ofLimbs (x.limbs.extract (k * w) (k * w + w))

/-- The largest number of limbs of an entry. -/
def maxLimbs (a : Array AzNat) : Nat :=
  a.foldl (fun s c => max s c.limbs.size) 0

/-- The total number of limbs of the entries. -/
def sumLimbs (a : Array AzNat) : Nat :=
  a.foldl (fun s c => s + c.limbs.size) 0

end Azurite.AzNat
