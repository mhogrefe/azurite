/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.Algorithm.RingUnits

@[expose] public section

/-!
# Signs, units and canonical associates of naturals

The `Azurite.Algorithm.RingUnits` classes on `AzNat` (Malachite's `Sign`, `IsUnit`,
`Conjugate`, `CanonicalizeUnit`, `CanonicalUnitIPow` for `Natural`): `sign` is `.eq` for
`0` and `.gt` otherwise, `isUnit` tests for `1`, and since the only unit of `ℕ` is `1`,
`conjugate` and `canonicalizeUnit` are the identity and `canonicalUnitIPow` is `0`.

Correctness: `Equiv/RingUnits.lean`.
-/

namespace Azurite.AzNat

/-- `.eq` for `0`, `.gt` otherwise. -/
def sign (x : AzNat) : Ordering := if x.limbs.size = 0 then .eq else .gt

/-- `true` iff `x = 1`, the only unit of the naturals. -/
def isUnit (x : AzNat) : Bool := x.beqUInt64 1

/-- The identity: a natural is real. -/
def conjugate (x : AzNat) : AzNat := x

/-- The identity: a natural is its own canonical associate. -/
def canonicalizeUnit (x : AzNat) : AzNat := x

/-- The identity: a natural is already in Gaussian-canonical form (Malachite's
`canonicalize_gaussian_unit`); the same as `canonicalizeUnit`. -/
def canonicalizeGaussianUnit (x : AzNat) : AzNat := x

theorem canonicalizeGaussianUnit_eq (x : AzNat) : canonicalizeGaussianUnit x = x := rfl

theorem canonicalizeGaussianUnit_eq_canonicalizeUnit (x : AzNat) :
    canonicalizeGaussianUnit x = canonicalizeUnit x := rfl

/-- `0`: a natural is nonnegative. -/
def canonicalUnitIPow (_ : AzNat) : Fin 4 := 0

instance : Sign AzNat := ⟨sign⟩
instance : HasIsUnit AzNat := ⟨isUnit⟩
instance : Conjugate AzNat := ⟨conjugate⟩
instance : CanonicalizeUnit AzNat := ⟨canonicalizeUnit⟩
instance : CanonicalUnitIPow AzNat := ⟨canonicalUnitIPow⟩

end Azurite.AzNat
