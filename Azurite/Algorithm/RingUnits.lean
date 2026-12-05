/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

@[expose] public section

/-!
# Signs, conjugates, units and canonical associates

Five classes, the counterparts of Malachite traits that are trivial on naturals but not on other
rings:

* `Sign α` (`Sign`): `sign x : Ordering`, the comparison of `x` with zero.
* `HasIsUnit α` (`IsUnit`): `isUnit x : Bool`, whether `x` has a multiplicative inverse in
  its ring (`1` on naturals, `±1` on integers, every nonzero element of a field).  The class is
  not called `IsUnit`, which would shadow Mathlib's predicate inside `Azurite`; implementations
  prove agreement with it.
* `Conjugate α` (`Conjugate`): the complex conjugate, the identity on real types.
* `CanonicalizeUnit α` (`CanonicalizeUnit`): the canonical associate of `x`, the
  representative of `x` times the units of its ring (identity on naturals, absolute value on
  integers, `1` for a nonzero element of a field).
* `CanonicalUnitIPow α` (`CanonicalUnitIPow`): the `k ∈ {0, 1, 2, 3}` such that `x · i^k`
  has its argument in `(-π/4, π/4]` (`0` for zero); on real types `0` for `x ≥ 0`, `2` for
  `x < 0`.
-/

namespace Azurite

/-- The comparison of a number with zero (Malachite's `Sign`). -/
class Sign (α : Type u) where
  /-- `.lt`, `.eq` or `.gt` as `x` is negative, zero or positive. -/
  sign : α → Ordering

/-- Whether a number is a unit of its ring (Malachite's `IsUnit`). -/
class HasIsUnit (α : Type u) where
  /-- `true` iff `x` has a multiplicative inverse in the same ring. -/
  isUnit : α → Bool

/-- The complex conjugate (Malachite's `Conjugate`). -/
class Conjugate (α : Type u) where
  /-- The conjugate of `x`; the identity on real types. -/
  conjugate : α → α

/-- The canonical associate (Malachite's `CanonicalizeUnit`). -/
class CanonicalizeUnit (α : Type u) where
  /-- The representative chosen among the products of `x` with the units of its ring. -/
  canonicalizeUnit : α → α

/-- The power of `i` giving the canonical Gaussian associate (Malachite's
`CanonicalUnitIPow`). -/
class CanonicalUnitIPow (α : Type u) where
  /-- The `k` such that `x · i^k` has its argument in `(-π/4, π/4]`; `0` for zero. -/
  canonicalUnitIPow : α → Fin 4

end Azurite
