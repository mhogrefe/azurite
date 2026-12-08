/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.IsInteger
public import Azurite.AzNat.Equiv.Basic

@[expose] public section

/-!
# Equivalence: type predicates

The three tests are `true` on every `AzNat` (`isInteger_eq_true`, `isReal_eq_true`,
`isGaussianInteger_eq_true`); `isInteger_iff` states what the first one means.
-/

namespace Azurite.AzNat

@[simp] theorem isInteger_eq_true (n : AzNat) : n.isInteger = true := rfl

@[simp] theorem isReal_eq_true (n : AzNat) : n.isReal = true := rfl

@[simp] theorem isGaussianInteger_eq_true (n : AzNat) : n.isGaussianInteger = true := rfl

/-- `isInteger` holds exactly when the value is an integer, which it always is. -/
theorem isInteger_iff (n : AzNat) : n.isInteger = true ↔ ∃ z : ℤ, (z : ℤ) = n.toNat :=
  ⟨fun _ => ⟨n.toNat, rfl⟩, fun _ => rfl⟩

end Azurite.AzNat
