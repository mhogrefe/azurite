/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DivisibleBy
public import Azurite.AzNat.Equiv.Div.DivMod

@[expose] public section

/-! # Correctness of `AzNat.divisibleBy` -/

namespace Azurite.AzNat

/-- **`divisibleBy x y` is `y ∣ x`** (a zero divisor divides only `0`). -/
theorem divisibleBy_iff (x y : AzNat) : divisibleBy x y = true ↔ y.toNat ∣ x.toNat := by
  rw [divisibleBy, beq_iff_eq, ← toNat_eq_zero_iff, toNat_mod, Nat.dvd_iff_mod_eq_zero]

theorem divisibleBy_eq_decide (x y : AzNat) : divisibleBy x y = decide (y.toNat ∣ x.toNat) := by
  rw [Bool.eq_iff_iff, divisibleBy_iff, decide_eq_true_iff]

end Azurite.AzNat
