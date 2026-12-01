/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Conversion
public import Azurite.AzZModPow2.Equiv.Basic
public import Azurite.AzInt.Equiv.Basic

@[expose] public section

namespace Azurite.AzZModPow2

variable {k : Nat}

/-- **`ofAzInt` agrees with the `ZMod` cast.**  Converting an `AzInt` and then
viewing it in `ZMod (2^k)` is the same as casting its integer value. -/
@[simp] theorem toZMod_ofAzInt (k : Nat) (z : AzInt) :
    toZMod (ofAzInt k z) = (z.toInt : ZMod (2 ^ k)) := by
  unfold ofAzInt AzInt.toInt
  by_cases h : z.sign = true
  · rw [ite_eq_left h, ite_eq_left h, toZMod_ofAzNat]; norm_cast
  · rw [ite_eq_right h, ite_eq_right h, toZMod_neg, toZMod_ofAzNat, Int.cast_neg, Int.cast_natCast]

end Azurite.AzZModPow2
