/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Lcm
public import Azurite.AzNat.Equiv.Gcd
public import Azurite.AzNat.Equiv.Div.DivMod
public import Azurite.AzNat.Equiv.Mul.Dispatch

@[expose] public section

/-! # Correctness of `AzNat.lcm` -/

namespace Azurite.AzNat

/-- **`lcm` is `Nat.lcm`.** -/
theorem toNat_lcm (a b : AzNat) : (lcm a b).toNat = Nat.lcm a.toNat b.toNat := by
  rw [lcm, toNat_mul, toNat_div, toNat_gcd, Nat.lcm,
    Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _)]

end Azurite.AzNat
