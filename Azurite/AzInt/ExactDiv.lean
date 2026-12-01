/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  `Azurite.ExactDiv AzInt` instance: `AzInt.div` (Euclidean division)
  computes exact division when the divisor divides the dividend.
-/
module

public import Azurite.Algorithm.ExactDiv
public import Azurite.AzInt.DivMod
public import Azurite.AzInt.Equiv.DivMod
public import Azurite.AzInt.Equiv.Basic
public import Azurite.AzInt.Instances

@[expose] public section

namespace Azurite

/-- `AzInt.div` is exact when `b ∣ a` and `b ≠ 0`. -/
instance : Azurite.ExactDiv AzInt where
  exactDiv := AzInt.div
  exactDiv_mul_self a b hdvd _hb := by
    -- Translate to `Int` via `toInt`, where `Int.ediv_mul_cancel` applies.
    have h_dvd_Z : b.toInt ∣ a.toInt := by
      rcases hdvd with ⟨c, hc⟩
      exact ⟨c.toInt, by rw [← AzInt.toInt_mul, ← hc]⟩
    have h_int : (AzInt.div a b * b).toInt = a.toInt := by
      rw [AzInt.toInt_mul]
      show (a.ediv b).toInt * b.toInt = a.toInt
      rw [AzInt.toInt_ediv]
      exact Int.ediv_mul_cancel h_dvd_Z
    conv_rhs => rw [← AzInt.ofInt_toInt a]
    rw [← h_int, AzInt.ofInt_toInt]

end Azurite
