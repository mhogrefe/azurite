/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Pow
public import Azurite.AzZModPow2.Equiv.Basic

@[expose] public section

/-!
## Correctness of `AzZModPow2` exponentiation

`toZMod (a.pow n) = (toZMod a) ^ n` — a one-line application of the generic
sliding-window transport `Azurite.map_slidingWindowPow` with `f = toZMod`
(which preserves `1` and `*`).
-/

namespace Azurite.AzZModPow2

variable {k : Nat}

/-- **Exponentiation agrees with `ZMod`.** -/
@[simp] theorem toZMod_pow (a : AzZModPow2 k) (n : ℕ) : toZMod (a.pow n) = (toZMod a) ^ n :=
  Azurite.map_slidingWindowPow toZMod toZMod_one toZMod_mul a n

/-- `ofZMod`-phrased companion. -/
@[simp] theorem ofZMod_pow (z : ZMod (2 ^ k)) (n : ℕ) : ofZMod (z ^ n) = (ofZMod z).pow n := by
  apply toZMod_injective
  rw [toZMod_pow, toZMod_ofZMod, toZMod_ofZMod]

end Azurite.AzZModPow2
