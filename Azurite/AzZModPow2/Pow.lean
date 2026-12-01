/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Basic
public import Azurite.AzZModPow2.ToString
public import Azurite.AzNat.SquareModPow2.Dispatch
public import Azurite.AzNat.Equiv.SquareModPow2.Dispatch
public import Azurite.Algorithm.SlidingWindowPow

@[expose] public section

/-!
## Exponentiation for `AzZModPow2`

A dedicated squaring (`Square` instance) routed through the size-dispatched low
square `AzNat.squareDispatchModPow2`, and `pow` via the generic
**sliding-window** exponentiation `Azurite.slidingWindowPow`, so `a ^ n mod 2^k`
costs `O(log n)` modular multiplications, each squaring using the three-way low
square rather than a general multiply.
-/

namespace Azurite.AzZModPow2

variable {k : Nat}

/-- **Squaring** in `ℤ / 2^k`, via the size-dispatched low square
    `AzNat.squareDispatchModPow2` (exploiting symmetry and skipping the top half).
    Overrides the default `x * x` so the sliding-window power uses the fast
    square. -/
instance instSquare : Azurite.Square (AzZModPow2 k) where
  square a := ⟨AzNat.squareDispatchModPow2 a.val k, by
    rw [AzNat.toNat_squareDispatchModPow2]; exact Nat.mod_lt _ (by positivity)⟩
  square_eq a := by
    apply ext
    apply AzNat.toNat_injective
    show (AzNat.squareDispatchModPow2 a.val k).toNat = (AzNat.mulDispatchModPow2 a.val a.val k).toNat
    rw [AzNat.toNat_squareDispatchModPow2, AzNat.toNat_mulDispatchModPow2, pow_two]

/-- **Exponentiation** in `ℤ / 2^k`: `a ^ n mod 2^k`, by sliding-window
    exponentiation over the `AzZModPow2` ring operations. -/
def pow (a : AzZModPow2 k) (n : ℕ) : AzZModPow2 k :=
  Azurite.slidingWindowPow a n

end Azurite.AzZModPow2

/-! ### Tests -/
