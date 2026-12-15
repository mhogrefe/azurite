/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Div

@[expose] public section

/-!
# Divisibility test

`AzNat.divisibleBy x y` (Malachite's `divisible_by`): whether `y ∣ x`; a zero divisor divides only
`0`. Correctness: `Equiv/DivisibleBy.lean`.
-/

namespace Azurite.AzNat

/-- **Whether `y` divides `x`** (Malachite's `divisible_by`): `x mod y = 0`, which for `y = 0`
(where `x mod 0 = x`) holds only for `x = 0`. -/
def divisibleBy (x y : AzNat) : Bool := (x % y).limbs.size == 0

end Azurite.AzNat
