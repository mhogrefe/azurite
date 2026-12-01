/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  `Azurite.NormalizedGcd AzInt` instance: the base of the nested-polynomial
  gcd tower (`Azurite/AzPolynomial/GcdTower.lean`).

  The normalized gcd over `ℤ` is the **nonnegative** gcd, computed
  magnitude-wise by `AzNat.gcd` (binary/Stein) — no `Int`/`Nat` detour.
  The canonical-form convention is documented in
  `Azurite/Algorithm/NormalizedGcd.lean`.
-/
module

public import Azurite.Algorithm.NormalizedGcd
public import Azurite.AzInt.ExactDiv
public import Azurite.AzInt.Instances
public import Azurite.AzNat.Gcd

@[expose] public section

namespace Azurite.AzInt

/-- The normalized (nonnegative) gcd on `AzInt`: `AzNat.gcd` of the
    magnitudes, with positive sign. Matches Mathlib's normalized `ℤ` gcd. -/
instance : NormalizedGcd AzInt where
  ngcd a b := ⟨true, AzNat.gcd a.abs b.abs, fun _ => rfl⟩

end Azurite.AzInt
