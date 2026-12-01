/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Basic
public import Azurite.AzZModPow2.ToString
public import Azurite.AzInt.Add

@[expose] public section

namespace Azurite.AzZModPow2

/-- Convert an `AzInt` to `AzZModPow2 k`: reduce the magnitude modulo `2^k`
(masking), then negate via the limb-level `neg` when the sign is negative. -/
def ofAzInt (k : Nat) (z : AzInt) : AzZModPow2 k :=
  if z.sign then ofAzNat k z.abs else -(ofAzNat k z.abs)

end Azurite.AzZModPow2
