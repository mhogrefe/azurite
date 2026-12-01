/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Basic
public import Azurite.AzZMod.ToString
public import Azurite.AzInt.Add

@[expose] public section

namespace Azurite.AzZMod

/-- Convert an `AzInt` to `AzZMod m`: reduce the magnitude modulo `m`, then
negate via the limb-level `neg` when the sign is negative. -/
def ofAzInt (m : AzNat) [NeZero m.toNat] (z : AzInt) : AzZMod m :=
  if z.sign then ofAzNat m z.abs else -(ofAzNat m z.abs)

end Azurite.AzZMod
