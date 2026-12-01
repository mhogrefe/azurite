/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Basic
public import Azurite.AzNat.ToStringBase

@[expose] public section

namespace Azurite.AzZModPow2

variable {k : Nat}

/-- Render the canonical residue as a decimal string (the decimal of `val`). -/
def toString (a : AzZModPow2 k) : String := AzNat.toString a.val

instance : ToString (AzZModPow2 k) := ⟨toString⟩

end Azurite.AzZModPow2
