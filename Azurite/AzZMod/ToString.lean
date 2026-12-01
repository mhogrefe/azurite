/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Basic
public import Azurite.AzNat.ToStringBase

@[expose] public section

namespace Azurite.AzZMod

variable {m : AzNat}

/-- Render the canonical residue as a decimal string (the decimal of `val`). -/
def toString (a : AzZMod m) : String := AzNat.toString a.val

instance : ToString (AzZMod m) := ⟨toString⟩

end Azurite.AzZMod
