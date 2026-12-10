/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ClearBit
public import Azurite.AzNat.SetBit
public import Azurite.AzNat.TestBit

@[expose] public section

/-!
# Assigning and flipping a bit

`assignBit n i b` sets bit `i` of `n` to `b` (Malachite's `assign_bit`), and `flipBit n i`
complements it (Malachite's `flip_bit`). Both dispatch to `setBit` and `clearBit`.
-/

namespace Azurite.AzNat

/-- Set the `i`-th bit of `n` (0-indexed, LSB first) to `b`: `setBit` for `true`,
`clearBit` for `false`. -/
def assignBit (n : AzNat) (i : Nat) (b : Bool) : AzNat :=
  if b then n.setBit i else n.clearBit i

/-- Complement the `i`-th bit of `n` (0-indexed, LSB first): clear it if it is set, set it
otherwise. -/
def flipBit (n : AzNat) (i : Nat) : AzNat :=
  if n.testBit i then n.clearBit i else n.setBit i

end Azurite.AzNat
