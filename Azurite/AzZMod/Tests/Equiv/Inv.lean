/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Equiv.Inv

/-! Tests of `Azurite.AzZMod.Equiv.Inv`. -/

section Tests

open Azurite Azurite.AzZMod

-- Coprimality of a literal residue: reduce to `Nat.Coprime (a % k) k` (decidable on ℕ).
private theorem coprimeLit {k a : Nat} [NeZero (AzNat.ofNat k).toNat]
    (h : Nat.Coprime (a % k) k) :
    Nat.Coprime (AzZMod.ofNat (AzNat.ofNat k) a).val.toNat (AzNat.ofNat k).toNat := by
  rw [val_toNat_ofNat, AzNat.toNat_ofNat]; exact h

-- `3⁻¹ = 5` in `ℤ/7` (`3·5 = 15 ≡ 1`), `= 7` in `ℤ/10` (`3·7 = 21 ≡ 1`),
-- `= 667` in `ℤ/1000` (`3·667 = 2001 ≡ 1`).
#guard Azurite.AzZMod.toString
  ((AzZMod.ofNat (AzNat.ofNat 7) 3).inv (coprimeLit (by decide))) == "5"
#guard Azurite.AzZMod.toString
  ((AzZMod.ofNat (AzNat.ofNat 10) 3).inv (coprimeLit (by decide))) == "7"
#guard Azurite.AzZMod.toString
  ((AzZMod.ofNat (AzNat.ofNat 1000) 3).inv (coprimeLit (by decide))) == "667"
-- The inverse really inverts.
#guard Azurite.AzZMod.toString (AzZMod.ofNat (AzNat.ofNat 1000) 3 *
  (AzZMod.ofNat (AzNat.ofNat 1000) 3).inv (coprimeLit (by decide))) == "1"
#guard Azurite.AzZMod.toString (AzZMod.ofNat (AzNat.ofNat 1000) 999 *
  (AzZMod.ofNat (AzNat.ofNat 1000) 999).inv (coprimeLit (by decide))) == "1"

end Tests
