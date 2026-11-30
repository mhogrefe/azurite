/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.Equiv.Inv

/-! Tests of `Azurite.AzZModPow2.Equiv.Inv`. -/

section Tests

open Azurite Azurite.AzZModPow2

-- Oddness of a literal residue: reduce to `Odd (m % 2^k)` by `m % 2 = 1`.
private theorem oddLit {k m : Nat} (hm : m % 2 ^ k % 2 = 1) : (AzZModPow2.ofNat k m).isOdd = true := by
  rw [isOdd_iff, val_toNat_ofNat, Nat.odd_iff]; exact hm

-- `3⁻¹ = 11` in `ℤ/16` (`3·11 = 33 ≡ 1`); `7⁻¹ = 183` in `ℤ/256` (`7·183 = 1281 ≡ 1`).
#guard Azurite.AzZModPow2.toString
  ((AzZModPow2.ofNat 4 3).invOdd (oddLit (by decide))) == "11"
#guard Azurite.AzZModPow2.toString
  ((AzZModPow2.ofNat 8 7).invOdd (oddLit (by decide))) == "183"
-- The inverse really inverts.
#guard Azurite.AzZModPow2.toString
  (AzZModPow2.ofNat 8 7 * (AzZModPow2.ofNat 8 7).invOdd (oddLit (by decide))) == "1"
#guard Azurite.AzZModPow2.toString (AzZModPow2.ofNat 32 123456789 *
  (AzZModPow2.ofNat 32 123456789).invOdd (oddLit (by decide))) == "1"
-- Multi-limb modulus `ℤ/2^128`.
#guard Azurite.AzZModPow2.toString (AzZModPow2.ofNat 128 (2 ^ 127 - 1) *
  (AzZModPow2.ofNat 128 (2 ^ 127 - 1)).invOdd (oddLit (by decide))) == "1"

end Tests
