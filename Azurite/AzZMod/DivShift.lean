/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.AddMul
public import Azurite.AzZMod.DivList
public import Azurite.AzNat.ShiftRight

@[expose] public section

/-!
# Division and signed shifts modulo `m`

* `AzZMod.div? a b` (Malachite's `mod_div`): the least `q` with `q·b ≡ a (mod m)`, `none` when
  there is none (`gcd(b, m) ∤ a`); the first component of `divList`.
* `AzZMod.shl a s` / `AzZMod.shr a s` (Malachite's `mod_shl` / `mod_shr` with signed counts):
  `a·2^s mod m` for a left shift, `⌊a / 2^s⌋` for a right shift; a negative count shifts the other
  way.

Correctness: `Equiv/DivShift.lean`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- **Division modulo any `m`** (Malachite's `mod_div`): the least `q` with `q b ≡ a (mod m)`,
`none` when no quotient exists. -/
def div? [NeZero m.toNat] (a b : AzZMod m) : Option (AzZMod m) :=
  (divList a b).map (·.1)

theorem shiftRight_val_lt (a : AzZMod m) (n : ℕ) : (a.val >>> n).toNat < m.toNat := by
  rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt

/-- **Left shift modulo `m` by a signed count** (Malachite's `mod_shl`): `a 2^s mod m`, and
`⌊a / 2^(−s)⌋` for `s < 0`. -/
def shl [NeZero m.toNat] (a : AzZMod m) (s : Int) : AzZMod m :=
  if 0 ≤ s then shlMod a.val s.toNat else ⟨a.val >>> (-s).toNat, shiftRight_val_lt a _⟩

/-- **Right shift modulo `m` by a signed count** (Malachite's `mod_shr`): `⌊a / 2^s⌋`, and
`a 2^(−s) mod m` for `s < 0`. -/
def shr [NeZero m.toNat] (a : AzZMod m) (s : Int) : AzZMod m := shl a (-s)

end Azurite.AzZMod
