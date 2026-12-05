/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Basic
public import Azurite.AzNat.Equiv.ShiftLeft

@[expose] public section

/-!
## Fused multiply-add in `ℤ / 2^k`

Malachite's `mod_power_of_2_add_mul` and `mod_power_of_2_sub_mul` on residues:
`addMul a b c = a + b c` and `subMul a b c = a - b c`, each a low product (only the low
`k` bits, `AzNat.mulDispatchModPow2`) followed by one masked addition or subtraction pass.

`addMulShl a b c s = a + b c 2^s` and `subMulShl a b c s = a - b c 2^s` (Malachite's
`mod_power_of_2_add_mul_shl`, `mod_power_of_2_sub_mul_shl`): only the low `k - s` bits of
`b c` matter, so they are computed by a low product, shifted by `s` and added or subtracted
in one masked pass; a shift of at least `k` leaves `a`.

Correctness: `Equiv/AddMul.lean`.
-/

namespace Azurite.AzZModPow2

variable {k : ℕ}

/-- `a + b c` modulo `2^k`: the low product, then a masked addition. -/
def addMul (a b c : AzZModPow2 k) : AzZModPow2 k := a + b * c

/-- `a - b c` modulo `2^k`: the low product, then a masked subtraction. -/
def subMul (a b c : AzZModPow2 k) : AzZModPow2 k := a - b * c

/-- `b c 2^s` modulo `2^k`: the low `k - s` bits of `b c` shifted by `s`; `0` for `s ≥ k`. -/
def mulShl (b c : AzZModPow2 k) (s : ℕ) : AzZModPow2 k :=
  if h : s < k then
    ⟨AzNat.mulDispatchModPow2 b.val c.val (k - s) <<< s, by
      rw [AzNat.toNat_hShiftLeft, AzNat.toNat_mulDispatchModPow2, Nat.shiftLeft_eq]
      have h1 := Nat.mod_lt (b.val.toNat * c.val.toNat) (Nat.two_pow_pos (k - s))
      calc _ < 2 ^ (k - s) * 2 ^ s := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos s)
        _ = 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega⟩
  else 0

/-- `a + b c 2^s` modulo `2^k`. -/
def addMulShl (a b c : AzZModPow2 k) (s : ℕ) : AzZModPow2 k :=
  if s < k then a + mulShl b c s else a

/-- `a - b c 2^s` modulo `2^k`. -/
def subMulShl (a b c : AzZModPow2 k) (s : ℕ) : AzZModPow2 k :=
  if s < k then a - mulShl b c s else a

end Azurite.AzZModPow2
