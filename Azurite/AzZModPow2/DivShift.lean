/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Inv
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ShiftRight
public import Azurite.AzNat.TrailingZeros
public import Azurite.AzNat.IsMultipleOfPow2

@[expose] public section

/-!
# Division and signed shifts modulo `2^k`

* `AzZModPow2.div? x y` (Malachite's `mod_power_of_2_div`): with `s` the number of trailing zeros
  of `y`, a quotient exists iff `x = 0`, or `y ≠ 0` and `2^s ∣ x`; the least one is
  `(x / 2^s)·(y / 2^s)⁻¹ mod 2^(k−s)`.
* `AzZModPow2.shl a s` / `AzZModPow2.shr a s` (Malachite's `mod_power_of_2_shl` /
  `mod_power_of_2_shr` with signed counts).

Correctness: `Equiv/DivShift.lean`.
-/

namespace Azurite.AzZModPow2

variable {k : ℕ}

theorem shiftRight_val_lt (a : AzZModPow2 k) (n : ℕ) : (a.val >>> n).toNat < 2 ^ k := by
  rw [AzNat.toNat_hShiftRight, Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt

/-- **Left shift modulo `2^k` by a signed count** (Malachite's `mod_power_of_2_shl`):
`a 2^s mod 2^k` (`0` once `s ≥ k`), and `⌊a / 2^(−s)⌋` for `s < 0`. -/
def shl (a : AzZModPow2 k) (s : Int) : AzZModPow2 k :=
  if 0 ≤ s then (if k ≤ s.toNat then ofAzNat k 0 else ofAzNat k (a.val <<< s.toNat))
  else ⟨a.val >>> (-s).toNat, shiftRight_val_lt a _⟩

/-- **Right shift modulo `2^k` by a signed count** (Malachite's `mod_power_of_2_shr`). -/
def shr (a : AzZModPow2 k) (s : Int) : AzZModPow2 k := shl a (-s)

theorem lt_of_lt_pow_sub {r : AzNat} {j : ℕ} (h : r.toNat < 2 ^ (k - j)) : r.toNat < 2 ^ k :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

/-- **Division modulo `2^k`** (Malachite's `mod_power_of_2_div`): the least `q` with
`q y ≡ x (mod 2^k)`, `none` when there is none. -/
def div? (x y : AzZModPow2 k) : Option (AzZModPow2 k) :=
  match y.val.trailingZeros with
  | none => if x.val.limbs.size = 0 then some (ofAzNat k 0) else none
  | some s =>
    if x.val.isMultipleOfPow2 s then
      let yo : AzZModPow2 (k - s) := ofAzNat (k - s) (y.val >>> s)
      if h : yo.isOdd = true then
        let q := ofAzNat (k - s) ((x.val >>> s) * (yo.invOdd h).val)
        some ⟨q.val, lt_of_lt_pow_sub q.isLt⟩
      else none
    else none

end Azurite.AzZModPow2
