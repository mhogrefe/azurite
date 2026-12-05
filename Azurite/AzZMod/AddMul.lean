/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Basic
public import Azurite.AzNat.AddMul
public import Azurite.AzZMod.Pow

@[expose] public section

/-!
## Fused multiply-add in `ℤ / m`

Malachite's `mod_add_mul` and `mod_sub_mul` on residues:

* `addMul a b c = a + b c`: `AzNat.addMul` on the residues (one fused pass when `b` or `c` is
  a single limb), then one reduction — one division instead of a reduced product followed by a
  modular addition.
* `subMul a b c = a - b c`: the product reduced, then a modular subtraction.
* `addMulShl a b c s = a + b c 2^s`, `subMulShl a b c s = a - b c 2^s` (Malachite's
  `mod_add_mul_shl`, `mod_sub_mul_shl`): for a shift of at most `shlDirectMaxBits m` bits the
  natural `b c 2^s` is formed (`AzNat.addMulShl` for the sum) and reduced once; for a longer
  shift `2^s mod m` is a modular power, so the cost grows with `log s`, not with `s`.

Correctness: `Equiv/AddMul.lean`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- `a + b c` modulo `m`: the natural `a + b c` (below `m + m²`), reduced once. -/
def addMul [NeZero m.toNat] (a b c : AzZMod m) : AzZMod m :=
  ofAzNat m (AzNat.addMul a.val b.val c.val)

/-- `a - b c` modulo `m`: the product reduced, then subtracted. -/
def subMul [NeZero m.toNat] (a b c : AzZMod m) : AzZMod m :=
  a - ofAzNat m (b.val * c.val)

/-- Shifts of at most this many bits are applied to the natural before the one reduction;
longer ones go through `2^s mod m`.  Untimed. -/
def shlDirectMaxBits (m : AzNat) : ℕ := 256 * (m.limbs.size + 1)

/-- `t 2^s` modulo `m`: the shifted natural reduced once for a short shift, else `t mod m`
times the modular power `2^s`. -/
def shlMod [NeZero m.toNat] (t : AzNat) (s : ℕ) : AzZMod m :=
  if s ≤ shlDirectMaxBits m then ofAzNat m (t <<< s)
  else ofAzNat m t * (ofNat m 2).pow s

/-- `a + b c 2^s` modulo `m`. -/
def addMulShl [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) : AzZMod m :=
  if s ≤ shlDirectMaxBits m then ofAzNat m (AzNat.addMulShl a.val b.val c.val s)
  else a + shlMod (b.val * c.val) s

/-- `a - b c 2^s` modulo `m`. -/
def subMulShl [NeZero m.toNat] (a b c : AzZMod m) (s : ℕ) : AzZMod m :=
  a - shlMod (b.val * c.val) s

end Azurite.AzZMod
