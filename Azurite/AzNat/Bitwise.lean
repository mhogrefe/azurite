/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.AzNat.OfLimbs
public import Azurite.AzInt.Add

@[expose] public section

/-!
# Bitwise AND, OR and XOR

Limb by limb (Malachite's `BitAnd`, `BitOr`, `BitXor` for `Natural`): AND over the shorter
operand's limbs, OR and XOR over the longer one's (a missing limb reads as `0`), then the
high zero limbs are trimmed (`ofLimbs`).  Linear time.  Instances `&&&`, `|||`, `^^^`; the
values are in `Equiv/Bitwise.lean`.

The bitwise complement `lnot x = −x − 1` (Malachite's `Not` for `Natural`) is an `AzInt`, the
complement of a natural number being negative.
-/

namespace Azurite.AzNat

/-- `op` applied to the limbs `0 … n − 1` of `a` and `b` (a missing limb reads as `0`). -/
def zipLimbs (op : UInt64 → UInt64 → UInt64) (n : Nat) (a b : AzNat) : Array UInt64 :=
  Array.ofFn fun (i : Fin n) => op (a.limbs.getD i 0) (b.limbs.getD i 0)

/-- **Bitwise AND.** -/
def land (a b : AzNat) : AzNat :=
  ofLimbs (zipLimbs (· &&& ·) (min a.limbs.size b.limbs.size) a b)

/-- **Bitwise OR.** -/
def lor (a b : AzNat) : AzNat :=
  ofLimbs (zipLimbs (· ||| ·) (max a.limbs.size b.limbs.size) a b)

/-- **Bitwise XOR.** -/
def xor (a b : AzNat) : AzNat :=
  ofLimbs (zipLimbs (· ^^^ ·) (max a.limbs.size b.limbs.size) a b)

instance : AndOp AzNat := ⟨land⟩
instance : OrOp AzNat := ⟨lor⟩
instance : XorOp AzNat := ⟨xor⟩

/-- **Bitwise NOT**: `−x − 1`, the two's-complement complement, as an `AzInt`. -/
def lnot (x : AzNat) : AzInt := AzInt.mkNorm false (x + 1)

/-- **Negation of a natural** (Malachite's `-n` on a `Natural`): `−n` as an `AzInt`. -/
def neg (x : AzNat) : AzInt := AzInt.mkNorm false x

end Azurite.AzNat
