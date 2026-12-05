/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZModPow2.Basic
public import Azurite.AzNat.SumProduct

@[expose] public section

/-!
## Sums and products of lists of residues modulo `2^k`

The counterparts of `AzNat.sum`/`AzNat.product` in `ℤ / 2^k` (Malachite's
`mod_power_of_2_sum`, `mod_power_of_2_product`):

* `sum` adds the residues as naturals and keeps the low `k` bits once at the end.
* `product`: a zero factor gives zero at once; otherwise a left fold of low products (each
  multiplication computes only the low `k` bits, `AzNat.mulDispatchModPow2`).
* `sumArray`/`productArray` take arrays.

Correctness: `Equiv/SumProduct.lean`.
-/

namespace Azurite.AzZModPow2

variable {k : ℕ}

/-- The sum of a list of residues: the values added as naturals, the low `k` bits kept once. -/
def sum (l : List (AzZModPow2 k)) : AzZModPow2 k :=
  ofAzNat k (AzNat.sum (l.map val))

/-- The product of a list of residues, by a left fold of low products; a zero factor gives
zero at once. -/
def product (l : List (AzZModPow2 k)) : AzZModPow2 k :=
  if l.any (fun x => x.val.limbs.size == 0) then 0
  else
    match l with
    | [] => 1
    | x :: xs => xs.foldl (· * ·) x

/-- The sum of an array of residues. -/
def sumArray (a : Array (AzZModPow2 k)) : AzZModPow2 k := sum a.toList

/-- The product of an array of residues. -/
def productArray (a : Array (AzZModPow2 k)) : AzZModPow2 k := product a.toList

end Azurite.AzZModPow2
