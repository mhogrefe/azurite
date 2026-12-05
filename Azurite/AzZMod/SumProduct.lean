/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Pow
public import Azurite.AzNat.SumProduct
public import Azurite.AzNat.Parity

@[expose] public section

/-!
## Sums and products of lists of residues

The counterparts of `AzNat.sum`/`AzNat.product` in `ℤ / m` (Malachite's `mod_sum`,
`mod_product`):

* `sum` adds the residues as naturals and reduces once (at least `sumLazyMinLen` terms): the
  total is below `n m` for `n` terms, so the one division has a quotient of about `log₂ n`
  bits; shorter lists by modular additions.
* `product`: a zero factor gives zero at once.  Otherwise, for an odd modulus of at least two
  limbs and at least `montProductMinLen` factors, the factors are multiplied in Montgomery form
  *without converting them*: read as Montgomery forms, `x₁, …, xₙ` stand for `xᵢ R⁻¹`, so
  their Montgomery product, started from the form of `Rⁿ` (one `toMont` and a power), is the
  form of `∏ xᵢ`; one reduction costs about a multiplication instead of a division.  Otherwise
  a left fold of modular multiplications.
* `sumArray`/`productArray` take arrays.

Correctness: `Equiv/SumProduct.lean`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- Lists of at least this many terms are added as naturals and reduced once; shorter ones by
modular additions.  Timed 2026-12-04 (`benchmark az_zmod_sum_product`): reducing once is up to
3.4× slower at 2 terms, about even at 8, 1.2–1.4× faster from 64. -/
def sumLazyMinLen : ℕ := 16

/-- The sum of a list of residues: for long lists the values added as naturals, reduced once;
for short ones a fold of modular additions. -/
def sum [NeZero m.toNat] (l : List (AzZMod m)) : AzZMod m :=
  if sumLazyMinLen ≤ l.length then ofAzNat m (AzNat.sum (l.map val))
  else l.foldl (· + ·) 0

/-- The product of a list of residues in Montgomery form, for an odd modulus: the fold starts
from the Montgomery form of `Rⁿ` and multiplies the residues in as they are. -/
def productMont (hm : Odd m.toNat) (l : List (AzZMod m)) : AzZMod m :=
  let d : MontData m := ⟨AzNat.MontCtx.make m, rfl, hm⟩
  haveI := Mont.neZero_of_odd hm
  let r : Mont m := 1
  let q : Mont m := Azurite.slidingWindowPow (toMont (d := d) ⟨r.val, r.isLt⟩) l.length
  ofMont (d := d) (l.foldl (fun acc x => acc * (⟨x.val, x.isLt⟩ : Mont m)) q)

/-- Lists of at least this many factors are multiplied in Montgomery form (odd moduli of at
least two limbs).  Timed 2026-12-04 (`benchmark az_zmod_sum_product`): the setup (context,
power of `R`) costs 1.5 µs at one limb to 120 µs at 64 limbs, break-even at 16–32 factors;
from 64 factors 1.7× faster at two limbs down to 1.14× at 64 limbs.  At one limb a
Montgomery step is slower than a one-limb division, so the plain fold is kept there. -/
def montProductMinLen : ℕ := 32

/-- The product of a list of residues; a zero factor gives zero at once. -/
def product [NeZero m.toNat] (l : List (AzZMod m)) : AzZMod m :=
  if l.any (fun x => x.val.limbs.size == 0) then 0
  else if h : m.isOdd = true ∧ 2 ≤ m.limbs.size ∧ montProductMinLen ≤ l.length then
    productMont ((AzNat.isOdd_iff m).mp h.1) l
  else
    match l with
    | [] => 1
    | x :: xs => xs.foldl (· * ·) x

/-- The sum of an array of residues. -/
def sumArray [NeZero m.toNat] (a : Array (AzZMod m)) : AzZMod m := sum a.toList

/-- The product of an array of residues. -/
def productArray [NeZero m.toNat] (a : Array (AzZMod m)) : AzZMod m := product a.toList

end Azurite.AzZMod
