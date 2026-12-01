/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.BalancedProduct
public import Azurite.AzNat.Add
public import Azurite.AzNat.Mul
public import Azurite.AzNat.ToStringBase
public import Azurite.AzNat.ParseBase
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Sums and products of lists

`sum` is a plain left fold — addition is linear, so nothing is gained by reordering — while
`product` is the balanced tree of pairwise products (`Azurite.balancedProduct`), which keeps the
operands of every multiplication of similar size so that the subquadratic algorithms apply
throughout.  `sumArray`/`productArray` are the `Array` entry points.
-/

namespace Azurite.AzNat

/-- The sum of a list, by a left fold. -/
def sum (l : List AzNat) : AzNat := l.foldl (· + ·) 0

/-- The product of a list, by a balanced tree of pairwise products; a zero factor gives zero at
once. -/
def product (l : List AzNat) : AzNat :=
  if l.any (fun x => decide (x = 0)) then 0 else Azurite.balancedProduct l

/-- The sum of an array. -/
def sumArray (a : Array AzNat) : AzNat := sum a.toList

/-- The product of an array, by a balanced tree of pairwise products. -/
def productArray (a : Array AzNat) : AzNat := product a.toList

end Azurite.AzNat

/-! ### Tests -/
