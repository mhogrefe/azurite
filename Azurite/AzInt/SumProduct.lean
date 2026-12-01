/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.BalancedProduct
public import Azurite.AzInt.Add
public import Azurite.AzInt.Mul
public import Azurite.AzInt.Parse
public import Azurite.AzInt.ToString
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Sums and products of lists of integers

The integer counterparts of `AzNat.sum`/`AzNat.product`: `sum` is a left fold, `product` the
balanced tree of pairwise products (`Azurite.balancedProduct`), which keeps the magnitudes of the
operands of every multiplication similar; `sumArray`/`productArray` take arrays.
-/

namespace Azurite.AzInt

/-- The sum of a list, by a left fold. -/
def sum (l : List AzInt) : AzInt := l.foldl (· + ·) 0

/-- The product of a list, by a balanced tree of pairwise products; a zero factor gives zero at
once. -/
def product (l : List AzInt) : AzInt :=
  if l.any (fun x => decide (x = 0)) then 0 else Azurite.balancedProduct l

/-- The sum of an array. -/
def sumArray (a : Array AzInt) : AzInt := sum a.toList

/-- The product of an array, by a balanced tree of pairwise products. -/
def productArray (a : Array AzInt) : AzInt := product a.toList

end Azurite.AzInt

/-! ### Tests -/
