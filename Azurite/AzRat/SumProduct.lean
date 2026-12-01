/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.BalancedProduct
public import Azurite.AzRat.Add
public import Azurite.AzRat.Mul
public import Azurite.AzRat.Parse
public import Azurite.AzRat.ToString
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Sums and products of lists of rationals

Both `sum` and `product` use balanced trees (`Azurite.balancedSum`, `Azurite.balancedProduct`):
adding rationals costs a gcd and multiplications of the numerators and denominators, so unlike
for integers a left fold would keep combining a large accumulator with small terms, while the
tree keeps the operands of every operation of similar size.  `sumArray`/`productArray` take
arrays.
-/

namespace Azurite.AzRat

/-- The sum of a list, by a balanced tree of pairwise sums. -/
def sum (l : List AzRat) : AzRat := Azurite.balancedSum l

/-- The product of a list, by a balanced tree of pairwise products; a zero factor gives zero at
once. -/
def product (l : List AzRat) : AzRat :=
  if l.any (fun x => decide (x = 0)) then 0 else Azurite.balancedProduct l

/-- The sum of an array, by a balanced tree of pairwise sums. -/
def sumArray (a : Array AzRat) : AzRat := sum a.toList

/-- The product of an array, by a balanced tree of pairwise products. -/
def productArray (a : Array AzRat) : AzRat := product a.toList

end Azurite.AzRat

/-! ### Tests -/
