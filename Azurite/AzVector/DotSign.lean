/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzVector.Dot
public import Azurite.AzNat.Basic
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.Add
public import Azurite.AzNat.Mul
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## The sign of a dot product

`AzNat.dotSign v w` is the sign of `v ⬝ w` for two vectors of natural numbers, as the ordering
of the dot product against `0`: `.gt` when some coordinate is nonzero in both vectors, `.eq`
otherwise.  Every term `vᵢ wᵢ` is nonnegative, so the sign needs no multiplication and no
addition — one pass over the coordinates testing for zero.  (The signed and rational versions,
where terms of both signs may cancel, are the point of `compareProduct`/`compareProducts`.)

Correctness: `Equiv/DotSign.lean` (`dotSign_eq`, `dotSign_eq_compare_dot`).
-/

namespace Azurite.AzNat

open Azurite (AzVector)

variable {n : Nat}

/-- **The sign of `v ⬝ w`** for natural vectors, as its ordering against `0`. -/
def dotSign (v w : AzVector AzNat n) : Ordering :=
  if (v.zip (fun a b => decide (a ≠ 0) && decide (b ≠ 0)) w).data.any id then .gt else .eq

end Azurite.AzNat

/-! ### Tests -/
