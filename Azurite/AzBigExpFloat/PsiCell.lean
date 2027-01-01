/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.DigammaBracket
public import Azurite.AzBigExpFloat.RoundToInteger
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Bounds of `ψ` on an interval without poles

`ψ` increases between two consecutive poles, so its values at the ends of an interval bound it there.
-/

namespace Azurite.AzBigExpFloat

/-- Are `lo ≤ hi` in one interval without poles of `Γ`? -/
def sameCell (lo hi : AzBigExpFloat) : Bool :=
  lt zero lo || (lt hi zero && !isInteger lo && !isInteger hi && (truncToAzInt lo == truncToAzInt hi))

/-- Bounds `l ≤ ψ ≤ u` on `[lo, hi]`, an interval without poles. -/
def psiOn (lo hi : AzBigExpFloat) : Option (AzBigExpFloat × AzBigExpFloat) :=
  if sameCell lo hi then
    match digammaEncl lo (expOf lo) (lt zero lo) 64, digammaEncl hi (expOf hi) (lt zero hi) 64 with
    | some A, some C => some (A.1, C.2)
    | _, _ => none
  else none

end Azurite.AzBigExpFloat
