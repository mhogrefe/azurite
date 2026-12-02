/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SumProduct
public import Azurite.AzNat.DivRound

@[expose] public section

/-!
# The average of a list

`averageRound l mode` is the mean `(∑ l) / |l|` rounded to a natural number in `mode`, with the
`Ordering` of the result against the exact mean: `AzNat.sum` followed by one `AzNat.divRound`.
`average` rounds to nearest (ties to even).  The empty list has no average (`none`).
Correctness: `Equiv/Average.lean`.
-/

namespace Azurite.AzNat

/-- The mean of `l` rounded in `mode`, and how it compares with the exact mean; `none` for the
empty list. -/
def averageRound (l : List AzNat) (mode : RoundingMode) : Option (AzNat × Ordering) :=
  if l.isEmpty then none else some ((sum l).divRound (ofNat l.length) mode)

/-- The mean of `l` rounded to nearest (ties to even); `none` for the empty list. -/
def average (l : List AzNat) : Option AzNat := (averageRound l .Nearest).map (·.1)

end Azurite.AzNat
