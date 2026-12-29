/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Dot
public import Azurite.AzFloat.Equiv.Misc
public import Azurite.AzBigExpFloat.Equiv.Dot

@[expose] public section

/-!
# Correctness of dot products on `AzFloat`

`dotPrecRound_eq`: for all lists the result is the fitted correct rounding of `Spec.dot`, the sum of the exact products.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

/-- **The dot product**, for all lists. -/
theorem dotPrecRound_eq (xs ys : List AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) : dotPrecRound xs ys p mode
    = fitRange (roundVal p mode (Spec.dot (xs.map fun x => x.big.toVal) (ys.map fun x => x.big.toVal))) p mode
      (sumZeroSign (List.zipWith productSignModel xs ys) mode) := by
  rw [dotPrecRound, AzBigExpFloat.dotPrecRound_eq, List.map_map, List.map_map]
  rfl

end Azurite.AzFloat
