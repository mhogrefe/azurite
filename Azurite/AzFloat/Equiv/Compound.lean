/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Compound
public import Azurite.AzFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.Compound

@[expose] public section

/-!
# Correctness of the `AzFloat` compound function

`compoundPrecRound_eq`: the correctly rounded `Spec.compoundOpt`, fitted into the exponent range.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem compoundPrecRound_eq (x : AzFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    compoundPrecRound x n p mode
      = fitRange (roundVal p mode (Spec.compoundOpt n.toInt x.big.toVal)) p mode true := by
  rw [compoundPrecRound, AzBigExpFloat.compoundPrecRound_eq]

end Azurite.AzFloat
