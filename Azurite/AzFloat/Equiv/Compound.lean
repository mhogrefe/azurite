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
public import Azurite.AzBigExpFloat.Equiv.CompoundRat

@[expose] public section

/-!
# Correctness of the `AzFloat` compound function

`compoundPrecRound_eq`, `compoundRatPrecRound_eq`: the correctly rounded `Spec.compoundOpt`, fitted
into the exponent range.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem compoundPrecRound_eq (x : AzFloat) (n : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    compoundPrecRound x n p mode
      = fitRange (roundVal p mode (Spec.compoundOpt n.toInt x.big.toVal)) p mode true := by
  rw [compoundPrecRound, AzBigExpFloat.compoundPrecRound_eq]

theorem compoundRatPrecRound_eq (q : AzRat) (n : AzInt) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    compoundRatPrecRound q n p mode = fitRange (roundVal p mode
      (Spec.compoundOpt n.toInt (some ((AzRat.toRat q : ℝ) : EReal)))) p mode true := by
  rw [compoundRatPrecRound, AzBigExpFloat.compoundRatPrecRound_eq]

end Azurite.AzFloat
