/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Recip
public import Azurite.AzBigExpFloat.Equiv.Div
public import Azurite.AzBigExpFloat.Equiv.Sum

@[expose] public section

/-!
# Equivalence: the reciprocal

`recipPrecRound_eq_liftVal : recipPrecRound y p mode = liftVal (fun a => Spec.div 1 a) y p mode`,
from the division specification with `one` as the dividend.
-/

namespace Azurite.AzBigExpFloat

/-- **The reciprocal is correctly rounded.** -/
theorem recipPrecRound_eq_liftVal (y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    recipPrecRound y p mode = liftVal (fun a => Spec.div 1 a) y p mode := by
  unfold recipPrecRound liftVal
  rw [divPrecRound_eq_liftVal₂, liftVal₂, toVal_one', Option.bind_some, EReal.coe_one]

end Azurite.AzBigExpFloat
