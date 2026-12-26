/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Basic
public import Azurite.AzBigExpFloat.Ziv
public import Azurite.AzBigExpFloat.Compare

@[expose] public section

/-!
# Fitting a result that is far out of range

For a huge `a` a value such as `e^a cos b` is far beyond the exponent range of `AzFloat`, and computing
it would mean an exponent with as many bits as `a` has integer bits.  `fitFar far r' r` avoids this: `r'`
is the result at a smaller argument, and when it is already far out of range (`farOver`, `farUnder`)
its fitted value is that of `r`, which is then not computed.  `Equiv/FitFar.lean` proves this.
-/

namespace Azurite.AzFloat

/-- Is the exponent above `maxExponent + 1`? -/
def farOver : AzBigExpFloat → Bool
  | .finite _ e _ _ _ => e.compareInt64 1073741824 == .gt
  | _ => false

/-- Is the exponent below `minExponent − 3`? -/
def farUnder : AzBigExpFloat → Bool
  | .finite _ e _ _ _ => e.compareInt64 (-1073741826) == .lt
  | _ => false

/-- The fitted `r'` if it is far out of range, and the fitted `r` otherwise. -/
def fitFar (far : AzBigExpFloat → Bool) (r' : AzBigExpFloat × Ordering)
    (r : Unit → AzBigExpFloat × Ordering) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if far r'.1 then fitRange r' p mode true else fitRange (r ()) p mode true

end Azurite.AzFloat
