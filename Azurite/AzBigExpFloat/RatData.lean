/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Conversion

@[expose] public section

/-!
## The rational data of a rounded float, for proofs by kernel evaluation

A proof can use an AzBigExpFloat computation by letting the kernel evaluate it (`decide +kernel`; no
axiom beyond the three standard ones).  The statement to decide must not compare two floats
structurally — the kernel would unify the two computations symbolically instead of evaluating
them — so the result is compared through natural numbers:

`ratData r = some (s, n, d)` says that the float of the result `r` is finite with the value
`n / d` (`s = true`) or `−n / d` (`s = false`), in lowest terms.

```
set_option maxRecDepth 100000 in
theorem pi_floor_40 :
    ratData (piPrecRound 40 .Floor) = some (true, 863554413089, 274877906944) := by
  decide +kernel
```

`Equiv/RatData.lean` turns such a fact into a statement about real numbers: `toVal_of_ratData`
(the value of the float), and for a correctly rounded result `r = roundVal p mode (some v)`
the bounds `ratData_floor_le` (`.Floor`: `±n/d ≤ v`) and `le_ratData_ceiling` (`.Ceiling`:
`v ≤ ±n/d`).  `AzBigExpFloat/Tests/KernelEval.lean` has a complete example.
-/

namespace Azurite.AzBigExpFloat

/-- **The data of a rounded float**: the sign (`true` for `≥ 0`), numerator and denominator of
its rational value, `none` for `NaN` and the infinities. -/
def ratData (r : AzBigExpFloat × Ordering) : Option (Bool × ℕ × ℕ) :=
  r.1.toAzRat?.map fun q => (q.sign, q.num.toNat, q.den.toNat)

end Azurite.AzBigExpFloat
