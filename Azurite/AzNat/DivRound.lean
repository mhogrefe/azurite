/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Add
public import Azurite.AzNat.Compare
public import Azurite.AzNat.CompareDouble
public import Azurite.AzNat.Div
public import Azurite.AzNat.Parity
public import Azurite.Rounding.Basic

@[expose] public section

namespace Azurite

/-- Divide `x` by `y` rounding according to `mode`. Returns `(quotient, ord)`
where `ord` records how the rounded value relates to the true real value `x/y`:
`.lt` if quotient < x/y, `.eq` if equal, `.gt` if greater.

Behavior for `y = 0` is unspecified (`divMod x 0 = (0, x)` by convention). -/
def AzNat.divRound (x y : AzNat) (mode : RoundingMode) :
    AzNat × Ordering :=
  let qr := x.divMod y
  let quotient := qr.1
  let remainder := qr.2
  if remainder.limbs.size = 0 then (quotient, .eq)
  else
    match mode with
    | .Floor | .Down => (quotient, .lt)
    | .Ceiling | .Up => (quotient.addUInt64 1, .gt)
    | .Nearest =>
      -- `y` against `2 · remainder`, without forming either `y / 2` or `2 · remainder`
      match cmpDouble y remainder with
      | .lt => (quotient.addUInt64 1, .gt)
      | .gt => (quotient, .lt)
      | .eq => if quotient.isOdd then (quotient.addUInt64 1, .gt) else (quotient, .lt)

end Azurite
