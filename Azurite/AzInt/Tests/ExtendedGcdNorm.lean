/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.ExtendedGcdNorm

/-! Tests of `Azurite.AzNat.extendedGcd` (Malachite's normalized `extended_gcd`). -/

namespace Azurite.AzNat

private def eg (a b : Nat) : Nat × Int × Int :=
  let r := extendedGcd (ofNat a) (ofNat b)
  (r.1.toNat, r.2.1.toInt, r.2.2.toInt)

/-- Malachite's documented contract, with the balanced `x`. -/
private def ok (a b : Nat) : Bool :=
  let (g, x, y) := eg a b
  if a == 0 && b == 0 then (g, x, y) == (0, 0, 0)
  else if b != 0 && a % b == 0 then (g, x, y) == (b, 0, 1)
  else if a != 0 && b % a == 0 then (g, x, y) == (a, 1, 0)
  else
    let g' := Nat.gcd a b
    let b' : Int := (b / g' : Nat)
    let a' : Int := (a / g' : Nat)
    g == g' && x * a + y * b == g' && -b' < 2 * x && 2 * x ≤ b' && -a' < 2 * y && 2 * y ≤ a'

#guard (List.range 60).all fun a => (List.range 60).all fun b => ok a b
#guard eg 0 0 == (0, 0, 0)
#guard eg 6 0 == (6, 1, 0)
#guard eg 0 6 == (6, 0, 1)
#guard eg 6 6 == (6, 0, 1)
#guard eg 6 12 == (6, 1, 0)
#guard eg 240 46 == (2, -9, 47)
-- `b' = 2`: the tie `x = b'/2` is taken positive
#guard eg 3 2 == (1, 1, -1)
-- large operands (above the half-binary threshold of `AzInt.egcd`)
#guard
  let a := 3 ^ 4000 + 17
  let b := 2 ^ 6000 + 5
  ok a b

end Azurite.AzNat
