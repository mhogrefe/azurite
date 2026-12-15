/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.ShiftRightRound
public import Azurite.AzNat.ShiftRoundWithOrdering

/-!
# Rounded right shift of an inexact integer

`AzInt.shiftRightRoundWithOrdering z sh mode o` (Malachite's `shr_round_with_ordering` on
`Integer`): `z` stands for an exact value `x` with `compare z x = o`, and the result is
`x / 2^sh` rounded in `mode`, with how it compares with `x / 2^sh`. Specified in
`Equiv/ShiftRoundWithOrdering.lean` as the rounded shift of `4z - o` by `sh + 2`.
-/

@[expose] public section

namespace Azurite

/-- Whether the exact value behind `z` (with ordering `o`) is nonnegative. A zero takes the
side the exact value lies on, so a zero lying just above a negative value counts as
negative. -/
def AzInt.exactSign (z : AzInt) (o : Ordering) : Bool :=
  if z.abs.limbs.size = 0 then o != .gt else z.sign

/-- **Rounded right shift of an inexact integer** (Malachite's `shr_round_with_ordering`):
the magnitude is shifted by `AzNat.shiftRightRoundWithOrdering`, in the negated mode and with
the reversed ordering when the exact value is negative. -/
def AzInt.shiftRightRoundWithOrdering (z : AzInt) (sh : Nat) (mode : RoundingMode)
    (o : Ordering) : AzInt × Ordering :=
  if z.exactSign o then
    let r := z.abs.shiftRightRoundWithOrdering sh mode o
    (AzInt.mkNorm true r.1, r.2)
  else
    let r := z.abs.shiftRightRoundWithOrdering sh (-mode) o.swap
    (AzInt.mkNorm false r.1, r.2.swap)

/-- The `Exact` form: `some (z >> sh)` when `o = .eq` and the shift is exact, `none` where
Malachite panics. -/
def AzInt.shiftRightExactWithOrdering? (z : AzInt) (sh : Nat) (o : Ordering) :
    Option AzInt :=
  (z.abs.shiftRightExactWithOrdering? sh o).map (AzInt.mkNorm z.sign)

end Azurite
