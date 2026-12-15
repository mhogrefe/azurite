/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ParseBase
import Azurite.AzNat.ShiftRoundWithOrdering
import Azurite.AzNat.ToStringBase

/-! Tests of `Azurite.AzNat.ShiftRoundWithOrdering`. -/

namespace Azurite

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def showSR (qc : AzNat × Ordering) : String × Ordering := (AzNat.toString qc.1, qc.2)

/-! ### `shiftRightRoundWithOrdering` -/

-- `o = .eq`: the plain rounded shift.
#guard showSR ((N "13").shiftRightRoundWithOrdering 2 .Floor .eq) == ("3", .lt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Ceiling .eq) == ("3", .eq)
-- Exact shift of an inexact value: the ordering passes through, except where the direction
-- of the rounding forces a step.
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Floor .lt) == ("3", .lt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Floor .gt) == ("2", .lt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Down .gt) == ("2", .lt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Ceiling .lt) == ("4", .gt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Up .lt) == ("4", .gt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Ceiling .gt) == ("3", .gt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Nearest .gt) == ("3", .gt)
#guard showSR ((N "12").shiftRightRoundWithOrdering 2 .Nearest .lt) == ("3", .lt)
#guard showSR ((N "5").shiftRightRoundWithOrdering 0 .Floor .gt) == ("4", .lt)
-- Nearest at a tie: the side of the exact value decides.
#guard showSR ((N "6").shiftRightRoundWithOrdering 2 .Nearest .gt) == ("1", .lt)
#guard showSR ((N "6").shiftRightRoundWithOrdering 2 .Nearest .lt) == ("2", .gt)
#guard showSR ((N "10").shiftRightRoundWithOrdering 2 .Nearest .gt) == ("2", .lt)
#guard showSR ((N "10").shiftRightRoundWithOrdering 2 .Nearest .lt) == ("3", .gt)
-- Inexact shifts: as for the value itself.
#guard showSR ((N "13").shiftRightRoundWithOrdering 2 .Floor .gt) == ("3", .lt)
#guard showSR ((N "13").shiftRightRoundWithOrdering 2 .Ceiling .lt) == ("4", .gt)
#guard showSR ((N "13").shiftRightRoundWithOrdering 2 .Nearest .lt) == ("3", .lt)
-- The impossible case `0` just below: `(0, .gt)` in every mode.
#guard showSR ((N "0").shiftRightRoundWithOrdering 3 .Floor .gt) == ("0", .gt)
#guard showSR ((N "0").shiftRightRoundWithOrdering 3 .Ceiling .gt) == ("0", .gt)
#guard showSR ((N "0").shiftRightRoundWithOrdering 3 .Nearest .gt) == ("0", .gt)
#guard showSR ((N "0").shiftRightRoundWithOrdering 3 .Ceiling .lt) == ("1", .gt)
#guard showSR ((N "0").shiftRightRoundWithOrdering 3 .Nearest .lt) == ("0", .lt)
-- Multi-limb values.
#guard showSR ((N "340282366920938463463374607431768211456").shiftRightRoundWithOrdering 64
    .Floor .gt) == ("18446744073709551615", .lt)
#guard showSR ((N "340282366920938463463374607431768211456").shiftRightRoundWithOrdering 65
    .Nearest .lt) == ("9223372036854775808", .lt)

-- Agreement with Malachite's naive form `(4n - o) >> (sh + 2)` on small values.
private def naiveArg (n : Nat) : Ordering → Nat
  | .lt => 4 * n + 1 | .eq => 4 * n | .gt => 4 * n - 1

#guard (List.range 70).all fun n => (List.range 6).all fun sh =>
  [RoundingMode.Floor, .Ceiling, .Down, .Up, .Nearest].all fun m =>
    [Ordering.lt, .eq, .gt].all fun o =>
      (n == 0 && o == .gt) ||
        showSR ((AzNat.ofNat n).shiftRightRoundWithOrdering sh m o) ==
          showSR ((AzNat.ofNat (naiveArg n o)).shiftRightRound m (sh + 2))

-- The `Exact` form.
#guard ((N "12").shiftRightExactWithOrdering? 2 .eq).map AzNat.toString == some "3"
#guard ((N "13").shiftRightExactWithOrdering? 2 .eq).isNone
#guard ((N "12").shiftRightExactWithOrdering? 2 .lt).isNone

/-! ### Shifts by signed counts -/

#guard showSR ((N "13").shiftLeftRound 3 .Floor) == ("104", .eq)
#guard showSR ((N "13").shiftLeftRound (-2) .Floor) == ("3", .lt)
#guard showSR ((N "13").shiftLeftRound (-2) .Ceiling) == ("4", .gt)
#guard showSR ((N "13").shiftLeftRound 0 .Nearest) == ("13", .eq)
#guard showSR ((N "13").shiftRightRoundInt 2 .Nearest) == ("3", .lt)
#guard showSR ((N "13").shiftRightRoundInt (-2) .Nearest) == ("52", .eq)
#guard showSR ((N "10").shiftRightRoundInt 2 .Nearest) == ("2", .lt)
#guard ((N "13").shiftLeftInt 2).toString == "52"
#guard ((N "13").shiftLeftInt (-2)).toString == "3"
#guard ((N "13").shiftRightInt 2).toString == "3"
#guard ((N "13").shiftRightInt (-2)).toString == "52"
#guard ((N "13").shiftRightInt 100).toString == "0"

end Azurite
