/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.Parse
import Azurite.AzInt.ShiftRoundWithOrdering
import Azurite.AzInt.ToString
import Azurite.AzInt.Equiv.Basic

/-! Tests of `Azurite.AzInt.ShiftRoundWithOrdering`. -/

namespace Azurite

private def Z (s : String) : AzInt := (AzInt.parse s).get!

private def showSR (qc : AzInt × Ordering) : String × Ordering := (toString qc.1, qc.2)

#guard showSR ((Z "6").shiftRightRoundWithOrdering 2 .Nearest .gt) == ("1", .lt)
#guard showSR ((Z "-6").shiftRightRoundWithOrdering 2 .Nearest .gt) == ("-2", .lt)
#guard showSR ((Z "-6").shiftRightRoundWithOrdering 2 .Nearest .lt) == ("-1", .gt)
#guard showSR ((Z "-12").shiftRightRoundWithOrdering 2 .Floor .gt) == ("-4", .lt)
#guard showSR ((Z "-12").shiftRightRoundWithOrdering 2 .Floor .lt) == ("-3", .lt)
#guard showSR ((Z "-12").shiftRightRoundWithOrdering 2 .Ceiling .gt) == ("-3", .gt)
#guard showSR ((Z "-12").shiftRightRoundWithOrdering 2 .Down .gt) == ("-3", .gt)
#guard showSR ((Z "-12").shiftRightRoundWithOrdering 2 .Up .lt) == ("-3", .lt)
#guard showSR ((Z "-13").shiftRightRoundWithOrdering 2 .Floor .eq) == ("-4", .lt)
-- A zero takes the side of the exact value.
#guard showSR ((Z "0").shiftRightRoundWithOrdering 3 .Floor .gt) == ("-1", .lt)
#guard showSR ((Z "0").shiftRightRoundWithOrdering 3 .Ceiling .gt) == ("0", .gt)
#guard showSR ((Z "0").shiftRightRoundWithOrdering 3 .Floor .lt) == ("0", .lt)
#guard showSR ((Z "0").shiftRightRoundWithOrdering 3 .Up .lt) == ("1", .gt)
#guard showSR ((Z "0").shiftRightRoundWithOrdering 3 .Nearest .gt) == ("0", .gt)

-- Agreement with Malachite's naive form `(4z - o) >> (sh + 2)`.
private def naiveArg (z : Int) : Ordering → Int
  | .lt => 4 * z + 1 | .eq => 4 * z | .gt => 4 * z - 1

#guard (List.range 81).all fun i => (List.range 6).all fun sh =>
  [RoundingMode.Floor, .Ceiling, .Down, .Up, .Nearest].all fun m =>
    [Ordering.lt, .eq, .gt].all fun o =>
      let z : Int := (i : Int) - 40
      showSR ((AzInt.ofInt z).shiftRightRoundWithOrdering sh m o) ==
        showSR ((AzInt.ofInt (naiveArg z o)).shiftRightRound m (sh + 2))

#guard ((Z "-12").shiftRightExactWithOrdering? 2 .eq).map toString == some "-3"
#guard ((Z "-13").shiftRightExactWithOrdering? 2 .eq).isNone
#guard ((Z "-12").shiftRightExactWithOrdering? 2 .gt).isNone

end Azurite
