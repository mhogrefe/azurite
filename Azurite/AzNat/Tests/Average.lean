/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Average

namespace Azurite.AzNat

private def avg (l : List Nat) (mode : RoundingMode) : Option (Nat × Ordering) :=
  (averageRound (l.map ofNat) mode).map fun r => (r.1.toNat, r.2)

#guard average [] == none
#guard averageRound [] .Floor == none
#guard average [ofNat 7] == some (ofNat 7)
#guard average [ofNat 1, ofNat 2] == some (ofNat 2)
#guard average [ofNat 2, ofNat 3] == some (ofNat 2)
#guard average [ofNat 1, ofNat 2, ofNat 4] == some (ofNat 2)
#guard average [ofNat 1, ofNat 2, ofNat 5] == some (ofNat 3)
#guard avg [1, 2] .Floor == some (1, .lt)
#guard avg [1, 2] .Ceiling == some (2, .gt)
#guard avg [1, 2] .Down == some (1, .lt)
#guard avg [1, 2] .Up == some (2, .gt)
#guard avg [1, 2] .Nearest == some (2, .gt)
#guard avg [3, 4] .Nearest == some (4, .gt)
#guard avg [2, 4, 6] .Nearest == some (4, .eq)
#guard avg [0, 0, 1] .Nearest == some (0, .lt)
#guard avg [0, 1, 1] .Nearest == some (1, .gt)
#guard avg [0, 0, 0] .Ceiling == some (0, .eq)
#guard avg [2 ^ 200, 2 ^ 200 + 1] .Floor == some (2 ^ 200, .lt)
#guard avg [2 ^ 200, 2 ^ 200 + 1] .Nearest == some (2 ^ 200, .lt)
#guard avg [2 ^ 200 + 1, 2 ^ 200 + 2] .Nearest == some (2 ^ 200 + 2, .gt)
#guard avg ((List.range 100).map (· ^ 3)) .Floor == some (((List.range 100).map (· ^ 3)).sum / 100, .eq)

end Azurite.AzNat
