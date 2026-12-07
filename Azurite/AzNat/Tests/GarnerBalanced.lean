/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.GarnerBalanced
import Azurite.AzInt.ToString

/-! Tests of `Azurite.AzNat.GarnerBalanced` (expected values computed with Python). -/

namespace Azurite

namespace AzNat

section Tests

private def parse' (s : String) : AzNat := (AzNat.parse s).get!

/-- The balanced CRT representative of small residues, printed. -/
private def balanced (ms ns : List Nat) : String :=
  AzInt.toString (garnerBalanced (ms.map ofNat) (ns.map ofNat))

-- Malachite's example: 8 is 2 mod 3 and 3 mod 5, and its balanced representative mod 15 is −7
#guard balanced [3, 5] [2, 3] == "-7"
-- the representative in `[0, P)` when it is at most `P/2`, otherwise that minus `P`
#guard balanced [3, 5, 7] [2, 3, 2] == "23"
#guard balanced [3, 5, 7] [1, 2, 3] == "52"
#guard balanced [2, 3] [1, 2] == "-1"
#guard balanced [4, 9] [2, 7] == "-2"
-- a tie `x = P/2` is positive
#guard balanced [4, 9] [2, 0] == "18"
#guard balanced [2] [1] == "1"
-- one modulus
#guard balanced [7] [5] == "-2"
#guard balanced [7] [3] == "3"
#guard balanced [1] [0] == "0"
-- multi-limb moduli `2^67` and `2^67 − 1`; residues `−1` modulo both give `−1`
#guard AzInt.toString (garnerBalanced
    [parse' "147573952589676412928", parse' "147573952589676412927"]
    [parse' "5", parse' "7"]) == "295147905179352825861"
#guard AzInt.toString (garnerBalanced
    [parse' "147573952589676412928", parse' "147573952589676412927"]
    [parse' "147573952589676412927", parse' "147573952589676412926"]) == "-1"

end Tests

end AzNat

end Azurite
