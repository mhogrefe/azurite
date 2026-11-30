/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Landau

/-! Tests of `Azurite.AzNat.Combinatorics.Landau`. -/

section Tests

open Azurite Azurite.AzNat

private def L (n : Nat) : List String := (landauFunctionPrefix n).map AzNat.toString

#guard L 0 == []
#guard L 1 == ["1"]
#guard L 13 == ["1", "1", "2", "3", "4", "6", "6", "12", "15", "20", "30", "30", "60"]
-- OEIS A000793
#guard L 30 == ["1", "1", "2", "3", "4", "6", "6", "12", "15", "20", "30", "30", "60", "60",
  "84", "105", "140", "210", "210", "420", "420", "420", "420", "840", "840", "1260", "1260",
  "1540", "2310", "2520"]
#guard (L 60).drop 50 == ["180180", "180180", "180180", "360360", "360360", "360360", "360360",
  "471240", "510510", "556920"]
#guard (L 101).getLast! == "232792560"
#guard (landauFunctionPrefix 500).length == 500
-- `g` is nondecreasing, and `g(m) ≤ g(m − 1) · m`
#guard
  let g := (landauFunctionPrefix 300).toArray
  (List.range 299).all fun m => g[m]! ≤ g[m + 1]! && g[m + 1]! ≤ g[m]! * ofNat (m + 1)

end Tests
