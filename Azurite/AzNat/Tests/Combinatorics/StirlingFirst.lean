/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Factorial
import Azurite.AzNat.Combinatorics.StirlingFirst
import Azurite.AzNat.ToStringBase

namespace Azurite.AzNat

/-! `#guard` tests for `unsignedStirlingFirst`; expected values from Python (the recurrence on
full rows, checked against `(n − 1)!` and `C(n, 2)`). -/

private def S (n k : Nat) : String := (unsignedStirlingFirst n k).toString

-- rows 0 … 8 (both bands: k ≤ n − k by columns, k > n − k by diagonals)
#guard (List.range 1).map (S 0) == ["1"]
#guard (List.range 2).map (S 1) == ["0", "1"]
#guard (List.range 3).map (S 2) == ["0", "1", "1"]
#guard (List.range 4).map (S 3) == ["0", "2", "3", "1"]
#guard (List.range 5).map (S 4) == ["0", "6", "11", "6", "1"]
#guard (List.range 6).map (S 5) == ["0", "24", "50", "35", "10", "1"]
#guard (List.range 7).map (S 6) == ["0", "120", "274", "225", "85", "15", "1"]
#guard (List.range 8).map (S 7) == ["0", "720", "1764", "1624", "735", "175", "21", "1"]
#guard (List.range 9).map (S 8) == ["0", "5040", "13068", "13132", "6769", "1960", "322", "28", "1"]

-- beyond the row: 0
#guard S 0 1 == "0"
#guard S 5 6 == "0"
#guard S 3 100 == "0"

-- c(n, 1) = (n − 1)!, c(n, n − 1) = C(n, 2)
#guard S 100 1 == (factorial 99).toString
#guard S 100 99 == "4950"

-- larger values
#guard S 10 3 == "1172700"
#guard S 20 10 == "381922055502195"
#guard S 100 50 == 
  "31832227823529643847443541207296860641756094393970550637175786687692271130718363" ++
  "82198739697421125692626030268475"
#guard S 100 97 == "19410063750"
#guard S 100 99 == "4950"
#guard S 300 2 == 
  "64061209519638915839516212451528423478732357269429023658671993945145997684960789" ++
  "88672153101548082118370312095255821099972201492486967417578715962533670666267702" ++
  "18110803719626103780915756771251966931269500522076984431166029779214982670982309" ++
  "09894881085848093095063004676430928073761345510060402910092588692745798118343957" ++
  "76869797043330016564063865021402907029569586415714798041208459718967149580378360" ++
  "94283136558812670584369044247409046202719342538361653621962453507254136639457120" ++
  "28285019715680424450999444560755211463735991813158257669324144640000000000000000" ++
  "00000000000000000000000000000000000000000000000000000"
#guard S 300 150 == 
  "33073262151043048018531729652087701312481765554078606725876519448436742125950728" ++
  "45416051006057815641088957551108364324906346424195380228744487978813615225789573" ++
  "00510693837989240943402144254782845987223167740705947556564352236905577455261120" ++
  "55751301784706035474588232685017923374053999303929195184042346810723063545965440" ++
  "65757383869767320583175235840124641748872288492259054243695130440816980826644384" ++
  "774661375"
#guard S 300 298 == "1001283725"

-- the product tree directly (rows 1 … 8; the dispatcher uses it for 4 min(k, n − k) > n)
private def T (n k : Nat) : String := ((risingProduct 0 n).coeff k).toString

#guard (List.range 2).map (T 1) == ["0", "1"]
#guard (List.range 3).map (T 2) == ["0", "1", "1"]
#guard (List.range 4).map (T 3) == ["0", "2", "3", "1"]
#guard (List.range 5).map (T 4) == ["0", "6", "11", "6", "1"]
#guard (List.range 6).map (T 5) == ["0", "24", "50", "35", "10", "1"]
#guard (List.range 7).map (T 6) == ["0", "120", "274", "225", "85", "15", "1"]
#guard (List.range 8).map (T 7) == ["0", "720", "1764", "1624", "735", "175", "21", "1"]
#guard (List.range 9).map (T 8) == ["0", "5040", "13068", "13132", "6769", "1960", "322", "28", "1"]

-- the tree with its top coefficient as a sum agrees with the band on rows 2 … 30
#guard (List.range 29).all fun i => (List.range (i + 3)).all fun k =>
  unsignedStirlingFirstTree (i + 2) k == unsignedStirlingFirstBand (i + 2) k

-- tree and band agree on the whole of row 80 (k = 21 … 59 go through the tree)
#guard (List.range 81).all fun k =>
  unsignedStirlingFirst 80 k == unsignedStirlingFirstBand 80 k

end Azurite.AzNat
