/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.StirlingSecond
import Azurite.AzNat.ToStringBase

namespace Azurite.AzNat

/-! `#guard` tests for `stirlingSecond`; expected values from Python (the recurrence on full
rows, checked against the explicit formula). -/

private def S (n k : Nat) : String := (stirlingSecond n k).toString

-- rows 0 … 8 (all through the diagonal band, 13 (n − k) ≤ 130)
#guard (List.range 1).map (S 0) == ["1"]
#guard (List.range 2).map (S 1) == ["0", "1"]
#guard (List.range 3).map (S 2) == ["0", "1", "1"]
#guard (List.range 4).map (S 3) == ["0", "1", "3", "1"]
#guard (List.range 5).map (S 4) == ["0", "1", "7", "6", "1"]
#guard (List.range 6).map (S 5) == ["0", "1", "15", "25", "10", "1"]
#guard (List.range 7).map (S 6) == ["0", "1", "31", "90", "65", "15", "1"]
#guard (List.range 8).map (S 7) == ["0", "1", "63", "301", "350", "140", "21", "1"]
#guard (List.range 9).map (S 8) == ["0", "1", "127", "966", "1701", "1050", "266", "28", "1"]

-- beyond the row: 0
#guard S 0 1 == "0"
#guard S 5 6 == "0"
#guard S 3 100 == "0"

-- the formula and the band agree on rows 0 … 40
#guard (List.range 41).all fun n => (List.range (n + 1)).all fun k =>
  stirlingSecondFormula n k == stirlingSecondDiag n k

-- S(n, 1) = 1, S(n, 2) = 2^(n−1) − 1, S(n, n − 1) = C(n, 2)
#guard S 100 1 == "1"
#guard S 100 2 == toString (2 ^ 99 - 1)
#guard S 100 99 == "4950"

-- larger values (k = 89, 90 on both sides of the switch at n − k = 10 for n = 100)
#guard S 10 3 == "9330"
#guard S 20 10 == "5917584964655"
#guard S 30 2 == "536870911"
#guard S 100 5 == "65738408701461898606895733752711432902699495364788241645840659777500"
#guard S 100 50 == 
  "43098323700936634042151430154725869594352028961434061391244174113128031905885378" ++
  "3145598261659992013900"
#guard S 100 89 == "234173954656563770289774776420250"
#guard S 100 90 == "692829506156717558646880139550"
#guard S 100 98 == "11925375"
#guard S 300 150 == 
  "32146617718582121679883074107775248597604142244944920458150903230924234167611067" ++
  "35864746182525999540581627528659531613576366367769013234375881060784550195952722" ++
  "09750029195835832039024466977349107697439564577248146800503244209345183841552509" ++
  "87998008872002622126827093794096512668515777397905824777463279214836741627882968" ++
  "02281430515833455408701539614384030526436078660103442157200"
#guard S 300 290 == "6046910892456636121800078418487534474025"

-- the factor table read by `powCached` (smallest prime factors; 0 for 0, 1 and primes)
#guard smallestFactors 16 == #[0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3]

end Azurite.AzNat
