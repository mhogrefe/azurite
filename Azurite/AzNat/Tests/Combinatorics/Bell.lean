/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Bell

/-! Tests of `Azurite.AzNat.Combinatorics.Bell`. -/

section Tests

open Azurite Azurite.AzNat

private def B (n : Nat) : List String := (bellNumbersPrefix n).map AzNat.toString

#guard B 0 == []
#guard B 1 == ["1"]
#guard B 6 == ["1", "1", "2", "5", "15", "52"]
#guard B 16 == ["1", "1", "2", "5", "15", "52", "203", "877", "4140", "21147", "115975", "678570",
  "4213597", "27644437", "190899322", "1382958545"]
#guard (B 21).getLast! == "51724158235372"
#guard (B 31).getLast! == "846749014511809332450147"
#guard (B 41).getLast! == "157450588391204931289324344702531067"
#guard (bellNumbersPrefix 500).length == 500
-- the recurrence `B_{n+1} = Σ_{k ≤ n} C(n, k) B_k`
#guard
  let b := (bellNumbersPrefix 80).toArray
  (List.range 79).all fun n =>
    b[n + 1]! == sum ((List.range (n + 1)).map fun k => binomial (ofNat n) k * b[k]!)
-- the single-value function agrees with the prefix
#guard AzNat.toString (bellNumber 0) == "1"
#guard AzNat.toString (bellNumber 1) == "1"
#guard AzNat.toString (bellNumber 5) == "52"
#guard AzNat.toString (bellNumber 20) == "51724158235372"
#guard AzNat.toString (bellNumber 40) == "157450588391204931289324344702531067"
#guard
  let b := (bellNumbersPrefix 120).toArray
  (List.range 120).all fun n => bellNumber n == b[n]!
#guard bellNumber 300 == (bellNumbersPrefix 301).getLast!
#guard dobinskiTerms 1 == 2       -- `2! > 1`
#guard dobinskiTerms 10 == 15     -- `15! > 10^11 > 14!`

end Tests
