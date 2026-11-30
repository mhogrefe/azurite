/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Factorial

/-! Tests of `Azurite.AzNat.Combinatorics.Factorial`. -/

section Tests

open Azurite Azurite.AzNat

private def F (n : Nat) : String := AzNat.toString (factorial n)

#guard F 0 == "1"
#guard F 1 == "1"
#guard F 2 == "2"
#guard F 3 == "6"
#guard F 4 == "24"
#guard F 5 == "120"
#guard F 6 == "720"
#guard F 7 == "5040"
#guard F 10 == "3628800"
#guard F 20 == "2432902008176640000"
#guard F 25 == "15511210043330985984000000"
#guard F 30 == "265252859812191058636308480000000"
#guard F 50 == "30414093201713378043612608166064768844377641568960512000000000000"
#guard F 100 == "9332621544394415268169923885626670049071596826438162146859296389521759999322991"
  ++ "5608941463976156518286253697920827223758251185210916864000000000000000000000000"
-- `1000!` has 2568 digits and ends in 249 zeros; its leading digits
#guard (F 1000).length == 2568
#guard (F 1000).take 20 == "40238726007709377354"
#guard (F 1000).drop (2568 - 30) == "000000000000000000000000000000"
-- agreement with the plain product `1 · 2 ⋯ n`
private def naive (n : Nat) : AzNat := (List.range n).foldl (fun acc i => acc * ofNat (i + 1)) 1
#guard (List.range 400).all fun n => factorial n == naive n
#guard factorial 2500 == naive 2500
-- the pieces
#guard legendreExp 2 10 10 == 8                    -- `v₂(10!) = 5 + 2 + 1`
#guard legendreExp 5 100 100 == 24                 -- `v₅(100!) = 20 + 4`
#guard legendreExp 7 6 6 == 0

end Tests
