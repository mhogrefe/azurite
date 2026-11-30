/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzVector.DotSignInt

/-! Tests of `Azurite.AzVector.DotSignInt`. -/

open Azurite (AzVector)

section Tests

open Azurite Azurite.AzInt

private def V (l : List String) (h : l.length = n := by decide) : AzVector AzInt n :=
  AzVector.ofList (l.map fun s => (AzInt.parse s).get!) (by simpa using h)

#guard dotSign (V (n := 0) []) (V []) == .eq
#guard dotSign (V (n := 3) ["0", "0", "0"]) (V ["1", "-2", "3"]) == .eq
#guard dotSign (V (n := 3) ["1", "0", "3"]) (V ["0", "5", "0"]) == .eq
#guard dotSign (V (n := 3) ["1", "0", "3"]) (V ["0", "5", "7"]) == .gt
#guard dotSign (V (n := 3) ["-1", "0", "3"]) (V ["0", "5", "-7"]) == .lt
#guard dotSign (V (n := 2) ["3", "7"]) (V ["7", "-3"]) == .eq                    -- 21 − 21
#guard dotSign (V (n := 2) ["3", "7"]) (V ["8", "-3"]) == .gt                    -- 24 − 21
#guard dotSign (V (n := 2) ["3", "-7"]) (V ["7", "4"]) == .lt                    -- 21 − 28
#guard dotSign (V (n := 3) ["1", "1", "1"]) (V ["1", "1", "-2"]) == .eq
#guard dotSign (V (n := 3) ["1", "1", "1"]) (V ["1", "1", "-3"]) == .lt
#guard dotSign (V (n := 3) ["1", "1", "1"]) (V ["1", "1", "-1"]) == .gt
#guard dotSign (V (n := 4) ["1000000000000", "2", "-3", "5"])
  (V ["1000000000000", "-7", "11", "-13"]) == .gt
#guard dotSign (V (n := 4) ["1000000000000", "2", "-3", "5"])
  (V ["-1000000000000", "-7", "11", "-13"]) == .lt
#guard dotSign (V (n := 3) ["18446744073709551616", "-1", "-1"])
  (V ["18446744073709551616", "170141183460469231731687303715884105728",
      "170141183460469231731687303715884105728"]) == .eq
-- the interval screen: many small terms against one huge one, and the reverse
#guard dotSign (V (n := 4) ["1", "1", "1", "-1"])
  (V ["1", "1", "1", "1267650600228229401496703205376"]) == .lt
#guard dotSign (V (n := 4) ["-1", "-1", "-1", "1"])
  (V ["1", "1", "1", "1267650600228229401496703205376"]) == .gt
#guard dotSign (V (n := 5) ["3", "5", "7", "-11", "13"]) (V ["5", "7", "11", "1000000000000", "17"])
  == .lt
-- agreement with the dot product on a grid of vectors
private def grid : List (AzVector AzInt 3) :=
  [V ["0", "0", "0"], V ["1", "0", "0"], V ["0", "-2", "0"], V ["1", "1", "1"], V ["1", "-1", "1"],
   V ["-5", "0", "7"], V ["1", "2", "-3"], V ["255", "-256", "65536"],
   V ["18446744073709551616", "-3", "0"], V ["-1", "18446744073709551615", "1"]]
#guard grid.all fun v => grid.all fun w => dotSign v w == AzInt.compare (v.dot w) 0

end Tests
