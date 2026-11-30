/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzVector.DotSignRat

/-! Tests of `Azurite.AzVector.DotSignRat`. -/

open Azurite (AzVector)

section Tests

open Azurite Azurite.AzRat

private def V (l : List String) (h : l.length = n := by decide) : AzVector AzRat n :=
  AzVector.ofList (l.map fun s => (AzRat.parse s).get!) (by simpa using h)

#guard dotSign (V (n := 0) []) (V []) == .eq
#guard dotSign (V (n := 2) ["0", "0"]) (V ["1/2", "-2/3"]) == .eq
#guard dotSign (V (n := 2) ["1/2", "1/3"]) (V ["2/3", "-1"]) == .eq                 -- 1/3 − 1/3
#guard dotSign (V (n := 2) ["1/2", "1/3"]) (V ["2/3", "-1/2"]) == .gt               -- 1/3 − 1/6
#guard dotSign (V (n := 2) ["1/2", "-1/3"]) (V ["2/3", "3/2"]) == .lt               -- 1/3 − 1/2
#guard dotSign (V (n := 3) ["1/2", "1/3", "1/6"]) (V ["1", "1", "-5"]) == .eq       -- 5/6 − 5/6
#guard dotSign (V (n := 3) ["1/2", "1/3", "1/6"]) (V ["1", "1", "-4"]) == .gt
#guard dotSign (V (n := 3) ["1/2", "1/3", "1/6"]) (V ["1", "1", "-6"]) == .lt
#guard dotSign (V (n := 3) ["1/2", "1/3", "1/6"]) (V ["1", "1", "1"]) == .gt
#guard dotSign (V (n := 3) ["-1/2", "-1/3", "0"]) (V ["1", "1", "7"]) == .lt
-- the interval screen
#guard dotSign (V (n := 4) ["1/3", "1/5", "1/7", "-1"])
  (V ["1/3", "1/5", "1/7", "1267650600228229401496703205376"]) == .lt
#guard dotSign (V (n := 4) ["1/3", "1/5", "1/7", "-1/1267650600228229401496703205376"])
  (V ["1/3", "1/5", "1/7", "1"]) == .gt
-- agreement with the dot product on a grid of vectors
private def grid : List (AzVector AzRat 3) :=
  [V ["0", "0", "0"], V ["1", "0", "0"], V ["0", "-2/3", "0"], V ["1/2", "1/3", "1/6"],
   V ["1/2", "-1/3", "1/6"], V ["-5/7", "0", "7/5"], V ["1", "2", "-3"],
   V ["255/256", "-256/255", "65536"], V ["18446744073709551616/3", "-3", "0"],
   V ["-1/18446744073709551615", "18446744073709551615", "1"]]
#guard grid.all fun v => grid.all fun w => dotSign v w == AzRat.cmp (v.dot w) 0

end Tests
