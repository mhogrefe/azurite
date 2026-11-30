/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.MultiFactorial

/-! Tests of `Azurite.AzNat.Combinatorics.MultiFactorial`. -/

section Tests

open Azurite Azurite.AzNat

private def M (n m : Nat) : String := AzNat.toString (multiFactorial n m)

#guard M 5 0 == "1"
#guard M 0 1 == "1"
#guard M 10 1 == "3628800"
#guard M 9 2 == "945"
#guard M 10 2 == "3840"
#guard M 0 3 == "1"
#guard M 1 3 == "1"
#guard M 2 3 == "2"
#guard M 3 3 == "3"
#guard M 9 3 == "162"                  -- 9 · 6 · 3
#guard M 10 3 == "280"                 -- 10 · 7 · 4 · 1
#guard M 10 4 == "120"                 -- 10 · 6 · 2
#guard M 12 4 == "384"                 -- 12 · 8 · 4
#guard M 3 5 == "3"
#guard M 23 5 == "129168"              -- 23 · 18 · 13 · 8 · 3
#guard M 7 7 == "7"
#guard M 30 3 == "214277011200"
#guard M 100 3 == "174548867015437739741494347897360069928419328000000000"
#guard (M 1000 7).length == 369
#guard (M 1000 7).take 20 == "12112076869546170857"
#guard (M 999 3).length == 856
#guard (M 999 3).take 20 == "78644044211937704954"
-- agreement with the plain product (`naive m` steps by `m + 1`)
private def naive (m : Nat) : Nat → AzNat
  | 0 => 1
  | n + 1 => ofNat (n + 1) * naive m (n - m)
#guard (List.range 7).all fun m => (List.range 200).all fun n =>
  multiFactorial n (m + 1) == naive m n
#guard multiFactorial 3001 3 == naive 2 3001
#guard multiFactorial 3000 5 == naive 4 3000

end Tests
