/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.RisingFallingFactorial

/-! Tests of `Azurite.AzNat.Combinatorics.RisingFallingFactorial`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!
private def R (x k : Nat) : String := AzNat.toString (risingFactorial (ofNat x) k)
private def Fa (x k : Nat) : String := AzNat.toString (fallingFactorial (ofNat x) k)

#guard R 0 0 == "1"
#guard R 0 5 == "0"
#guard R 1 5 == "120"
#guard R 5 0 == "1"
#guard R 5 1 == "5"
#guard R 5 3 == "210"                       -- 5 · 6 · 7
#guard R 3 4 == "360"                       -- 3 · 4 · 5 · 6, the quotient regime
#guard R 10 2 == "110"
#guard R 2 10 == "39916800"                 -- 11!
#guard Fa 0 0 == "1"
#guard Fa 0 1 == "0"
#guard Fa 5 0 == "1"
#guard Fa 5 1 == "5"
#guard Fa 5 3 == "60"                       -- 5 · 4 · 3
#guard Fa 5 5 == "120"
#guard Fa 5 6 == "0"
#guard Fa 10 3 == "720"
#guard Fa 100 2 == "9900"
-- a large base with few factors
#guard AzNat.toString (risingFactorial (N "1000000000000000000000") 3)
  == "1000000000000000000003000000000000000000002000000000000000000000"
#guard AzNat.toString (fallingFactorial (N "1000000000000000000000") 3)
  == "999999999999999999997000000000000000000002000000000000000000000"
-- agreement with the plain products, across both regimes
private def naiveRising (x k : Nat) : AzNat :=
  (List.range k).foldl (fun acc i => acc * ofNat (x + i)) 1
private def naiveFalling (x k : Nat) : AzNat :=
  (List.range k).foldl (fun acc i => acc * ofNat (x - i)) 1
#guard (List.range 40).all fun x => (List.range 45).all fun k =>
  risingFactorial (ofNat x) k == naiveRising x k
#guard (List.range 40).all fun x => (List.range 45).all fun k =>
  fallingFactorial (ofNat x) k == naiveFalling x k
#guard risingFactorial (ofNat 300) 700 == naiveRising 300 700
#guard fallingFactorial (ofNat 1000) 600 == naiveFalling 1000 600
#guard (List.range 30).all fun n => fallingFactorial (ofNat n) n == factorial n
#guard (List.range 30).all fun n => risingFactorial 1 n == factorial n

end Tests
