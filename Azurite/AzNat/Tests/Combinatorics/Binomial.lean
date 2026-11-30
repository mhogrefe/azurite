/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Binomial

/-! Tests of `Azurite.AzNat.Combinatorics.Binomial`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!
private def B (n k : Nat) : String := AzNat.toString (binomial (ofNat n) k)

#guard B 0 0 == "1"
#guard B 0 1 == "0"
#guard B 1 0 == "1"
#guard B 1 1 == "1"
#guard B 5 0 == "1"
#guard B 5 1 == "5"
#guard B 5 2 == "10"
#guard B 5 3 == "10"
#guard B 5 5 == "1"
#guard B 5 6 == "0"
#guard B 10 3 == "120"
#guard B 10 7 == "120"
#guard B 20 10 == "184756"
#guard B 50 25 == "126410606437752"
#guard B 64 32 == "1832624140942590534"
#guard B 100 50 == "100891344545564193334812497256"
#guard B 100 2 == "4950"
#guard B 1000 3 == "166167000"
#guard B 200 100 == "90548514656103281165404177077484163874504589675413336841320"
-- `C(1000, 500)` has 300 digits
#guard (B 1000 500).length == 300
#guard (B 1000 500).take 20 == "27028824094543656951"
-- a base beyond one limb
#guard AzNat.toString (binomial (N "100000000000000000000") 2)
  == "4999999999999999999950000000000000000000"
#guard AzNat.toString (binomial (N "100000000000000000000") 3)
  == "166666666666666666661666666666666666666700000000000000000000"
#guard AzNat.toString (binomial (N "18446744073709551621") 2)
  == "170141183460469231814697652047577088010"
#guard binomial (N "100000000000000000000") 0 == 1
#guard binomial (N "100000000000000000000") 1 == N "100000000000000000000"
-- the two regimes agree
#guard binomialPrime 1000 500 == binomialProduct (ofNat 1000) 500
#guard binomialPrime 3000 700 == binomialProduct (ofNat 3000) 700
#guard binomialPrime 777 1 == binomialProduct (ofNat 777) 1
#guard binomialPrime 2 1 == binomialProduct (ofNat 2) 1
-- Pascal's triangle
private def pascalRows (n : Nat) : Array (Array AzNat) :=
  (List.range n).foldl (fun rows _ =>
    let prev := rows.back!
    let next := (List.range (prev.size + 1)).toArray.map fun i =>
      (if i = 0 then (0 : AzNat) else prev[i - 1]!)
        + (if i = prev.size then (0 : AzNat) else prev[i]!)
    rows.push next) #[#[1]]
#guard
  let rows := pascalRows 80
  (List.range 80).all fun n => (List.range (n + 3)).all fun k =>
    binomial (ofNat n) k == (rows[n]!)[k]?.getD 0

end Tests
