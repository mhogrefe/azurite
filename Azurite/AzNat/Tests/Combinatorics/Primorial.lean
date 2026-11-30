/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Primorial

/-! Tests of `Azurite.AzNat.Combinatorics.Primorial`. -/

section Tests

open Azurite Azurite.AzNat

private def Pm (n : Nat) : String := AzNat.toString (primorial n)
private def Pf (n : Nat) : String := AzNat.toString (productOfFirstNPrimes n)

#guard (List.range 14).map Pm == ["1", "1", "2", "6", "6", "30", "30", "210", "210", "210", "210",
  "2310", "2310", "30030"]
#guard Pm 30 == "6469693230"
#guard Pm 97 == "2305567963945518424753102147331756070"
#guard Pm 100 == "2305567963945518424753102147331756070"
#guard (Pm 1000).length == 416
#guard (Pm 1000).take 20 == "19590340644999083431"
#guard (List.range 10).map Pf == ["1", "2", "6", "30", "210", "2310", "30030", "510510",
  "9699690", "223092870"]
#guard Pf 20 == "557940830126698960967415390"
#guard (Pf 1000).length == 3393
#guard (Pf 1000).take 20 == "67862960841975551495"
#guard (Pf 1000).drop (3393 - 20) == "10943137983635951570"
#guard firstPrimes 0 == #[]
#guard firstPrimes 1 == #[2]
#guard firstPrimes 10 == #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
#guard (firstPrimes 100).size == 100 && (firstPrimes 100).back! == 541
#guard (firstPrimes 1000).size == 1000 && (firstPrimes 1000).back! == 7919
-- `p₁ ⋯ pₙ = pₙ#`, and agreement with plain folds
#guard (List.range 200).all fun n =>
  productOfFirstNPrimes (n + 1) == primorial (firstPrimes (n + 1)).back!
#guard (List.range 300).all fun n =>
  primorial n == (primesUpTo n).foldl (fun acc p => acc * ofNat p) 1

end Tests
