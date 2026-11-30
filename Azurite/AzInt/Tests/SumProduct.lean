/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.SumProduct

/-! Tests of `Azurite.AzInt.SumProduct`. -/

section Tests

open Azurite Azurite.AzInt

private def Z (s : String) : AzInt := (AzInt.parse s).get!
private def L (xs : List String) : List AzInt := xs.map Z

#guard AzInt.toString (sum []) == "0"
#guard AzInt.toString (sum (L ["-7"])) == "-7"
#guard AzInt.toString (sum (L ["1", "-2", "3", "-4", "5"])) == "3"
#guard AzInt.toString (sum (L ["5", "-5"])) == "0"
#guard AzInt.toString (sum (L ["-18446744073709551615", "1", "-18446744073709551615"]))
  == "-36893488147419103229"
#guard AzInt.toString (product []) == "1"
#guard AzInt.toString (product (L ["-7"])) == "-7"
#guard AzInt.toString (product (L ["2", "-3", "5", "-7", "11"])) == "2310"
#guard AzInt.toString (product (L ["2", "-3", "5", "-7", "11", "-13"])) == "-30030"
#guard AzInt.toString (product (L ["0", "-3", "5"])) == "0"
#guard AzInt.toString (product (L ["-3", "5", "0"])) == "0"
#guard AzInt.toString (productArray #[Z "5", Z "0", Z "-7"]) == "0"
#guard AzInt.toString (product (L ["-18446744073709551616", "18446744073709551616"]))
  == "-340282366920938463463374607431768211456"
-- the balanced tree agrees with the fold on a long list of alternating signs
private def alt (i : Nat) : AzInt :=
  (AzNat.ofNat (i * 7919 + 1)).toAzInt * (if i % 2 = 0 then 1 else -1)
#guard product ((List.range 1000).map alt) == (List.range 1000).foldl (fun acc i => acc * alt i) 1
#guard AzInt.toString (sumArray #[Z "5", Z "-6"]) == "-1"
#guard AzInt.toString (productArray #[Z "5", Z "-6", Z "7"]) == "-210"
#guard AzInt.toString (productArray #[]) == "1"

end Tests
