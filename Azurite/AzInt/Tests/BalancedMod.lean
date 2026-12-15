/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.BalancedMod
import Azurite.AzInt.ToString
import Azurite.AzNat.ParseBase

/-! Tests of `Azurite.AzNat.balancedMod` (Malachite's `balanced_mod`). -/

section Tests

open Azurite

private def bm (x y : String) : String :=
  toString (AzNat.balancedMod (AzNat.parse x).get! (AzNat.parse y).get!)

#guard bm "0" "5" == "0"
#guard bm "7" "5" == "2"
#guard bm "8" "5" == "-2"
#guard bm "10" "5" == "0"
#guard bm "2" "4" == "2"            -- a tie is positive
#guard bm "6" "4" == "2"
#guard bm "7" "4" == "-1"
#guard bm "5" "4" == "1"
#guard bm "1" "2" == "1"
#guard bm "3" "1" == "0"
#guard bm "3" "2" == "1"
#guard bm "4" "3" == "1"
#guard bm "5" "3" == "-1"
#guard bm "0" "0" == "0"            -- modulus zero: `x` itself
#guard bm "9" "0" == "9"
#guard bm "123" "1000" == "123"
#guard bm "500" "1000" == "500"
#guard bm "501" "1000" == "-499"
#guard bm "1000000000000000000000" "1000000000000" == "0"
#guard bm "1000000000000000000001" "1000000000000" == "1"
#guard bm "1000000000000000000000000" "18446744073709551616" ==
  "2003764205206896640"
#guard bm "340282366920938463463374607431768211456" "18446744073709551617" == "1"
#guard bm "340282366920938463463374607431768211455" "18446744073709551616" == "-1"
#guard bm "170141183460469231731687303715884105728" "340282366920938463463374607431768211456" ==
  "170141183460469231731687303715884105728"
#guard bm "170141183460469231731687303715884105729" "340282366920938463463374607431768211456" ==
  "-170141183460469231731687303715884105727"


private def bm2 (x : String) (k : Nat) : String :=
  toString (AzNat.balancedModPow2 (AzNat.parse x).get! k)

#guard bm2 "0" 3 == "0"
#guard bm2 "3" 3 == "3"
#guard bm2 "4" 3 == "4"
#guard bm2 "5" 3 == "-3"
#guard bm2 "7" 3 == "-1"
#guard bm2 "1000" 0 == "0"
#guard bm2 "18446744073709551615" 64 == "-1"

end Tests
