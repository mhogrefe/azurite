/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factoradic
import Azurite.AzNat.ParseBase
import Azurite.AzNat.ToStringBase

namespace Azurite.AzNat

/-! `#guard` tests for the factoradic digit conversions; expected values from Python. -/

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def F (ds : List Nat) : Option String := (fromFactoradicDigitsAsc ds).map AzNat.toString

private def FD (ds : List Nat) : Option String :=
  (fromFactoradicDigitsDesc ds).map AzNat.toString

-- Malachite's examples
#guard (0 : AzNat).toFactoradicDigitsAsc == []
#guard (N "23").toFactoradicDigitsAsc == [1, 2, 3]
#guard (N "100000000000000000000").toFactoradicDigitsAsc ==
  [0, 2, 2, 1, 5, 1, 1, 8, 8, 1, 8, 10, 10, 4, 5, 12, 3, 1, 2, 20, 1]
#guard F [1, 2, 3, 0, 0] == some "23"
#guard F [0, 2, 2, 1, 5, 1, 1, 8, 8, 1, 8, 10, 10, 4, 5, 12, 3, 1, 2, 20, 1] ==
  some "100000000000000000000"
#guard F [1, 3] == none

-- descending
#guard (N "23").toFactoradicDigitsDesc == [3, 2, 1]
#guard (0 : AzNat).toFactoradicDigitsDesc == []
#guard FD [3, 2, 1] == some "23"
#guard FD [0, 0, 3, 2, 1] == some "23"
#guard FD [3, 1] == none

-- small values, the empty list, digit bounds
#guard (N "1").toFactoradicDigitsAsc == [1]
#guard (N "2").toFactoradicDigitsAsc == [0, 1]
#guard (N "5").toFactoradicDigitsAsc == [1, 2]
#guard (N "6").toFactoradicDigitsAsc == [0, 0, 1]
#guard F [] == some "0"
#guard F [0, 0, 0] == some "0"
#guard F [2] == none
#guard F [1, 2, 3, 4, 5] == some "719"
#guard F [1, 2, 3, 4, 6] == none

-- multi-limb values (2^64 − 1, 2^64, 3^100, 30! − 1, 30!)
#guard (N "18446744073709551615").toFactoradicDigitsAsc ==
  [1, 1, 2, 0, 0, 0, 5, 3, 8, 0, 5, 3, 5, 3, 15, 3, 4, 12, 11, 7]
#guard (N "18446744073709551616").toFactoradicDigitsAsc ==
  [0, 2, 2, 0, 0, 0, 5, 3, 8, 0, 5, 3, 5, 3, 15, 3, 4, 12, 11, 7]
#guard (N "515377520732011331036461129765621272702107522001").toFactoradicDigitsAsc ==
  [1, 1, 1, 3, 0, 0, 0, 0, 9, 1, 11, 12, 12, 3, 12, 2, 0, 11, 0, 0, 12, 4, 17, 12, 24, 11, 0, 14,
    19, 19, 28, 16, 33, 22, 10, 20, 14, 10, 25]
#guard (N "265252859812191058636308479999999").toFactoradicDigitsAsc ==
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29]
#guard (N "265252859812191058636308480000000").toFactoradicDigitsAsc ==
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

-- round trips
#guard [N "0", N "1", N "23", N "18446744073709551616",
    N "100000000000000000000000000000000000"].all
  fun x => fromFactoradicDigitsAsc x.toFactoradicDigitsAsc == some x
#guard [N "0", N "7", N "265252859812191058636308480000000"].all
  fun x => fromFactoradicDigitsDesc x.toFactoradicDigitsDesc == some x

end Azurite.AzNat
