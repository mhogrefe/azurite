/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def P (s : String) : AzNat := (AzNat.parse s).get!
private def O (x : Option AzNat) : Option String := x.map AzNat.toString

/-! `#guard` tests for bases 37–62 and Malachite's `from_string_base`. -/

-- bases 37–62: 'A'–'Z' are 10–35, 'a'–'z' are 36–61, and the uppercase flag is ignored
#guard (P "123456789012345678901234567890").toStringBase 62 = "2aYls9bkamJJSwhr0"
#guard (P "61").toStringBase 62 = "z" ∧ (P "62").toStringBase 62 = "10"
#guard (P "100000000000000000000").toStringBase 37 = "F7258FMWB0WXQ"
#guard (P "36").toStringBase 37 = "a" ∧ (P "36").toStringBaseWith 37 true false = "a"
#guard (P "0").toStringBase 62 = "0"
#guard (P "5").toStringBase 63 = "" ∧ (P "5").toStringBase 1 = ""

-- `parseBase` in bases 37–62 is case-sensitive and takes no prefix
#guard O (parseBase 62 "2aYls9bkamJJSwhr0") = some "123456789012345678901234567890"
#guard O (parseBase 37 "a") = some "36" ∧ O (parseBase 37 "A") = some "10"
#guard parseBase 37 "b" = none
#guard parseBase 63 "1" = none ∧ parseBase 62 "" = none

-- `fromStringBase`: one optional '+', leading zeros, no prefix
#guard O (fromStringBase 10 "+00123") = some "123"
#guard fromStringBase 10 "++1" = none ∧ fromStringBase 10 "+-1" = none ∧ fromStringBase 10 "-1" = none
#guard fromStringBase 10 "" = none ∧ fromStringBase 10 "+" = none
#guard O (fromStringBase 16 "FF") = some "255" ∧ O (fromStringBase 16 "ff") = some "255"
#guard fromStringBase 16 "0xff" = none
#guard O (fromStringBase 36 "Zz") = some "1295"
#guard O (fromStringBase 62 "+2aYls9bkamJJSwhr0") = some "123456789012345678901234567890"
#guard fromStringBase 1 "0" = none ∧ fromStringBase 63 "0" = none

-- round trips in every base 2–62, both letter cases
#guard (List.range 61).all fun i =>
  let b : UInt64 := UInt64.ofNat (i + 2)
  [0, 1, P "123456789012345678901234567890123456789"].all fun n =>
    fromStringBase b (n.toStringBaseWith b false false) == some n &&
      fromStringBase b (n.toStringBaseWith b true false) == some n &&
      parseBase b (n.toStringBase b) == some n

end Azurite.AzNat
