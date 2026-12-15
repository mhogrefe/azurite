/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Sci
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def P (s : String) : AzNat := (AzNat.parse s).get!
private def O (x : Option AzNat) : Option String := x.map AzNat.toString

/-! `#guard` tests for the `AzNat` scientific strings. -/

-- `fromSci`: base 10, `Nearest` (ties to even)
#guard O (fromSci "123") = some "123" ∧ O (fromSci "1.5e2") = some "150"
#guard O (fromSci "1.5") = some "2" ∧ O (fromSci "2.5") = some "2" ∧ O (fromSci "1e-3") = some "0"
#guard O (fromSci "-0.4") = some "0"
#guard fromSci "-1" = none ∧ fromSci "abc" = none ∧ fromSci "" = none
-- other modes and bases
#guard O (fromSciRound "1.5" 10 .Floor) = some "1" ∧ O (fromSciRound "1.5" 10 .Ceiling) = some "2"
#guard O (fromSciRound "-0.5" 10 .Ceiling) = some "0" ∧ fromSciRound "-0.5" 10 .Floor = none
#guard O (fromSciRound "ff" 16) = some "255" ∧ O (fromSciRound "1.8" 16 .Floor) = some "1"
#guard O (fromSciRound "1e30") = some "1000000000000000000000000000000"
-- `Exact`
#guard O (fromSciExact "1.5e1") = some "15" ∧ fromSciExact "1.5" = none ∧ fromSciExact "-2" = none
#guard O (fromSciExact "-0") = some "0"

-- `toSci` agrees with the `AzRat` version on `n / 1`
#guard toSciString (P "123") = "123"
#guard toSciString (P "1000000000000000000000000000000") = "1e30"
#guard toSci (P "123456") { size := .precision 2 } = some "1.2e5"
#guard toSciExact (P "123456") { size := .precision 2 } = false
#guard toSciExact (P "120000") { size := .precision 2 } = true
#guard (toSci (P "120000") { size := .precision 2 }).bind (fromSciExact ·) = some (P "120000")

end Azurite.AzNat
