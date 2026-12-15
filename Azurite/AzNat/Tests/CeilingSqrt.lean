/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.CeilingSqrt
import Azurite.AzNat.PerfectPower
import Azurite.AzNat.ParseBase
import Azurite.AzNat.ToStringBase

/-! Tests of `Azurite.AzNat.CeilingSqrt` and `checkedRoot`. -/

namespace Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

#guard (ceilingSqrt (N "0")).toString == "0"
#guard (ceilingSqrt (N "1")).toString == "1"
#guard (ceilingSqrt (N "2")).toString == "2"
#guard (ceilingSqrt (N "99")).toString == "10"
#guard (ceilingSqrt (N "100")).toString == "10"
#guard (ceilingSqrt (N "101")).toString == "11"
#guard (ceilingSqrt (N "1000000000000000000000000000000")).toString == "1000000000000000"
#guard (ceilingSqrt (N "1000000000000000000000000000001")).toString == "1000000000000001"

#guard (checkedSqrt (N "0")).map AzNat.toString == some "0"
#guard (checkedSqrt (N "99")).isNone
#guard (checkedSqrt (N "100")).map AzNat.toString == some "10"
#guard (checkedSqrt (N "1000000000000000000000000000000")).map AzNat.toString ==
  some "1000000000000000"
#guard (checkedSqrt (N "1000000000000000000000000000001")).isNone

#guard (checkedRoot (N "1000") 3).map AzNat.toString == some "10"
#guard (checkedRoot (N "1001") 3).isNone

end Azurite.AzNat
