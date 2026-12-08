/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MantissaExponent
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `integerMantissaAndExponent`, `integerMantissa`, `integerExponent`;
expected values from Python. -/

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-- `(m, e)` as naturals. -/
private def ME (s : String) : Option (Nat × Nat) :=
  (N s).integerMantissaAndExponent.map fun p => (p.1.toNat, p.2)

-- zero: none
#guard (0 : AzNat).integerMantissaAndExponent.isNone
#guard (0 : AzNat).integerMantissa.isNone
#guard (0 : AzNat).integerExponent == none

-- (m, e) with m odd and m · 2^e = n
#guard ME "1" == some (1, 0)
#guard ME "3" == some (3, 0)
#guard ME "100" == some (25, 2)
#guard ME "1000000000000" == some (244140625, 12)
#guard ME "18446744073709551616" == some (1, 64)
#guard ME "1267650600228229401496703205376" == some (1, 100)
#guard ME "847544348798892439652940749688313000363032576" == some (717897987691852588770249, 70)
#guard ME "18446744073709551615" == some (18446744073709551615, 0)
#guard ME "6" == some (3, 1)
#guard (N "100").integerMantissa.map AzNat.toNat == some 25
#guard (N "100").integerExponent == some 2
#guard (N "847544348798892439652940749688313000363032576").integerMantissa.map AzNat.toNat ==
  some 717897987691852588770249
#guard (N "847544348798892439652940749688313000363032576").integerExponent == some 70

-- the inverse is `m <<< e`
#guard (N "1000000000000").integerMantissaAndExponent.map (fun p => p.1 <<< p.2) ==
  some (N "1000000000000")

end Azurite.AzNat
