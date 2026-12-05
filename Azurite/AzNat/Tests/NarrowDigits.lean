/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.NarrowDigits
import Azurite.AzNat.ParseBase

/-! Tests of `Azurite.AzNat.NarrowDigits` (Malachite's `Digits<T>` and `PowerOf2Digits<T>` for
`Natural` with `T` = `u32`, `u16`, `u8`, `usize`). -/

namespace Azurite

private def parse (s : String) : AzNat := (AzNat.parse s).get!

-- General bases.
#guard (parse "12345").digitsUInt8 10 == #[5, 4, 3, 2, 1]
#guard (parse "0").digitsUInt8 10 == #[]
#guard (parse "42").digitsUInt8 1 == #[]
-- 2^64 = (255 + 1)^8 and (65535 + 1)^4: binomial coefficients.
#guard (parse "18446744073709551616").digitsUInt8 255 == #[1, 8, 28, 56, 70, 56, 28, 8, 1]
#guard (parse "18446744073709551616").digitsUInt16 65535 == #[1, 4, 6, 4, 1]
#guard (parse "100000000000000000000").digitsUInt32 4294967295 == #[3470220850, 1808227895, 5]
#guard (parse "18446744073709551616").digitsUSize 10 ==
  #[6, 1, 6, 1, 5, 5, 9, 0, 7, 3, 7, 0, 4, 4, 7, 6, 4, 4, 8, 1]
-- 3^50 in base 251.
#guard (parse "717897987691852588770249").digitsUInt8 251 ==
  #[219, 102, 62, 115, 140, 131, 70, 91, 138, 181]
#guard AzNat.ofDigitsUInt8 251 #[219, 102, 62, 115, 140, 131, 70, 91, 138, 181] ==
  parse "717897987691852588770249"
#guard AzNat.ofDigitsUInt16 65535 #[1, 4, 6, 4, 1] == parse "18446744073709551616"
#guard AzNat.ofDigitsUInt32 4294967295 #[3470220850, 1808227895, 5] ==
  parse "100000000000000000000"
#guard AzNat.ofDigitsUSize 10 #[5, 4, 3, 2, 1] == parse "12345"
#guard AzNat.ofDigitsUInt8 10 #[] == parse "0"

-- Power-of-two bases, dividing and not dividing the word size.
#guard (parse "4660").digitsPow2UInt8 8 == #[0x34, 0x12]
#guard (parse "4660").digitsPow2UInt8 9 == #[] -- 9 > 8 bits
#guard (parse "18446744073709551616").digitsPow2UInt32 32 == #[0, 0, 1]
#guard (parse "717897987691852588770249").digitsPow2UInt16 13 ==
  #[969, 1263, 3060, 438, 5439, 3074, 2]
-- 0x123456789abcdef0123 in base 2^5.
#guard (parse "5373003642731685151011").digitsPow2UInt8 5 ==
  #[3, 9, 0, 30, 30, 6, 15, 21, 9, 28, 25, 10, 20, 17, 4]
#guard (parse "18446744073709551616").digitsPow2USize 16 == #[0, 0, 0, 0, 1]
#guard AzNat.ofDigitsPow2UInt8 5 #[3, 9, 0, 30, 30, 6, 15, 21, 9, 28, 25, 10, 20, 17, 4] ==
  parse "5373003642731685151011"
#guard AzNat.ofDigitsPow2UInt16 13 #[969, 1263, 3060, 438, 5439, 3074, 2] ==
  parse "717897987691852588770249"
#guard AzNat.ofDigitsPow2UInt32 32 #[0, 0, 1] == parse "18446744073709551616"
#guard AzNat.ofDigitsPow2USize 16 #[0, 0, 0, 0, 1] == parse "18446744073709551616"
#guard AzNat.ofDigitsPow2UInt8 9 #[1] == parse "0" -- 9 > 8 bits

-- Round trips for every base `2 ≤ b < 256` and every `k ≤ 8` on a 3-limb number.
#guard (List.range 254).all fun i =>
  let b : UInt8 := (i + 2).toUInt8
  let n := parse "717897987691852588770249000000000000000000000000"
  AzNat.ofDigitsUInt8 b (n.digitsUInt8 b) == n &&
    (n.digitsUInt8 b).all (· < b)
#guard (List.range 8).all fun i =>
  let n := parse "717897987691852588770249000000000000000000000000"
  AzNat.ofDigitsPow2UInt8 (i + 1) (n.digitsPow2UInt8 (i + 1)) == n

end Azurite
