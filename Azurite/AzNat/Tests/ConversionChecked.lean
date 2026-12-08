/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ConversionChecked
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for the checked conversions `toUInt64?`, …, `toISize?`: the largest value
that fits, the smallest that does not, and a larger one. -/

private def N (s : String) : AzNat := (AzNat.parse s).get!

#guard ((N "0").toUInt64?).map (·.toNat) == some 0
#guard ((N "18446744073709551615").toUInt64?).map (·.toNat) == some 18446744073709551615
#guard ((N "18446744073709551616").toUInt64?).map (·.toNat) == none
#guard ((N "36893488147419103235").toUInt64?).map (·.toNat) == none

#guard ((N "0").toUInt32?).map (·.toNat) == some 0
#guard ((N "4294967295").toUInt32?).map (·.toNat) == some 4294967295
#guard ((N "4294967296").toUInt32?).map (·.toNat) == none
#guard ((N "8589934595").toUInt32?).map (·.toNat) == none

#guard ((N "0").toUInt16?).map (·.toNat) == some 0
#guard ((N "65535").toUInt16?).map (·.toNat) == some 65535
#guard ((N "65536").toUInt16?).map (·.toNat) == none
#guard ((N "131075").toUInt16?).map (·.toNat) == none

#guard ((N "0").toUInt8?).map (·.toNat) == some 0
#guard ((N "255").toUInt8?).map (·.toNat) == some 255
#guard ((N "256").toUInt8?).map (·.toNat) == none
#guard ((N "515").toUInt8?).map (·.toNat) == none

#guard ((N "0").toInt64?).map (·.toInt) == some 0
#guard ((N "9223372036854775807").toInt64?).map (·.toInt) == some 9223372036854775807
#guard ((N "9223372036854775808").toInt64?).map (·.toInt) == none
#guard ((N "18446744073709551615").toInt64?).map (·.toInt) == none

#guard ((N "0").toInt32?).map (·.toInt) == some 0
#guard ((N "2147483647").toInt32?).map (·.toInt) == some 2147483647
#guard ((N "2147483648").toInt32?).map (·.toInt) == none
#guard ((N "4294967295").toInt32?).map (·.toInt) == none

#guard ((N "0").toInt16?).map (·.toInt) == some 0
#guard ((N "32767").toInt16?).map (·.toInt) == some 32767
#guard ((N "32768").toInt16?).map (·.toInt) == none
#guard ((N "65535").toInt16?).map (·.toInt) == none

#guard ((N "0").toInt8?).map (·.toInt) == some 0
#guard ((N "127").toInt8?).map (·.toInt) == some 127
#guard ((N "128").toInt8?).map (·.toInt) == none
#guard ((N "255").toInt8?).map (·.toInt) == none

-- USize / ISize: values that fit, or not, on every platform
#guard ((N "0").toUSize?).map (·.toNat) == some 0
#guard ((N "4294967295").toUSize?).map (·.toNat) == some 4294967295
#guard ((N "18446744073709551616").toUSize?).map (·.toNat) == none
#guard ((N "0").toISize?).map (·.toInt) == some 0
#guard ((N "2147483647").toISize?).map (·.toInt) == some 2147483647
#guard ((N "9223372036854775808").toISize?).map (·.toInt) == none
#guard ((N "18446744073709551615").toISize?).map (·.toInt) == none


-- saturating, overflowing, convertible
#guard (N "0").toUInt64Saturating.toNat == 0
#guard (fun p => (p.1.toNat, p.2)) (N "0").toUInt64Overflowing == (0, false)
#guard (N "0").convertibleToUInt64 == true
#guard (N "18446744073709551615").toUInt64Saturating.toNat == 18446744073709551615
#guard (fun p => (p.1.toNat, p.2)) (N "18446744073709551615").toUInt64Overflowing ==
  (18446744073709551615, false)
#guard (N "18446744073709551615").convertibleToUInt64 == true
#guard (N "18446744073709551616").toUInt64Saturating.toNat == 18446744073709551615
#guard (fun p => (p.1.toNat, p.2)) (N "18446744073709551616").toUInt64Overflowing == (0, true)
#guard (N "18446744073709551616").convertibleToUInt64 == false
#guard (N "55340232221128654853").toUInt64Saturating.toNat == 18446744073709551615
#guard (fun p => (p.1.toNat, p.2)) (N "55340232221128654853").toUInt64Overflowing == (5, true)
#guard (N "55340232221128654853").convertibleToUInt64 == false

#guard (N "0").toUInt32Saturating.toNat == 0
#guard (fun p => (p.1.toNat, p.2)) (N "0").toUInt32Overflowing == (0, false)
#guard (N "0").convertibleToUInt32 == true
#guard (N "4294967295").toUInt32Saturating.toNat == 4294967295
#guard (fun p => (p.1.toNat, p.2)) (N "4294967295").toUInt32Overflowing == (4294967295, false)
#guard (N "4294967295").convertibleToUInt32 == true
#guard (N "4294967296").toUInt32Saturating.toNat == 4294967295
#guard (fun p => (p.1.toNat, p.2)) (N "4294967296").toUInt32Overflowing == (0, true)
#guard (N "4294967296").convertibleToUInt32 == false
#guard (N "12884901893").toUInt32Saturating.toNat == 4294967295
#guard (fun p => (p.1.toNat, p.2)) (N "12884901893").toUInt32Overflowing == (5, true)
#guard (N "12884901893").convertibleToUInt32 == false

#guard (N "0").toUInt16Saturating.toNat == 0
#guard (fun p => (p.1.toNat, p.2)) (N "0").toUInt16Overflowing == (0, false)
#guard (N "0").convertibleToUInt16 == true
#guard (N "65535").toUInt16Saturating.toNat == 65535
#guard (fun p => (p.1.toNat, p.2)) (N "65535").toUInt16Overflowing == (65535, false)
#guard (N "65535").convertibleToUInt16 == true
#guard (N "65536").toUInt16Saturating.toNat == 65535
#guard (fun p => (p.1.toNat, p.2)) (N "65536").toUInt16Overflowing == (0, true)
#guard (N "65536").convertibleToUInt16 == false
#guard (N "196613").toUInt16Saturating.toNat == 65535
#guard (fun p => (p.1.toNat, p.2)) (N "196613").toUInt16Overflowing == (5, true)
#guard (N "196613").convertibleToUInt16 == false

#guard (N "0").toUInt8Saturating.toNat == 0
#guard (fun p => (p.1.toNat, p.2)) (N "0").toUInt8Overflowing == (0, false)
#guard (N "0").convertibleToUInt8 == true
#guard (N "255").toUInt8Saturating.toNat == 255
#guard (fun p => (p.1.toNat, p.2)) (N "255").toUInt8Overflowing == (255, false)
#guard (N "255").convertibleToUInt8 == true
#guard (N "256").toUInt8Saturating.toNat == 255
#guard (fun p => (p.1.toNat, p.2)) (N "256").toUInt8Overflowing == (0, true)
#guard (N "256").convertibleToUInt8 == false
#guard (N "773").toUInt8Saturating.toNat == 255
#guard (fun p => (p.1.toNat, p.2)) (N "773").toUInt8Overflowing == (5, true)
#guard (N "773").convertibleToUInt8 == false

#guard (N "0").toInt64Saturating.toInt == 0
#guard (fun p => (p.1.toInt, p.2)) (N "0").toInt64Overflowing == (0, false)
#guard (N "0").convertibleToInt64 == true
#guard (N "9223372036854775807").toInt64Saturating.toInt == 9223372036854775807
#guard (fun p => (p.1.toInt, p.2)) (N "9223372036854775807").toInt64Overflowing ==
  (9223372036854775807, false)
#guard (N "9223372036854775807").convertibleToInt64 == true
#guard (N "9223372036854775808").toInt64Saturating.toInt == 9223372036854775807
#guard (fun p => (p.1.toInt, p.2)) (N "9223372036854775808").toInt64Overflowing ==
  (-9223372036854775808, true)
#guard (N "9223372036854775808").convertibleToInt64 == false
#guard (N "18446744073709551615").toInt64Saturating.toInt == 9223372036854775807
#guard (fun p => (p.1.toInt, p.2)) (N "18446744073709551615").toInt64Overflowing == (-1, true)
#guard (N "18446744073709551615").convertibleToInt64 == false
#guard (N "101457092405402533895").toInt64Saturating.toInt == 9223372036854775807
#guard (fun p => (p.1.toInt, p.2)) (N "101457092405402533895").toInt64Overflowing ==
  (-9223372036854775801, true)
#guard (N "101457092405402533895").convertibleToInt64 == false

#guard (N "0").toInt32Saturating.toInt == 0
#guard (fun p => (p.1.toInt, p.2)) (N "0").toInt32Overflowing == (0, false)
#guard (N "0").convertibleToInt32 == true
#guard (N "2147483647").toInt32Saturating.toInt == 2147483647
#guard (fun p => (p.1.toInt, p.2)) (N "2147483647").toInt32Overflowing == (2147483647, false)
#guard (N "2147483647").convertibleToInt32 == true
#guard (N "2147483648").toInt32Saturating.toInt == 2147483647
#guard (fun p => (p.1.toInt, p.2)) (N "2147483648").toInt32Overflowing == (-2147483648, true)
#guard (N "2147483648").convertibleToInt32 == false
#guard (N "4294967295").toInt32Saturating.toInt == 2147483647
#guard (fun p => (p.1.toInt, p.2)) (N "4294967295").toInt32Overflowing == (-1, true)
#guard (N "4294967295").convertibleToInt32 == false
#guard (N "23622320135").toInt32Saturating.toInt == 2147483647
#guard (fun p => (p.1.toInt, p.2)) (N "23622320135").toInt32Overflowing == (-2147483641, true)
#guard (N "23622320135").convertibleToInt32 == false

#guard (N "0").toInt16Saturating.toInt == 0
#guard (fun p => (p.1.toInt, p.2)) (N "0").toInt16Overflowing == (0, false)
#guard (N "0").convertibleToInt16 == true
#guard (N "32767").toInt16Saturating.toInt == 32767
#guard (fun p => (p.1.toInt, p.2)) (N "32767").toInt16Overflowing == (32767, false)
#guard (N "32767").convertibleToInt16 == true
#guard (N "32768").toInt16Saturating.toInt == 32767
#guard (fun p => (p.1.toInt, p.2)) (N "32768").toInt16Overflowing == (-32768, true)
#guard (N "32768").convertibleToInt16 == false
#guard (N "65535").toInt16Saturating.toInt == 32767
#guard (fun p => (p.1.toInt, p.2)) (N "65535").toInt16Overflowing == (-1, true)
#guard (N "65535").convertibleToInt16 == false
#guard (N "360455").toInt16Saturating.toInt == 32767
#guard (fun p => (p.1.toInt, p.2)) (N "360455").toInt16Overflowing == (-32761, true)
#guard (N "360455").convertibleToInt16 == false

#guard (N "0").toInt8Saturating.toInt == 0
#guard (fun p => (p.1.toInt, p.2)) (N "0").toInt8Overflowing == (0, false)
#guard (N "0").convertibleToInt8 == true
#guard (N "127").toInt8Saturating.toInt == 127
#guard (fun p => (p.1.toInt, p.2)) (N "127").toInt8Overflowing == (127, false)
#guard (N "127").convertibleToInt8 == true
#guard (N "128").toInt8Saturating.toInt == 127
#guard (fun p => (p.1.toInt, p.2)) (N "128").toInt8Overflowing == (-128, true)
#guard (N "128").convertibleToInt8 == false
#guard (N "255").toInt8Saturating.toInt == 127
#guard (fun p => (p.1.toInt, p.2)) (N "255").toInt8Overflowing == (-1, true)
#guard (N "255").convertibleToInt8 == false
#guard (N "1415").toInt8Saturating.toInt == 127
#guard (fun p => (p.1.toInt, p.2)) (N "1415").toInt8Overflowing == (-121, true)
#guard (N "1415").convertibleToInt8 == false

-- USize / ISize: outcomes that hold on every platform
#guard (N "0").convertibleToUSize == true
#guard (N "0").toUSizeOverflowing.2 == false
#guard (N "4294967295").convertibleToUSize == true
#guard (N "4294967295").toUSizeOverflowing.2 == false
#guard (N "18446744073709551616").convertibleToUSize == false
#guard (N "18446744073709551616").toUSizeOverflowing.2 == true
#guard (N "4294967295").toUSizeSaturating.toNat == 4294967295
#guard (N "18446744073709551617").toUSizeSaturating == USize.ofNat (USize.size - 1)
#guard (N "0").convertibleToISize == true
#guard (N "0").toISizeOverflowing.2 == false
#guard (N "2147483647").convertibleToISize == true
#guard (N "2147483647").toISizeOverflowing.2 == false
#guard (N "9223372036854775808").convertibleToISize == false
#guard (N "9223372036854775808").toISizeOverflowing.2 == true
#guard (N "2147483647").toISizeSaturating.toInt == 2147483647
#guard (N "18446744073709551617").toISizeSaturating.toInt == (ISize.size / 2 - 1 : Nat)

end Azurite.AzNat

-- From<bool>
#guard false.toAzNat.toNat == 0
#guard true.toAzNat.toNat == 1
#guard true.toAzNat == (Azurite.AzNat.parse "1").get!
