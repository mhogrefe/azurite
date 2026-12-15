/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Format
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `formatNatural`, which follows GMP's `gmp_snprintf` (as Malachite does), not
C's `printf`.  Besides Malachite's examples and oracle lines, the expected values of the flag,
width and precision cases were first taken from the C library's `snprintf`; the eight where GMP's
rules differ (a precision or `-` does not cancel `0`, a bare `.` keeps the default precision,
`#` checks the digits before the precision zeros) were changed to GMP's values on 2026-12-13.
The multi-limb values come from Python. -/

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def x : AzNat := N "255"

-- Malachite's examples
#guard formatNatural x "%Zd" == some "255"
#guard formatNatural x "%#Zx" == some "0xff"
#guard formatNatural x "%#ZX" == some "0XFF"
#guard formatNatural x "%#Zo" == some "0377"
#guard formatNatural x "%8Zd" == some "     255"
#guard formatNatural x "%-8Zd|" == some "255     |"
#guard formatNatural x "%08Zd" == some "00000255"
#guard formatNatural x "%.6Zd" == some "000255"
#guard formatNatural x "%+Zd" == some "+255"
#guard formatNatural x "x = %Zd!" == some "x = 255!"
#guard formatNatural x "100%% of %Zd" == some "100% of 255"
#guard formatNatural 0 "%.0Zd" == some ""
#guard formatNatural x "%d" == none
#guard formatNatural x "%*Zd" == none
#guard formatNatural x "%Zd %Zd" == none

-- more invalid or unsupported strings
#guard formatNatural x "" == none
#guard formatNatural x "no conversion" == none
#guard formatNatural x "%%" == none
#guard formatNatural x "%Zd%" == none
#guard formatNatural x "%.*Zd" == none
#guard formatNatural x "%Zb" == none
#guard formatNatural x "%Z" == none
#guard formatNatural x "%lZd" == none
#guard formatNatural x "%Qd" == none
#guard formatNatural x "%5%Zd" == none
#guard formatNatural x "%2147483648Zd" == none
#guard formatNatural x "%.2147483648Zd" == none

-- the same conversion as d for i and u; literal text and %% around it
#guard formatNatural x "%Zi" == some "255"
#guard formatNatural x "%Zu" == some "255"
#guard formatNatural x "[%%%Zx%%]" == some "[%ff%]"

-- sign flags apply to every conversion (C ignores them for unsigned ones)
#guard formatNatural x "%+Zx" == some "+ff"
#guard formatNatural x "% Zo" == some " 377"
#guard formatNatural x "%'Zd" == some "255"

-- flags, width and precision (expected values from C's snprintf)
#guard formatNatural (N "0") "%#.0Zo" == some "0"
#guard formatNatural (N "255") "%#.0Zo" == some "0377"
#guard formatNatural (N "123456789") "%#.0Zo" == some "0726746425"
#guard formatNatural (N "0") "%#.0Zx" == some "0x"
#guard formatNatural (N "255") "%#.0Zx" == some "0xff"
#guard formatNatural (N "123456789") "%#.0Zx" == some "0x75bcd15"
#guard formatNatural (N "0") "%#Zx" == some "0"
#guard formatNatural (N "255") "%#Zx" == some "0xff"
#guard formatNatural (N "123456789") "%#Zx" == some "0x75bcd15"
#guard formatNatural (N "0") "%#Zo" == some "0"
#guard formatNatural (N "255") "%#Zo" == some "0377"
#guard formatNatural (N "123456789") "%#Zo" == some "0726746425"
#guard formatNatural (N "0") "%#.3Zo" == some "000"
#guard formatNatural (N "255") "%#.3Zo" == some "0377"
#guard formatNatural (N "123456789") "%#.3Zo" == some "0726746425"
#guard formatNatural (N "0") "%#.10Zx" == some "0000000000"
#guard formatNatural (N "255") "%#.10Zx" == some "0x00000000ff"
#guard formatNatural (N "123456789") "%#.10Zx" == some "0x00075bcd15"
#guard formatNatural (N "0") "%-#12Zx" == some "0           "
#guard formatNatural (N "255") "%-#12Zx" == some "0xff        "
#guard formatNatural (N "123456789") "%-#12Zx" == some "0x75bcd15   "
#guard formatNatural (N "0") "%0.3Zd" == some "000"
#guard formatNatural (N "255") "%0.3Zd" == some "255"
#guard formatNatural (N "123456789") "%0.3Zd" == some "123456789"
#guard formatNatural (N "0") "%012.3Zd" == some "000000000000"
#guard formatNatural (N "255") "%012.3Zd" == some "000000000255"
#guard formatNatural (N "123456789") "%012.3Zd" == some "000123456789"
#guard formatNatural (N "0") "%-012Zd" == some "000000000000"
#guard formatNatural (N "255") "%-012Zd" == some "255000000000"
#guard formatNatural (N "123456789") "%-012Zd" == some "123456789000"
#guard formatNatural (N "0") "%.Zd" == some "0"
#guard formatNatural (N "255") "%.Zd" == some "255"
#guard formatNatural (N "123456789") "%.Zd" == some "123456789"
#guard formatNatural (N "0") "%#012Zx" == some "000000000000"
#guard formatNatural (N "255") "%#012Zx" == some "0x00000000ff"
#guard formatNatural (N "123456789") "%#012Zx" == some "0x00075bcd15"
#guard formatNatural (N "0") "%#012ZX" == some "000000000000"
#guard formatNatural (N "255") "%#012ZX" == some "0X00000000FF"
#guard formatNatural (N "123456789") "%#012ZX" == some "0X00075BCD15"
#guard formatNatural (N "0") "% 12Zd" == some "           0"
#guard formatNatural (N "255") "% 12Zd" == some "         255"
#guard formatNatural (N "123456789") "% 12Zd" == some "   123456789"
#guard formatNatural (N "0") "%+012Zd" == some "+00000000000"
#guard formatNatural (N "255") "%+012Zd" == some "+00000000255"
#guard formatNatural (N "123456789") "%+012Zd" == some "+00123456789"
#guard formatNatural (N "0") "%#5Zo" == some "    0"
#guard formatNatural (N "255") "%#5Zo" == some " 0377"
#guard formatNatural (N "123456789") "%#5Zo" == some "0726746425"
#guard formatNatural (N "0") "%.0Zd" == some ""
#guard formatNatural (N "255") "%.0Zd" == some "255"
#guard formatNatural (N "123456789") "%.0Zd" == some "123456789"
#guard formatNatural (N "0") "% .0Zd" == some " "
#guard formatNatural (N "255") "% .0Zd" == some " 255"
#guard formatNatural (N "123456789") "% .0Zd" == some " 123456789"
#guard formatNatural (N "0") "%+.0Zd" == some "+"
#guard formatNatural (N "255") "%+.0Zd" == some "+255"
#guard formatNatural (N "123456789") "%+.0Zd" == some "+123456789"
#guard formatNatural (N "1267650600228229401496703217721") "%Zd" ==
  some "1267650600228229401496703217721"
#guard formatNatural (N "1267650600228229401496703217721") "%Zx" ==
  some "10000000000000000000003039"
#guard formatNatural (N "1267650600228229401496703217721") "%ZX" ==
  some "10000000000000000000003039"
#guard formatNatural (N "1267650600228229401496703217721") "%Zo" ==
  some "2000000000000000000000000000030071"
#guard formatNatural (N "1267650600228229401496703217721") "%#Zx" ==
  some "0x10000000000000000000003039"
#guard formatNatural (N "1267650600228229401496703217721") "%40Zd" ==
  some "         1267650600228229401496703217721"
#guard formatNatural (N "1267650600228229401496703217721") "%-40Zd|" ==
  some "1267650600228229401496703217721         |"
#guard formatNatural (N "1267650600228229401496703217721") "%040Zd" ==
  some "0000000001267650600228229401496703217721"
#guard formatNatural (N "1267650600228229401496703217721") "%.40Zd" ==
  some "0000000001267650600228229401496703217721"
#guard formatNatural (N "1267650600228229401496703217721") "%+Zd" ==
  some "+1267650600228229401496703217721"

-- GMP's rules (Malachite's oracle lines, 2026-12-13): the eight corrected cases
#guard formatNatural x "%08.3Zd" == some "00000255"
#guard formatNatural x "%08.5Zd" == some "00000255"
#guard formatNatural 0 "%#.0Zx" == some "0x"
#guard formatNatural (N "8") "%#.3Zo" == some "0010"
#guard formatNatural 0 "%.Zd" == some "0"
#guard formatNatural x "%-08Zd" == some "25500000"
#guard formatNatural x "%+ Zd" == some " 255"
#guard formatNatural x "%5+Zd" == some " +255"
-- and the sixteen that already agreed
#guard formatNatural x "%+Zx" == some "+ff"
#guard formatNatural x "% Zx" == some " ff"
#guard formatNatural x "%+Zo" == some "+377"
#guard formatNatural x "%+ZX" == some "+FF"
#guard formatNatural x "%+Zu" == some "+255"
#guard formatNatural x "%+Zd" == some "+255"
#guard formatNatural 0 "%#Zx" == some "0"
#guard formatNatural 0 "%#.0Zo" == some "0"
#guard formatNatural x "%.Zd" == some "255"
#guard formatNatural 0 "%.0Zd" == some ""
#guard formatNatural x "%++Zd" == some "+255"
#guard formatNatural x "% +Zd" == some "+255"
#guard formatNatural x "%#Zo" == some "0377"
#guard formatNatural 0 "%#Zo" == some "0"
#guard formatNatural x "%#.5Zx" == some "0x000ff"
#guard formatNatural x "%#010Zx" == some "0x000000ff"

end Azurite.AzNat

