/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Digits
import Azurite.AzNat.DigitsDesc
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def P (s : String) : AzNat := (AzNat.parse s).get!
private def L (ds : List AzNat) : List String := ds.map AzNat.toString
private def O (x : Option AzNat) : Option String := x.map AzNat.toString

/-! `#guard` tests for digits in an `AzNat` base, power-of-2 digits as `AzNat`s, the descending
and checked digit functions, `getDigitPow2` and `ofIntegerMantissaAndExponent`. -/

-- base 10, both orders; 0 has no digits
#guard L (toDigitsAsc (P "10") (P "123")) = ["3", "2", "1"]
#guard L (toDigitsDesc (P "10") (P "123")) = ["1", "2", "3"]
#guard toDigitsAsc (P "10") 0 = []
-- base 2^64 + 1 (beyond one limb): 2^128 = (2^64 − 1)·(2^64 + 1) + 1
#guard L (toDigitsAsc (P "18446744073709551617") (P "340282366920938463463374607431768211456")) =
  ["1", "18446744073709551615"]
-- bases below 2
#guard toDigitsAsc 1 (P "5") = [] ∧ ofDigitsAsc 1 [1] = none ∧ ofDigitsAsc 0 [] = none

-- constructors: leading zeros allowed, an out-of-range digit gives `none`
#guard O (ofDigitsAsc (P "10") [P "3", P "2", P "1", 0, 0]) = some "123"
#guard O (ofDigitsDesc (P "10") [0, P "1", P "2", P "3"]) = some "123"
#guard ofDigitsAsc (P "10") [P "3", P "10"] = none
#guard O (ofDigitsAsc (P "18446744073709551617") [1, P "18446744073709551615"]) =
  some "340282366920938463463374607431768211456"
#guard ofDigitsAsc (P "18446744073709551617") [P "18446744073709551617"] = none
-- round trips in bases 2, 7, 2^64, 2^64 + 1, 10^30
#guard [P "2", P "7", P "18446744073709551616", P "18446744073709551617",
    P "1000000000000000000000000000000"].all fun b =>
  [0, 1, P "123456789012345678901234567890123456789012345678901234567890"].all fun n =>
    ofDigitsAsc b (toDigitsAsc b n) == some n && ofDigitsDesc b (toDigitsDesc b n) == some n

-- power-of-2 digits: base 8, base 2^64, base 2^70
#guard L (toPowerOf2DigitsAsc 3 (P "100")) = ["4", "4", "1"]
#guard L (toPowerOf2DigitsDesc 3 (P "100")) = ["1", "4", "4"]
#guard L (toPowerOf2DigitsAsc 64 (P "340282366920938463463374607431768211455")) =
  ["18446744073709551615", "18446744073709551615"]
#guard L (toPowerOf2DigitsAsc 70 (P "1180591620717411303425")) = ["1", "1"]
#guard toPowerOf2DigitsAsc 0 (P "5") = [] ∧ ofPowerOf2DigitsAsc 0 [] = none
#guard O (ofPowerOf2DigitsAsc 70 [1, 1]) = some "1180591620717411303425"
#guard O (ofPowerOf2DigitsDesc 3 [P "1", P "4", P "4"]) = some "100"
#guard ofPowerOf2DigitsAsc 3 [P "8"] = none
#guard ofPowerOf2DigitsAsc 70 [P "1180591620717411303424"] = none
#guard [1, 3, 8, 63, 64, 65, 200].all fun k =>
  ofPowerOf2DigitsAsc k (toPowerOf2DigitsAsc k (P "98765432109876543210987654321098765432109876543210"))
    == some (P "98765432109876543210987654321098765432109876543210")

-- `getDigitPow2` matches the digit list, and is `0` past its end
#guard (List.range 6).map (fun i => (getDigitPow2 3 i (P "100")).toString) =
  ["4", "4", "1", "0", "0", "0"]
#guard (getDigitPow2 70 1 (P "1180591620717411303425")).toString = "1"

-- `ofIntegerMantissaAndExponent` inverts `integerMantissaAndExponent`
#guard (ofIntegerMantissaAndExponent (P "3") 10).toString = "3072"
#guard (P "3072").integerMantissaAndExponent.map
  (fun r => (ofIntegerMantissaAndExponent r.1 r.2).toString) = some "3072"

/-! Descending and checked limb-width digits -/

#guard (limbDigitsDesc 10 (P "123")).toList = [1, 2, 3]
#guard (digitsUInt8Desc 10 (P "123")).toList = [1, 2, 3]
#guard (limbDigitsPow2Desc 3 (P "100")).toList = [1, 4, 4]
#guard (digitsPow2UInt16Desc 4 (P "4660")).toList = [1, 2, 3, 4]
#guard O (ofLimbDigits? 10 #[3, 2, 1]) = some "123"
#guard ofLimbDigits? 10 #[3, 12, 1] = none
#guard ofLimbDigits? 1 #[0] = none
#guard O (ofDigitsUInt8Desc? 10 #[1, 2, 3]) = some "123"
#guard ofDigitsUInt8? 10 #[10] = none
#guard O (ofLimbDigitsPow2? 3 #[4, 4, 1]) = some "100"
#guard ofLimbDigitsPow2? 3 #[8] = none
#guard ofLimbDigitsPow2? 65 #[1] = none
#guard ofDigitsPow2UInt8? 9 #[1] = none
#guard O (ofDigitsPow2UInt32Desc? 16 #[1, 0]) = some "65536"
#guard O (ofDigitsUSize? 10 #[3, 2, 1]) = some "123"
-- limbs, most significant first
#guard (limbsDesc (P "340282366920938463463374607431768211461")).toList = [1, 0, 5]
#guard (ofLimbsDesc #[0, 1, 0, 5]).toString = "340282366920938463463374607431768211461"

end Azurite.AzNat
