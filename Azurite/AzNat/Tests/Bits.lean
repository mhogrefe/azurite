/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Bits
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for `toBitsAsc`, `toBitsDesc`, `fromBitsAsc`, and `fromBitsDesc`. -/

-- 105 = 0b1101001
#guard (0 : AzNat).toBitsAsc = []
#guard (0 : AzNat).toBitsDesc = []
#guard (1 : AzNat).toBitsAsc = [true]
#guard (AzNat.parse "105").get!.toBitsAsc = [true, false, false, true, false, true, true]
#guard (AzNat.parse "105").get!.toBitsDesc = [true, true, false, true, false, false, true]

#guard toString (fromBitsAsc []) = "0"
#guard toString (fromBitsDesc []) = "0"
#guard toString (fromBitsAsc [false, false]) = "0"
#guard toString (fromBitsAsc [true, false, false, true, false, true, true]) = "105"
#guard toString (fromBitsAsc [true, false, false, true, false, true, true, false, false]) = "105"
#guard toString (fromBitsDesc [true, true, false, true, false, false, true]) = "105"
#guard toString (fromBitsDesc [false, false, true, true, false, true, false, false, true]) = "105"

-- multi-limb: 2^64, 2^128 − 1, 2^130 + 1
#guard (AzNat.parse "18446744073709551616").get!.toBitsAsc = List.replicate 64 false ++ [true]
#guard (AzNat.parse "340282366920938463463374607431768211455").get!.toBitsDesc
  = List.replicate 128 true
#guard toString (fromBitsAsc (List.replicate 64 false ++ [true])) = "18446744073709551616"
#guard toString (fromBitsAsc (List.replicate 128 true ++ [false]))
  = "340282366920938463463374607431768211455"
#guard toString (fromBitsDesc ([true] ++ List.replicate 129 false ++ [true]))
  = "1361129467683753853853498429727072845825"

-- round trips
#guard fromBitsAsc (AzNat.parse "123456789012345678901234567890").get!.toBitsAsc
  == (AzNat.parse "123456789012345678901234567890").get!
#guard fromBitsDesc (AzNat.parse "123456789012345678901234567890").get!.toBitsDesc
  == (AzNat.parse "123456789012345678901234567890").get!
