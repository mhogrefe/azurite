/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.Moebius
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def M (s : String) : ℤ := moebius (AzNat.parse s).get!

/-! `#guard` tests for `moebius`. -/

-- μ(0), …, μ(30)
#guard (List.range 31).map (fun i => moebius (ofNat i)) =
  [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0,
    0, -1, -1]

-- 2^61 − 1 (prime), 2^64 + 1 = 274177 · 67280421310721, (2^64 + 1)^2
#guard M "2305843009213693951" = -1
#guard M "18446744073709551617" = 1
#guard M "340282366920938463500268095579187314689" = 0
-- 1000000007 · 1000000009, times 3, times 45
#guard moebius (ofNat (1000000007 * 1000000009)) = 1
#guard moebius (ofNat (3 * 1000000007 * 1000000009)) = -1
#guard moebius (ofNat (45 * 1000000007 * 1000000009)) = 0
-- 2^1000
#guard M ("107150860718626732094842504906000181056140481170553360744375038837035105112493612249" ++
    "319837881569585812759467291755314682518714528569231404359845775746985748039345677748" ++
    "242309854210746050623711418779541821530464749835819412673987675591655439460770629145" ++
    "71196477686542167660429831652624386837205668069376") = 0

-- `moebiusOfFactor`: on `factor n`, and on factorizations written by hand
#guard (List.range 200).all fun k =>
  k == 0 || moebiusOfFactor (factor (ofNat k)) == moebius (ofNat k)
#guard moebiusOfFactor [] = 1
#guard moebiusOfFactor [(ofNat 2, 1), (ofNat 3, 1), (ofNat 5, 1)] = -1
#guard moebiusOfFactor [(ofNat 1000000007, 1), (ofNat 1000000009, 1)] = 1
#guard moebiusOfFactor [(ofNat 2, 1), (ofNat 1000000007, 2)] = 0
