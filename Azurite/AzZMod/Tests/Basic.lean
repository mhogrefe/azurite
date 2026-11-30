/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Basic

/-! Tests of `Azurite.AzZMod.Basic`. -/

section Tests

open Azurite Azurite.AzZMod

-- In `ℤ/7`: `19 ≡ 5`, `7 ≡ 0`, `6` is canonical.
#guard AzZMod.ofNat (AzNat.ofNat 7) 19 == AzZMod.ofNat (AzNat.ofNat 7) 5
#guard AzZMod.ofNat (AzNat.ofNat 7) 7 == AzZMod.ofNat (AzNat.ofNat 7) 0
#guard AzZMod.ofNat (AzNat.ofNat 7) 6 == AzZMod.ofNat (AzNat.ofNat 7) 6
-- A non-power-of-two, multi-digit modulus `ℤ/1000`: `123456 ≡ 456`.
#guard AzZMod.ofNat (AzNat.ofNat 1000) 123456 == AzZMod.ofNat (AzNat.ofNat 1000) 456
-- Reduction is genuine division, not masking: `ℤ/100`, `250 ≡ 50`.
#guard AzZMod.ofNat (AzNat.ofNat 100) 250 == AzZMod.ofNat (AzNat.ofNat 100) 50

-- Negation in `ℤ/7`: `-3 ≡ 4`, `-0 ≡ 0`, `-1 ≡ 6`; multi-digit `ℤ/1000`: `-456 ≡ 544`.
#guard -(AzZMod.ofNat (AzNat.ofNat 7) 3) == AzZMod.ofNat (AzNat.ofNat 7) 4
#guard -(AzZMod.ofNat (AzNat.ofNat 7) 0) == AzZMod.ofNat (AzNat.ofNat 7) 0
#guard -(AzZMod.ofNat (AzNat.ofNat 7) 1) == AzZMod.ofNat (AzNat.ofNat 7) 6
#guard -(AzZMod.ofNat (AzNat.ofNat 1000) 456) == AzZMod.ofNat (AzNat.ofNat 1000) 544

-- Addition in `ℤ/7`: `4+5 = 9 ≡ 2` (wraps), `2+3 = 5` (no wrap); `ℤ/1000`: `600+700 = 1300 ≡ 300`.
#guard AzZMod.ofNat (AzNat.ofNat 7) 4 + AzZMod.ofNat (AzNat.ofNat 7) 5 == AzZMod.ofNat (AzNat.ofNat 7) 2
#guard AzZMod.ofNat (AzNat.ofNat 7) 2 + AzZMod.ofNat (AzNat.ofNat 7) 3 == AzZMod.ofNat (AzNat.ofNat 7) 5
#guard AzZMod.ofNat (AzNat.ofNat 1000) 600 + AzZMod.ofNat (AzNat.ofNat 1000) 700 ==
  AzZMod.ofNat (AzNat.ofNat 1000) 300

-- Subtraction in `ℤ/7`: `5-3 = 2` (no borrow), `3-5 ≡ 5` (borrow), `0-1 ≡ 6`; `ℤ/1000`: `300-700 ≡ 600`.
#guard AzZMod.ofNat (AzNat.ofNat 7) 5 - AzZMod.ofNat (AzNat.ofNat 7) 3 == AzZMod.ofNat (AzNat.ofNat 7) 2
#guard AzZMod.ofNat (AzNat.ofNat 7) 3 - AzZMod.ofNat (AzNat.ofNat 7) 5 == AzZMod.ofNat (AzNat.ofNat 7) 5
#guard AzZMod.ofNat (AzNat.ofNat 7) 0 - AzZMod.ofNat (AzNat.ofNat 7) 1 == AzZMod.ofNat (AzNat.ofNat 7) 6
#guard AzZMod.ofNat (AzNat.ofNat 1000) 300 - AzZMod.ofNat (AzNat.ofNat 1000) 700 ==
  AzZMod.ofNat (AzNat.ofNat 1000) 600

-- Multiplication in `ℤ/7`: `5*3 = 15 ≡ 1`, `4*5 = 20 ≡ 6`, `6*6 = 36 ≡ 1`; `ℤ/1000`: `123*456 = 56088 ≡ 88`.
#guard AzZMod.ofNat (AzNat.ofNat 7) 5 * AzZMod.ofNat (AzNat.ofNat 7) 3 == AzZMod.ofNat (AzNat.ofNat 7) 1
#guard AzZMod.ofNat (AzNat.ofNat 7) 4 * AzZMod.ofNat (AzNat.ofNat 7) 5 == AzZMod.ofNat (AzNat.ofNat 7) 6
#guard AzZMod.ofNat (AzNat.ofNat 7) 6 * AzZMod.ofNat (AzNat.ofNat 7) 6 == AzZMod.ofNat (AzNat.ofNat 7) 1
#guard AzZMod.ofNat (AzNat.ofNat 1000) 123 * AzZMod.ofNat (AzNat.ofNat 1000) 456 ==
  AzZMod.ofNat (AzNat.ofNat 1000) 88

-- Squaring in `ℤ/7`: `3² = 9 ≡ 2`, `6² = 36 ≡ 1`; `ℤ/1000`: `123² = 15129 ≡ 129`.
#guard Square.square (AzZMod.ofNat (AzNat.ofNat 7) 3) == AzZMod.ofNat (AzNat.ofNat 7) 2
#guard Square.square (AzZMod.ofNat (AzNat.ofNat 7) 6) == AzZMod.ofNat (AzNat.ofNat 7) 1
#guard Square.square (AzZMod.ofNat (AzNat.ofNat 1000) 123) == AzZMod.ofNat (AzNat.ofNat 1000) 129

end Tests
