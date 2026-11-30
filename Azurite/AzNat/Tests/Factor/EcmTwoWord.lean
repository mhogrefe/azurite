/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.EcmTwoWord

/-! Tests of `Azurite.AzNat.Factor.EcmTwoWord`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

-- curve by curve the two versions give the same result (found or not, and the same divisor)
#guard (List.range 12).all fun i =>
  let n := N (10000000019 * 10000000033 * 1000003)
  TwoWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 8).all fun i =>
  let n := N ((2 ^ 61 - 1) * (2 ^ 62 + 135))
  TwoWord.curve n (6 + i) 500 500 == ECM.curve n (6 + i) 500 500
#guard (List.range 6).all fun i =>
  let n := N (2 ^ 64 + 13)
  TwoWord.curve n (20 + i) 500 20000 == ECM.curve n (20 + i) 500 20000
-- and some of those curves do find something
#guard ((List.range 12).filter fun i =>
  (TwoWord.curve (N (10000000019 * 10000000033 * 1000003)) (6 + i) 500 20000).isSome).length ≥ 3
#guard TwoWord.subMod 1 5 0 3 0 4 == (1, 4)
#guard TwoWord.subMod 1 5 1 3 0 4 == (0, 18446744073709551615)

end Tests
