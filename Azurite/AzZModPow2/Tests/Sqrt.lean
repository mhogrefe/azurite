/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZModPow2.Sqrt

/-! Tests of `Azurite.AzZModPow2.Sqrt`. -/

section Tests

open Azurite Azurite.AzZModPow2

/-- `sqrt?` of `a` modulo `2^k`, as a decimal string (`"none"` for a non-square). -/
private def S (k a : Nat) : String :=
  match sqrt? (AzZModPow2.ofNat k a) with
  | none => "none"
  | some r => AzZModPow2.toString r

-- tiny moduli
#guard S 0 0 == "0"
#guard S 1 0 == "0"
#guard S 1 1 == "1"
#guard S 2 1 == "1"
#guard S 2 2 == "none"
#guard S 2 3 == "none"
#guard S 3 1 == "1"                 -- roots 1, 3, 5, 7
#guard S 3 4 == "2"                 -- roots 2, 6
#guard S 3 3 == "none"
#guard S 3 5 == "none"
#guard S 3 2 == "none"
#guard S 4 9 == "3"                 -- roots 3, 5, 11, 13
#guard S 4 12 == "none"             -- 4 · 3, and 3 is not a square modulo 4
#guard S 4 8 == "none"              -- odd valuation
#guard S 5 17 == "7"                -- roots 7, 9, 23, 25
#guard S 5 25 == "5"                -- roots 5, 11, 21, 27
#guard S 5 4 == "2"
#guard S 5 16 == "4"                -- roots 4, 12, 20, 28
-- one limb
#guard S 64 17 == "405959429219100393"
#guard S 64 (17 <<< 20) == "2195515552539648"
#guard S 64 (3 <<< 4) == "none"
#guard S 64 0 == "0"
-- multi-limb: the least root of `x²` is `x` itself when `x < 2^(k−1) − x`
#guard S 200 (12345678901234567890123456789 ^ 2) == "12345678901234567890123456789"
#guard S 200 ((12345678901234567890123456789 ^ 2) <<< 6) == "98765431209876543120987654312"
#guard S 200 ((12345678901234567890123456789 ^ 2) <<< 7) == "none"
#guard S 200 (12345678901234567890123456789 ^ 2 + 2) == "none"
-- every result squares back to the input
#guard [(5, 17), (5, 25), (64, 17), (64, 17 <<< 20), (200, 12345678901234567890123456789 ^ 2),
    (200, (12345678901234567890123456789 ^ 2) <<< 6), (130, 33), (130, 33 <<< 64)].all
  fun (k, a) =>
    match sqrt? (AzZModPow2.ofNat k a) with
    | none => false
    | some r => r * r = AzZModPow2.ofNat k a

end Tests
