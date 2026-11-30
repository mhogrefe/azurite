/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Sqrt

/-! Tests of `Azurite.AzZMod.Sqrt`. -/

section Tests

open Azurite Azurite.AzZMod

private def N (s : String) : AzNat := (AzNat.parse s).get!

/-- `sqrt?` of `a` modulo `p`, as a decimal string (`"none"` for a non-residue). -/
private def S (p a : String) : String :=
  let m := N p
  if h : m.limbs.size = 0 then "zero modulus" else
    haveI : NeZero m.toNat := ⟨fun h0 => h ((AzNat.toNat_eq_zero_iff m).mp h0)⟩
    match sqrt? (ofAzNat m (N a)) with
    | none => "none"
    | some r => toString r.val

/-- A found root squares back to the input. -/
private def squaresBack (p a : String) : Bool :=
  let m := N p
  if h : m.limbs.size = 0 then false else
    haveI : NeZero m.toNat := ⟨fun h0 => h ((AzNat.toNat_eq_zero_iff m).mp h0)⟩
    match sqrt? (ofAzNat m (N a)) with
    | none => true
    | some r => Square.square r = ofAzNat m (N a)

-- `p = 2`
#guard S "2" "0" == "0"
#guard S "2" "1" == "1"
-- `p ≡ 3 (mod 4)`: `7`, `11`, `19`
#guard S "7" "2" == "3"              -- 3² = 9 ≡ 2; roots 3, 4
#guard S "7" "3" == "none"
#guard S "7" "0" == "0"
#guard S "11" "5" == "4"             -- 4² = 16 ≡ 5; roots 4, 7
#guard S "19" "11" == "7"            -- 7² = 49 ≡ 11; roots 7, 12
-- `p ≡ 5 (mod 8)`: `5`, `13`, `29`
#guard S "5" "4" == "2"
#guard S "5" "2" == "none"
#guard S "13" "10" == "6"            -- 6² = 36 ≡ 10; roots 6, 7
#guard S "13" "12" == "5"            -- 5² = 25 ≡ 12; roots 5, 8
#guard S "29" "5" == "11"            -- 11² = 121 ≡ 5; roots 11, 18
#guard S "29" "2" == "none"
-- `p ≡ 1 (mod 8)` (Tonelli–Shanks): `17`, `41`, `97`, `257`
#guard S "17" "2" == "6"             -- 6² = 36 ≡ 2; roots 6, 11
#guard S "17" "3" == "none"
#guard S "41" "5" == "13"            -- 13² = 169 ≡ 5; roots 13, 28
#guard S "97" "2" == "14"            -- 14² = 196 ≡ 2; roots 14, 83
#guard S "97" "5" == "none"
#guard S "257" "2" == "60"           -- 60² = 3600 ≡ 2; roots 60, 197
#guard S "257" "3" == "none"
-- `p = 2^255 − 19 ≡ 5 (mod 8)`: `sqrt(−1) = 2^((p−1)/4)`
#guard S "57896044618658097711785492504343953926634992332820282019728792003956564819949"
  "57896044618658097711785492504343953926634992332820282019728792003956564819948" ==
  "19681161376707505956807079304988542015446066515923890162744021073123829784752"
-- `p = 2^127 − 1 ≡ 3 (mod 4)`
#guard S "170141183460469231731687303715884105727" "4" == "2"
#guard S "170141183460469231731687303715884105727" "2" == "18446744073709551616"  -- 2^64
-- `p = 2^64 − 2^32 + 1 ≡ 1 (mod 8)` with `2^32 ∣ p − 1` (deep Tonelli–Shanks loop)
#guard S "18446744069414584321" "4" == "2"
#guard S "18446744069414584321" "9" == "3"
#guard S "18446744069414584321" "7" == "none"
-- the result squares back to the input, on a batch
#guard [("18446744069414584321", "1234567890123"), ("18446744069414584321", "3"),
    ("170141183460469231731687303715884105727", "123456789"),
    ("57896044618658097711785492504343953926634992332820282019728792003956564819949", "17"),
    ("97", "33"), ("41", "40"), ("13", "4")].all fun (p, a) => squaresBack p a

end Tests
