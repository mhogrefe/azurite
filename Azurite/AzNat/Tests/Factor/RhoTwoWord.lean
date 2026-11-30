/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.RhoTwoWord

/-! Tests of `Azurite.AzNat.Factor.RhoTwoWord`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

/-- The Montgomery product of two words against its definition: `mulMont a b · 2^128 ≡ a b`
and `mulMont a b < n`. -/
private def mulOk (n a b : Nat) : Bool :=
  let w (x : Nat) : UInt64 × UInt64 := ((x / 2 ^ 64).toUInt64, (x % 2 ^ 64).toUInt64)
  let r := TwoWord.mulMont (w n).1 (w n).2 (montNegInv (w n).2) (w a).1 (w a).2 (w b).1 (w b).2
  let v := r.1.toNat * 2 ^ 64 + r.2.toNat
  v < n && (v * 2 ^ 128) % n == (a * b) % n

#guard mulOk (2 ^ 100 + 277) 3 5 && mulOk (2 ^ 100 + 277) (2 ^ 100 + 276) (2 ^ 100 + 276)
#guard mulOk (2 ^ 126 - 137) (2 ^ 126 - 138) (2 ^ 126 - 138) && mulOk (2 ^ 126 - 137) 0 7
#guard (List.range 300).all fun i =>
  let n := 2 ^ 125 + 2 ^ 70 * (i * i + 1) + 2 * i + 1
  mulOk n ((3 ^ (60 + i)) % n) ((7 ^ (40 + i)) % n)
#guard (List.range 100).all fun i =>
  let n := 2 ^ 64 + 2 * i + 1
  mulOk n ((3 ^ (60 + i)) % n) ((7 ^ (40 + i)) % n)
#guard TwoWord.addMod 1 5 1 3 0 4 == (0, 2) && TwoWord.addMod 1 5 0 3 0 4 == (0, 7)
#guard TwoWord.absDiff 1 0 0 1 == (0, 18446744073709551615) && TwoWord.absDiff 0 1 1 0 ==
  (0, 18446744073709551615)

private def splits (n : Nat) : Bool :=
  match (TwoWord.rhoBrent (N n) 1 64 4000000).1 with
  | some d => 1 < d.toNat && d.toNat < n && n % d.toNat == 0
  | none => false

#guard splits (1000003 * (2 ^ 61 - 1))
#guard splits (1000003 * (10 ^ 30 + 57))
#guard splits ((2 ^ 31 - 1) * (2 ^ 61 - 1))
#guard splits (4294967311 * 4294967357 * 4294967371)
#guard splits ((2 ^ 61 - 1) * (2 ^ 61 - 1) * 5)
-- exactly 64 bits
#guard splits (2000000011 * 7000000001)
-- outside its range: less than 64 bits, or more than 126
#guard (TwoWord.rhoBrent (N (10007 * 10009)) 1 64 1000).1 == none
#guard (TwoWord.rhoBrent (N (1000003 * (10 ^ 50 + 151))) 1 64 1000).1 == none

end Tests
