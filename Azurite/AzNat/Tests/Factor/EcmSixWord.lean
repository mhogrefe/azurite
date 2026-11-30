/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.EcmSixWord

/-! Tests of `Azurite.AzNat.Factor.EcmSixWord`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

/-- The Montgomery product against its definition: `r · 2^384 ≡ a b` and `r < n`. -/
private def mulOk (n a b : Nat) : Bool :=
  let w := SixWord.ofAzNat (N n)
  let r := (SixWord.toAzNat (SixWord.mulMont w (montNegInv w.w₀) (SixWord.ofAzNat (N a))
    (SixWord.ofAzNat (N b)))).toNat
  r < n && (r * 2 ^ 384) % n == (a * b) % n

#guard mulOk (2 ^ 300 + 157) 3 5 && mulOk (2 ^ 380 - 153) (2 ^ 380 - 154) (2 ^ 380 - 154)
#guard mulOk (2 ^ 253 + 21) (2 ^ 253 + 20) (2 ^ 253 + 20) && mulOk (2 ^ 380 - 153) 0 7
#guard (List.range 300).all fun i =>
  let n := 2 ^ 379 + 2 ^ 318 * (i * i + 1) + 2 ^ 200 * (5 * i + 9) + 2 ^ 70 * (7 * i + 3)
    + 2 * i + 1
  mulOk n ((3 ^ (230 + i)) % n) ((7 ^ (130 + i)) % n)
#guard (List.range 200).all fun i =>
  let n := 2 ^ (253 + i % 120) + 2 ^ 130 * (3 * i + 1) + 2 ^ 64 * (i + 1) + 2 * i + 1
  mulOk n ((3 ^ (170 + i)) % n) ((7 ^ (100 + i)) % n)
-- sums and differences modulo `n`
#guard (List.range 200).all fun i =>
  let n := 2 ^ 379 + 2 ^ 318 * (i * i + 1) + 2 ^ 130 * (11 * i + 5) + 2 * i + 1
  let a := (3 ^ (230 + i)) % n
  let b := (7 ^ (130 + i)) % n
  let w := SixWord.ofAzNat (N n)
  (SixWord.toAzNat (SixWord.addMod w (SixWord.ofAzNat (N a)) (SixWord.ofAzNat (N b)))).toNat
      == (a + b) % n &&
    (SixWord.toAzNat (SixWord.subMod w (SixWord.ofAzNat (N a)) (SixWord.ofAzNat (N b)))).toNat
      == (a + n - b) % n

-- curve by curve the same result as on `AzNat`
#guard (List.range 6).all fun i =>
  let n := N (10000000019 * (10 ^ 70 + 33))
  SixWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 4).all fun i =>
  let n := N (1000000007 * 1000000009 * (10 ^ 90 + 289))
  SixWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 4).all fun i =>
  let n := N (10 ^ 80 + 129)
  SixWord.curve n (30 + i) 300 300 == ECM.curve n (30 + i) 300 300
#guard ((List.range 6).filter fun i =>
  (SixWord.curve (N (10000000019 * (10 ^ 70 + 33))) (6 + i) 500 20000).isSome).length ≥ 1
-- the choice by size: two words, four, six
#guard (ECM.ecmLevelsFast (N (10000000019 * 100000000000000003)) 0 1).map toNat ==
  some 10000000019
#guard (ECM.ecmLevelsFast (N (10000000019 * (10 ^ 30 + 57))) 0 1).map toNat == some 10000000019
#guard (ECM.ecmLevelsFast (N (10000000019 * (10 ^ 70 + 33))) 0 1).map toNat == some 10000000019

end Tests
