/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Kronecker

namespace Azurite.AzPolynomial

-- ── Tests ───────────────────────────────────────────────────────────────────

/-- A polynomial with `len` coefficients modulo `m` (test data). -/
private def testPoly (m : AzNat) [NeZero m.toNat] (len seed : Nat) : AzPolynomial (AzZMod m) :=
  normalize <| (Array.range len).map fun i =>
    AzZMod.ofAzNat m (AzNat.ofNat ((1000003 + seed) ^ (i + 3) + i * i + seed))

/-- `mulKronecker` against the schoolbook product on factors of `a` and `b` coefficients. -/
private def agrees (m a b : Nat) : Bool :=
  if h : m ≠ 0 then
    haveI : NeZero m := ⟨h⟩
    let p := testPoly (AzNat.ofNat m) a 1
    let q := testPoly (AzNat.ofNat m) b 2
    decide (mulKronecker p q = mulBasecaseFold p q)
  else false

/-- `mulKronecker2` and the two squares against the schoolbook product. -/
private def agrees2 (m a b : Nat) : Bool :=
  if h : m ≠ 0 then
    haveI : NeZero m := ⟨h⟩
    let p := testPoly (AzNat.ofNat m) a 1
    let q := testPoly (AzNat.ofNat m) b 2
    decide (mulKronecker2 p q = mulBasecaseFold p q) &&
      decide (mulKronecker2 p p = mulBasecaseFold p p) &&
      decide (mulKronecker p p = mulBasecaseFold p p)
  else false

#guard agrees2 7 5 9
#guard agrees2 2 6 6
#guard agrees2 1 3 4
#guard agrees2 1000003 1 7
#guard agrees2 1000003 8 1
#guard agrees2 (2 ^ 64 - 59) 9 6
#guard agrees2 (2 ^ 127 - 1) 6 11
#guard agrees2 (2 ^ 200 + 235) 12 12
#guard agrees2 (2 ^ 64 + 13) 5 8
#guard agrees2 (2 ^ 128 - 159) 20 20
#guard agrees2 (2 ^ 255 - 19) 9 14
#guard agrees2 (3 ^ 100) 16 16
#guard agrees2 (2 ^ 192) 7 7
#guard agrees 7 5 9
#guard agrees 2 6 6
#guard agrees 1 3 4
#guard agrees 65537 1 12
#guard agrees 65537 12 12
#guard agrees (2 ^ 64 - 59) 7 20
#guard agrees (2 ^ 64) 9 9
#guard agrees (2 ^ 127 - 1) 16 5
#guard agrees (2 ^ 521 - 1) 10 10
#guard mulKronecker (0 : AzPolynomial (AzZMod (AzNat.ofNat 7))) (testPoly _ 4 1) = 0
-- the largest residues: every coefficient of the product of the lifts is `len · (m − 1)²`
#guard
  let m := AzNat.ofNat (2 ^ 64)
  let p : AzPolynomial (AzZMod m) :=
    normalize ((Array.range 40).map fun _ => AzZMod.ofAzNat m (AzNat.ofNat (2 ^ 64 - 1)))
  decide (mulKronecker p p = mulBasecaseFold p p)

/-- Test data over `AzNat` and `AzInt`. -/
private def testNat (len seed : Nat) : AzPolynomial AzNat :=
  normalize <| (Array.range len).map fun i =>
    AzNat.ofNat (((1000003 + seed) ^ (i % 7 + 1) + i * i + seed) % (10 ^ (3 + 5 * (i % 9))))

private def testInt (len seed : Nat) : AzPolynomial AzInt :=
  normalize <| (Array.range len).map fun i =>
    let c := (AzNat.ofNat (((1000003 + seed) ^ (i % 7 + 1) + i * i + seed) %
      (10 ^ (3 + 5 * (i % 9))))).toAzInt
    if (i + seed) % 3 == 0 then -c else c

#guard mulKroneckerNat (testNat 5 1) (testNat 9 2) = mulBasecaseFold (testNat 5 1) (testNat 9 2)
#guard mulKroneckerNat (testNat 1 1) (testNat 30 2) = mulBasecaseFold (testNat 1 1) (testNat 30 2)
#guard mulKroneckerNat (testNat 40 3) (testNat 40 4) =
  mulBasecaseFold (testNat 40 3) (testNat 40 4)
#guard mulKroneckerNat 0 (testNat 4 1) = 0
#guard mulKroneckerInt (testInt 5 1) (testInt 9 2) = mulBasecaseFold (testInt 5 1) (testInt 9 2)
#guard mulKroneckerInt (testInt 1 1) (testInt 30 2) = mulBasecaseFold (testInt 1 1) (testInt 30 2)
#guard mulKroneckerInt (testInt 40 3) (testInt 40 4) =
  mulBasecaseFold (testInt 40 3) (testInt 40 4)
#guard mulKroneckerInt (testInt 12 5) (testInt 12 5) =
  mulBasecaseFold (testInt 12 5) (testInt 12 5)
#guard mulKroneckerInt (testInt 4 1) 0 = 0
-- extreme coefficients `±(2^64 − 1)`: the blocks reach both ends of their range
#guard
  let c := (AzNat.ofNat (2 ^ 64 - 1)).toAzInt
  let p : AzPolynomial AzInt := normalize ((Array.range 33).map fun _ => c)
  let q : AzPolynomial AzInt := normalize ((Array.range 33).map fun _ => -c)
  mulKroneckerInt p q = mulBasecaseFold p q && mulKroneckerInt p p = mulBasecaseFold p p &&
    mulKroneckerInt q q = mulBasecaseFold q q

end Azurite.AzPolynomial
