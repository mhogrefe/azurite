/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.FastMul
import Azurite.AzPolynomial.KroneckerBits
import Azurite.Benchmark.PolyKronecker

open Azurite Azurite.AzPolynomial Azurite.Benchmark Azurite.Benchmark.PolyKronecker

/-!
# Kronecker substitution with blocks of bits against whole limbs

`benchmark poly_kronecker_bits <iters>` times, over `AzNat` and over `AzInt`, the default
product `*`, Kronecker substitution with whole-limb blocks (`mulKroneckerNat`,
`mulKroneckerInt`) and with blocks of bits (`mulKroneckerBitsNat`, `mulKroneckerBitsInt`), on
pairs of distinct factors and on squares: uniform coefficients of several sizes, and graded
coefficients `≈ i⁵` (a few bits at the start, several limbs at the end, like the series of `τ`,
which the default product's density test sends to Karatsuba).  Microseconds per product;
`"maxlen:L"` bounds the lengths.
-/

namespace Azurite.Benchmark.PolyKroneckerBits

/-- Coefficients about `(i + 1) ^ 5`, signs varying for `AzInt`. -/
def gradedNat (len seed : Nat) : AzPolynomial AzNat :=
  normalize <| (Array.range len).map fun i => AzNat.ofNat ((i + 1 + seed) ^ 5 + i)

def gradedInt (len seed : Nat) : AzPolynomial AzInt :=
  normalize <| (gradedNat len seed).coeffs.mapIdx fun i c =>
    if (i + seed) % 3 == 0 then -c.toAzInt else c.toAzInt

def run (limit : Nat) (cfg : Std.HashMap String String) : IO Unit := do
  let iters := max limit 1
  let maxLen := configGetNat cfg "maxlen" 16384
  let lensAll := [16, 64, 256, 1024, 4096, 16384]
  let lens := lensAll.filter (· ≤ maxLen)
  let reps (len bits : Nat) : Nat := min 200 (max 2 (iters * 65536 / (len * (bits / 64 + 1))))
  -- AzNat
  for bits in [8, 30, 60, 100, 200, 1000] do
    IO.println s!"AzNat, {bits}-bit coefficients (µs: default / limbs / bits)"
    for len in lens do
      let r := reps len bits
      let pairs := (Array.range r).map fun i =>
        (testNat bits len (2 * i + 1), testNat bits len (2 * i + 2))
      report len [(· * ·), mulKroneckerNat, mulKroneckerBitsNat] pairs
  IO.println "AzNat, graded coefficients ≈ i⁵ (µs: default / limbs / bits)"
  for len in lens do
    let r := reps len 64
    let pairs := (Array.range r).map fun i => (gradedNat len (2 * i + 1), gradedNat len (2 * i + 2))
    report len [(· * ·), mulKroneckerNat, mulKroneckerBitsNat] pairs
  -- AzInt
  for bits in [8, 30, 60, 100, 200, 1000] do
    IO.println s!"AzInt, {bits}-bit coefficients (µs: default / limbs / bits)"
    for len in lens do
      let r := reps len bits
      let pairs := (Array.range r).map fun i =>
        (testInt bits len (2 * i + 1), testInt bits len (2 * i + 2))
      report len [(· * ·), mulKroneckerInt, mulKroneckerBitsInt] pairs
  IO.println "AzInt, graded coefficients ≈ i⁵ (µs: default / limbs / bits)"
  for len in lens do
    let r := reps len 64
    let pairs := (Array.range r).map fun i => (gradedInt len (2 * i + 1), gradedInt len (2 * i + 2))
    report len [(· * ·), mulKroneckerInt, mulKroneckerBitsInt] pairs
  -- squares (the same polynomial twice: the square paths)
  for bits in [30, 200] do
    IO.println s!"AzInt squares, {bits}-bit coefficients (µs: default / limbs / bits)"
    for len in lens do
      let r := reps len bits
      let pairs := (Array.range r).map fun i =>
        let p := testInt bits len (2 * i + 1)
        (p, p)
      report len [(· * ·), mulKroneckerInt, mulKroneckerBitsInt] pairs
  IO.println "AzInt squares, graded coefficients (µs: default / limbs / bits)"
  for len in lens do
    let r := reps len 64
    let pairs := (Array.range r).map fun i =>
      let p := gradedInt len (2 * i + 1)
      (p, p)
    report len [(· * ·), mulKroneckerInt, mulKroneckerBitsInt] pairs

end Azurite.Benchmark.PolyKroneckerBits
