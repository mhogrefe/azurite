/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.StirlingFirst
import Azurite.Benchmark.Common

open Azurite Azurite.Benchmark

/-!
# Unsigned Stirling numbers of the first kind: band against product tree

`benchmark stirling_first 0 "ns:100/300/1000,ms:4/8/16/32/64/128"` times, for each `n` and
each `m = min(k, n − k)` (with `k = m`), the band `unsignedStirlingFirstBand n m` and the
product tree `(risingProduct 0 n).coeff m` (whose cost does not depend on `k`), and prints
their ratio.  Each time is the median of three runs of an adaptive number of iterations.
-/

namespace Azurite.Benchmark.StirlingFirst

private def ms (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 1000) % 1000
  s!"{m}.{if f < 100 then "0" else ""}{if f < 10 then "0" else ""}{f}"

/-- `iters` calls of `f z`, `z` a runtime `0`, so that the call cannot be hoisted out of the
loop; nanoseconds per call. -/
def timeLoop (iters z : Nat) (f : Nat → Nat) : IO UInt64 := do
  let t0 ← monoNanos
  let mut acc := 0
  for i in [0:iters] do
    acc := acc + f (z + i - i)
  let t1 ← monoNanos
  if acc == 12345678901234567 then IO.println "!"
  return (t1 - t0) / iters.toUInt64

/-- Nanoseconds per call: iterations adapted to about 100 ms, median of three. -/
def timeIt (f : Nat → Nat) : IO UInt64 := do
  let z := ((← monoNanos) % 1).toNat
  let t0 ← timeLoop 1 z f
  let iters := if t0 = 0 then 100000 else max 1 (100000000 / t0.toNat)
  let a ← timeLoop iters z f
  let b ← timeLoop iters z f
  let c ← timeLoop iters z f
  return median3 a b c

/-- A `/`-separated list of naturals from the config. -/
def natList (cfg : Std.HashMap String String) (key : String) (default : Array Nat) :
    Array Nat :=
  match cfg[key]? with
  | some v => ((v.splitOn "/").filterMap fun t => t.trimAscii.toString.toNat?).toArray
  | none => default

/-- Where the time of the top node goes for `n`: the two halves, the packing, the integer
product and the unpacking. -/
def profile (n : Nat) : IO Unit := do
  let h := n / 2
  let l := AzNat.risingProduct 0 h
  let r := AzNat.risingProduct h (n - h)
  let tL ← timeIt fun z => (AzNat.risingProduct z h).coeffs.size
  let tR ← timeIt fun z => (AzNat.risingProduct (h + z) (n - h)).coeffs.size
  let w := AzNat.maxLimbs l.coeffs + AzNat.maxLimbs r.coeffs +
    ((l.coeffs.size + r.coeffs.size).log2 + 1 + 63) / 64
  let tPack ← timeIt fun z => (AzNat.kroneckerPack (w + z) l.coeffs).size +
    (AzNat.kroneckerPack w r.coeffs).size
  let x := AzNat.kroneckerPack w l.coeffs
  let y := AzNat.kroneckerPack w r.coeffs
  let tMul ← timeIt fun z => (x * (y + AzNat.ofNat z)).size
  let tAll ← timeIt fun z =>
    (AzPolynomial.mulKroneckerNat l (r + 0 * AzPolynomial.normalize #[AzNat.ofNat z])).coeffs.size
  IO.println s!"n = {n}: w = {w}, packed {x.limbs.size} x {y.limbs.size} limbs; halves \
    {ms tL} + {ms tR} ms, pack {ms tPack} ms, integer product {ms tMul} ms, \
    whole node {ms tAll} ms"

def run (cfg : Std.HashMap String String) : IO Unit := do
  for n in natList cfg "profile" #[] do
    profile n
  let ns := natList cfg "ns" #[100, 300, 1000]
  let msList := natList cfg "ms" #[4, 8, 16, 32, 64, 128]
  for n in ns do
    let tTree ← timeIt fun z => (AzNat.unsignedStirlingFirstTree (n + z) (n / 2)).size
    IO.println s!"n = {n}: tree {ms tTree} ms"
    for m in msList do
      if 2 * m ≤ n then
        let tBand ← timeIt fun z => (AzNat.unsignedStirlingFirstBand (n + z) m).size
        let ratio := (tBand.toNat * 100) / max 1 tTree.toNat
        IO.println s!"  m = {m}: band {ms tBand} ms, band / tree = {ratio}%"

end Azurite.Benchmark.StirlingFirst
