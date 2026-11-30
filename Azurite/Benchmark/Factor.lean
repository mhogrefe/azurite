/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor
import Azurite.Benchmark.Common

open Azurite Azurite.Benchmark

/-!
# Integer factorization: timing

`benchmark factor <limit>`: `AzNat.factor` on products of two primes of `d` digits each, for
`d = 4, …, limit` (default 12 when `0`), three products per size; then on a few numbers of
other shapes.  The time grows quickly with `limit`: about a minute for `30`, and by estimate
most of an hour for `40` (not run since the sieve was made faster).  One line per number:
the time, and of it the time of the primality proofs of the two factors.
-/

namespace Azurite.Benchmark.Factor

private def ms (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 1000) % 1000
  s!"{m}.{if f < 100 then "0" else ""}{if f < 10 then "0" else ""}{f}"

/-- The first prime from `m` on. -/
def nextPrime (m : AzNat) : AzNat := Id.run do
  let mut c := if m.isOdd then m else m + 1
  for _ in [0:100000] do
    if AzNat.isPrime c then return c
    c := c + AzNat.ofNat 2
  return c

def showFactors (l : List (AzNat × Nat)) : String :=
  " · ".intercalate (l.map fun (p, e) => if e = 1 then s!"{p}" else s!"{p}^{e}")

def line (name : String) (n : AzNat) : IO Unit := do
  let (f, t) ← timeNsIter 1 fun _ => AzNat.factor n
  let (_, tp) ← timeNsIter 1 fun _ => f.all fun pe => AzNat.isPrime pe.1
  IO.println s!"{name} ({n.size} bits): {ms t}ms (primality {ms tp}ms)  {showFactors f}"

/-- `benchmark factor 1000`: the time of the elliptic curve method to split products of two
primes of 16 and of 19 digits (two words), for several first-stage bounds and ratios
`B₂/B₁`: the total over 12 runs with different ranges of `σ`, up to 400 curves each. -/
def tuneEcm : IO Unit := do
  for (d, e) in [(16, 16), (19, 19), (20, 20), (20, 40)] do
    let n := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 3 + 1) *
      nextPrime (AzNat.pow (AzNat.ofNat 10) (e - 1) * AzNat.ofNat 7 + 1)
    for B₁ in (if d = 20 then [5000, 11000, 25000] else [1000, 2000, 5000, 11000, 25000]) do
      for ratio in [10, 25, 50, 100, 200] do
        let (found, t) ← timeNsIter 1 fun _ =>
          ((List.range 12).filter fun i =>
            (AzNat.ECM.ecmFast n 400 B₁ (ratio * B₁) (1000 * (i + 1))).isSome).length
        IO.println s!"{d}+{e} digits, B1 = {B₁}, B2 = {ratio} B1: {ms t}ms for 12 runs \
          ({found} found)"

/-- `benchmark factor 2000`: `AzNat.factor` on exactly three numbers, the products of the first
primes above `3 · 10^(d−1)` and `7 · 10^(d−1)` for `d = 36, 38, 40` (72, 76 and 80 digits).
About nine minutes in all. -/
def largeProducts : IO Unit := do
  for d in [36, 38, 40] do
    let p := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 3 + 1)
    let q := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 7 + 1)
    line s!"{d}+{d} digits" (p * q)
    (← IO.getStdout).flush

/-- `benchmark factor 3000`: what the steps of `findDivisor` before the sieve cost on a product
of two primes of equal length (so that they find nothing): the short rho run, a curve of each
level, and the `p − 1` and `p + 1` methods, for 30 to 90 digits. -/
def stepCosts : IO Unit := do
  for d in [30, 38, 40, 50, 60, 70, 76, 80, 90] do
    let h := d / 2
    let n := nextPrime (AzNat.pow (AzNat.ofNat 10) (h - 1) * AzNat.ofNat 3 + 1) *
      nextPrime (AzNat.pow (AzNat.ofNat 10) (d - h - 1) * AzNat.ofNat 7 + 1)
    let (r, tr) ← timeNsIter 1 fun _ =>
      (AzNat.pollardRho n 1 (if n.size ≤ 126 then 1 <<< 18 else 1 <<< 14)).isSome
    let mut out := s!"{d} digits ({n.size} bits): rho {ms tr}ms ({r})"
    for (level, k) in [(0, 8), (1, 4), (2, 2), (3, 1)] do
      if level ≤ 1 || d ≥ 50 then
        let (f, t) ← timeNsIter 1 fun _ => (AzNat.ECM.ecmAt n level k).isSome
        out := out ++ s!"; level {level}: {ms (t / k.toUInt64)}ms per curve ({f})"
    if d ≥ 50 then
      let (f, t) ← timeNsIter 1 fun _ =>
        (AzNat.PM1.pMinusOne n 2 AzNat.pm1B₁ AzNat.pm1B₂).isSome
      let (g, u) ← timeNsIter 1 fun _ =>
        (AzNat.PM1.pPlusOne n 3 AzNat.pm1B₁ AzNat.pm1B₂).isSome
      out := out ++ s!"; p - 1 {ms t}ms ({f}); p + 1 {ms u}ms ({g})"
    IO.println out
    (← IO.getStdout).flush

/-- `benchmark factor 4000`: the primality proof of five primes of each size by Lucas's test
(`lucasCertified`, with `n − 1` factored by the unverified searches) and by an elliptic curve
certificate (`ECPP.provePrime`), in ms per prime.  A few seconds. -/
def lucasOrCurves : IO Unit := do
  for bits in [66, 72, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128] do
    let mut out := s!"{bits} bits:"
    let mut tl : UInt64 := 0
    let mut te : UInt64 := 0
    for i in [0:5] do
      let p := nextPrime ((AzNat.ofNat 1 <<< (bits - 1)) +
        AzNat.ofNat (i + 1) * ((AzNat.ofNat 1 <<< (bits - 1)) / AzNat.ofNat 7))
      let (a, t₁) ← timeNsIter 1 fun _ => AzNat.lucasCertified 40 p
      let (b, t₂) ← timeNsIter 1 fun _ => ECPP.provePrime p
      tl := tl + t₁
      te := te + t₂
      out := out ++ s!"  {ms t₁}{if a then "" else "(none)"} / {ms t₂}{if b then "" else "(none)"}"
    IO.println s!"{out}   mean {ms (tl / 5)} / {ms (te / 5)}"
    (← IO.getStdout).flush

/-- `benchmark factor 5000`: the spread of the time of `factor` on products of two primes of
16 and of 17 digits (three numbers of each size): thirty runs of the whole and of each step
(rho, the curves in tasks and one after the other, the sieve), the least and the greatest
time (ms). -/
def spread : IO Unit := do
  let list (ts : Array UInt64) : String :=
    s!"{ms (ts.foldl min ts[0]!)}–{ms (ts.foldl max 0)}"
  for (d, a, b) in [(16, 3, 7), (16, 2, 7), (16, 8, 3), (17, 3, 7), (17, 2, 7), (17, 8, 3)] do
    let p := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat a + 1)
    let q := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat b + 1)
    let n := p * q
    let digits := (n.size * 30103 + 99999) / 100000
    let B₁ := 2000
    let B₂ := AzNat.ECM.stage2Ratio n.size * B₁
    let mut tAll : Array UInt64 := #[]
    let mut tRho : Array UInt64 := #[]
    let mut tPar : Array UInt64 := #[]
    let mut tSeq : Array UInt64 := #[]
    let mut tQs : Array UInt64 := #[]
    for _ in [0:30] do
      let (_, t) ← timeNsIter 1 fun _ => AzNat.factor n
      tAll := tAll.push t
      let (_, t) ← timeNsIter 1 fun _ => AzNat.pollardRho n 1 (AzNat.rhoBefore n digits)
      tRho := tRho.push t
      let (_, t) ← timeNsIter 1 fun _ => AzNat.ECM.ecmAt n 0 6
      tPar := tPar.push t
      let (_, t) ← timeNsIter 1 fun _ =>
        let ctx := AzNat.MontCtx.make n
        let powers := AzNat.ECM.stage1Powers B₁
        let isP := AzNat.ECM.primeFlags B₁ B₂
        (List.range 6).findSome? fun i => AzNat.TwoWord.curveWith ctx n (6 + i) B₁ B₂ powers isP
      tSeq := tSeq.push t
      let (_, t) ← timeNsIter 1 fun _ => AzNat.QS.qs n
      tQs := tQs.push t
    IO.println s!"{d}+{d} digits, {a} and {b} ({n.size} bits, {digits} digits): factor \
      {list tAll}; rho {list tRho}; six curves in tasks {list tPar}, in turn {list tSeq}; \
      sieve {list tQs}"

def run (limit : Nat) : IO Unit := do
  if limit = 5000 then
    spread
    return
  if limit = 4000 then
    lucasOrCurves
    return
  if limit = 3000 then
    stepCosts
    return
  if limit = 2000 then
    largeProducts
    return
  if limit = 1000 then
    tuneEcm
    return
  let top := if limit = 0 then 12 else limit
  for d in [4:top + 1] do
    for j in [0:3] do
      let p := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat (2 + 3 * j) + 1)
      let q := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat (7 - 2 * j) + 1)
      line s!"{d}+{d} digits" (p * q)
  line "30!" ((List.range 30).foldl (fun acc i => acc * AzNat.ofNat (i + 1)) 1)
  line "10^40 + 1" (AzNat.pow (AzNat.ofNat 10) 40 + 1)
  line "2^101 - 1" (AzNat.pow (AzNat.ofNat 2) 101 - 1)
  line "2^64 + 1" (AzNat.pow (AzNat.ofNat 2) 64 + 1)
  line "(10^9 + 7)^5" (AzNat.pow (AzNat.ofNat 1000000007) 5)
  -- a 16-digit prime with `p − 1` (resp. `p + 1`) made of primes below 12000 (16000), times
  -- a 51-digit prime
  let big := AzNat.pow (AzNat.ofNat 10) 50 + AzNat.ofNat 151
  line "p - 1 smooth (16 digits) x 51 digits" (AzNat.ofNat 1091614439518223 * big)
  line "p + 1 smooth (16 digits) x 51 digits" (AzNat.ofNat 1270305450585217 * big)
  let (g, t) ← timeNsIter 1 fun _ =>
    AzNat.PM1.pMinusOne (AzNat.ofNat 1091614439518223 * big) 2 AzNat.pm1B₁ AzNat.pm1B₂
  IO.println s!"   p - 1 alone, default bounds: {ms t}ms ({g.isSome})"
  let (g, t) ← timeNsIter 1 fun _ =>
    AzNat.PM1.pPlusOne (AzNat.ofNat 1270305450585217 * big) 3 AzNat.pm1B₁ AzNat.pm1B₂
  IO.println s!"   p + 1 alone, default bounds: {ms t}ms ({g.isSome})"
  -- products of two primes of 15 to 20 digits, and of a 20- and a 40-digit prime
  for d in [15, 16, 17, 18, 19, 20] do
    if d > top then break
    let p := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 3 + 1)
    let q := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 7 + 1)
    line s!"{d}+{d} digits" (p * q)
  if top ≥ 20 then
    let p := nextPrime (AzNat.pow (AzNat.ofNat 10) 19 * AzNat.ofNat 3 + 1)
    line "20+40 digits" (p * nextPrime (AzNat.pow (AzNat.ofNat 10) 39 * AzNat.ofNat 7 + 1))
  -- balanced products above 20 digits per prime: the quadratic sieve's range
  for d in [22, 24, 26, 28, 30] do
    if d > top then break
    let p := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 3 + 1)
    let q := nextPrime (AzNat.pow (AzNat.ofNat 10) (d - 1) * AzNat.ofNat 7 + 1)
    line s!"{d}+{d} digits" (p * q)
  -- one curve at each of the first levels, without success (a product of two 51-digit
  -- primes, 333 bits), and on two words
  let two51 := big * (AzNat.pow (AzNat.ofNat 10) 50 + AzNat.ofNat 447)
  for (B₁, _) in AzNat.ECM.levels.take 4 do
    let (g, t) ← timeNsIter 1 fun _ => AzNat.ECM.curve two51 6 B₁ (100 * B₁)
    let (g1, t1) ← timeNsIter 1 fun _ => AzNat.ECM.curve two51 6 B₁ B₁
    let m101 := AzNat.pow (AzNat.ofNat 2) 101 - 1
    let (h, u) ← timeNsIter 1 fun _ => AzNat.ECM.curve m101 6 B₁ (100 * B₁)
    let (h2, u2) ← timeNsIter 1 fun _ => AzNat.TwoWord.curve m101 6 B₁ (100 * B₁)
    let (h3, u3) ← timeNsIter 1 fun _ => AzNat.TwoWord.curve m101 6 B₁ B₁
    IO.println s!"   one curve, B1 = {B₁}: 333 bits {ms t}ms ({g.isSome}; first stage \
      {ms t1}ms, {g1.isSome}); 101 bits on AzNat {ms u}ms ({h.isSome}), in two words \
      {ms u2}ms ({h2.isSome}; first stage {ms u3}ms, {h3.isSome})"
  -- one curve in four words against `AzNat`, at 217 bits
  let n217 := AzNat.ofNat 1270305450585217 * big
  for (B₁, _) in AzNat.ECM.levels.take 3 do
    let (g, t) ← timeNsIter 1 fun _ => AzNat.ECM.ecm n217 4 B₁ (100 * B₁) 900
    let (h, u) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast n217 4 B₁ (100 * B₁) 900
    let (h1, u1) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast n217 4 B₁ B₁ 900
    IO.println s!"   four curves at 217 bits, B1 = {B₁}: AzNat {ms t}ms ({g.isSome}), four \
      words {ms u}ms ({h.isSome}; first stage alone {ms u1}ms, {h1.isSome})"
  -- four curves in six words against `AzNat`, at 333 bits
  for (B₁, _) in AzNat.ECM.levels.take 3 do
    let (g, t) ← timeNsIter 1 fun _ => AzNat.ECM.ecm two51 4 B₁ (25 * B₁) 900
    let (h, u) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast two51 4 B₁ (25 * B₁) 900
    let (h1, u1) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast two51 4 B₁ B₁ 900
    IO.println s!"   four curves at 333 bits, B1 = {B₁}, B2 = 25 B1: AzNat {ms t}ms \
      ({g.isSome}), six words {ms u}ms ({h.isSome}; first stage alone {ms u1}ms, {h1.isSome})"
  -- ten curves with shared tables on a product of two 19-digit primes (124 bits)
  let hard2 := nextPrime (AzNat.pow (AzNat.ofNat 10) 18 * AzNat.ofNat 3 + 1) *
    nextPrime (AzNat.pow (AzNat.ofNat 10) 18 * AzNat.ofNat 7 + 1)
  for (B₁, _) in AzNat.ECM.levels.take 4 do
    let (g, t) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast hard2 10 B₁ (100 * B₁) 500
    let (g1, t1) ← timeNsIter 1 fun _ => AzNat.ECM.ecmFast hard2 10 B₁ B₁ 500
    IO.println s!"   ten curves in two words, B1 = {B₁}: {ms t}ms ({g.isSome}); first stage \
      alone {ms t1}ms ({g1.isSome})"
  -- the cost of the methods when they find nothing, at three sizes
  let m101 := AzNat.pow (AzNat.ofNat 2) 101 - 1
  let hard := big * (AzNat.pow (AzNat.ofNat 10) 50 + AzNat.ofNat 447)
  for (name, n) in [("101 bits", m101), ("217 bits", AzNat.ofNat 1270305450585217 * big),
      ("333 bits", hard)] do
    let (g, t) ← timeNsIter 1 fun _ => AzNat.PM1.pMinusOne n 2 AzNat.pm1B₁ AzNat.pm1B₂
    let (g1, t1) ← timeNsIter 1 fun _ => AzNat.PM1.pMinusOne n 2 AzNat.pm1B₁ AzNat.pm1B₁
    let (h, u) ← timeNsIter 1 fun _ => AzNat.PM1.pPlusOne n 4 AzNat.pm1B₁ AzNat.pm1B₂
    let (h1, u1) ← timeNsIter 1 fun _ => AzNat.PM1.pPlusOne n 4 AzNat.pm1B₁ AzNat.pm1B₁
    let (r, v) ← timeNsIter 1 fun _ => AzNat.pollardRho n 1 (1 <<< 17)
    IO.println s!"   {name}: p - 1 {ms t}ms ({g.isSome}; first stage {ms t1}ms, {g1.isSome}), \
      p + 1 {ms u}ms ({h.isSome}; first stage {ms u1}ms, {h1.isSome}), \
      rho 2^17 terms {ms v}ms ({r.isSome})"

end Azurite.Benchmark.Factor
