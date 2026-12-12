/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.RamanujanTau
import Azurite.Benchmark.Common

open Azurite Azurite.Benchmark

/-!
# Ramanujan's tau function: timing

`benchmark ramanujan_tau_series <limit>` times the two series methods for lengths
`100, 300, 1000, …` up to `limit` (default `10^6` when `0`): `ramanujanTauSeries` (Jacobi's
identity: a direct square of the sparse series, then two squarings over `AzInt`) and
`ramanujanTauSeriesEisenstein` (`σ₃`, `σ₅` by a sieve, then three products over `AzNat`). The two
run alternately, three times each, and the median is printed; the results are compared. Then
`ramanujanTau` for a few arguments.
-/

namespace Azurite.Benchmark.RamanujanTau

private def ms (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 1000) % 1000
  s!"{m}.{if f < 100 then "0" else ""}{if f < 10 then "0" else ""}{f}"

/-- Times `f len`; the argument depends on the start time and the result is used before the
stop time, so the call is neither hoisted nor deferred. -/
@[noinline] def timeSeries (f : Nat → AzPolynomial AzInt) (len : Nat) :
    IO (AzPolynomial AzInt × UInt64) := do
  let t0 ← monoNanos
  let r := f (if t0 == 0 then len + 1 else len)
  if r.coeffs.size == 123456789 then IO.eprintln ""
  let t1 ← monoNanos
  return (r, t1 - t0)

@[noinline] def timeTau (n : Nat) : IO (AzInt × UInt64) := do
  let t0 ← monoNanos
  let r := AzNat.ramanujanTau (AzNat.ofNat (if t0 == 0 then n + 1 else n))
  if r == 123456789 then IO.eprintln ""
  let t1 ← monoNanos
  return (r, t1 - t0)

private def median3 (a b c : UInt64) : UInt64 := max (min a b) (min (max a b) c)

/-- Where the time of `ramanujanTauSeries len` goes. -/
def parts (len : Nat) : IO Unit := do
  let L := len - 1
  let K := Nat.sqrt (2 * L) + 1
  let t0 ← monoNanos
  let a := AzNat.jacobiSquare (if t0 == 0 then L + 1 else L) K
  if a.size == 123456789 then IO.eprintln ""
  let t1 ← monoNanos
  let p2 := AzPolynomial.normalize a
  if p2.coeffs.size == 123456789 then IO.eprintln ""
  let t2 ← monoNanos
  let q := AzPolynomial.mulKroneckerBitsInt p2 p2
  if q.coeffs.size == 123456789 then IO.eprintln ""
  let t3 ← monoNanos
  let p4 := AzPolynomial.truncate (L - 1) q
  if p4.coeffs.size == 123456789 then IO.eprintln ""
  let t4 ← monoNanos
  let p8 := AzPolynomial.mulKroneckerBitsInt p4 p4
  if p8.coeffs.size == 123456789 then IO.eprintln ""
  let t5 ← monoNanos
  let r := Array.ofFn fun i : Fin len => if i.1 = 0 then (0 : AzInt) else p8.coeff (i.1 - 1)
  if r.size == 123456789 then IO.eprintln ""
  let t6 ← monoNanos
  let limbs := (p4.coeffs.map (·.abs)).foldl (fun m c => max m c.size) 0
  IO.println s!"len {len}: K {K}, direct square {ms (t1 - t0)}ms, normalize {ms (t2 - t1)}ms, \
    first squaring {ms (t3 - t2)}ms, truncate {ms (t4 - t3)}ms, second squaring \
    {ms (t5 - t4)}ms, read out {ms (t6 - t5)}ms; largest J⁴ coefficient {limbs} bits"

def run (limit : Nat) : IO Unit := do
  if limit ≥ 1000000000 then
    parts (limit - 1000000000)
    return
  let top := if limit = 0 then 1000000 else limit
  for len in [100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000] do
    if len > top then break
    let mut tj : Array UInt64 := #[]
    let mut te : Array UInt64 := #[]
    let mut same := true
    for r in [0, 1, 2] do
      let (a, t1) ← timeSeries AzNat.ramanujanTauSeries (len + r - r)
      let (b, t2) ← timeSeries AzNat.ramanujanTauSeriesEisenstein (len + r - r)
      tj := tj.push t1
      te := te.push t2
      same := same && a == b
    let mj := median3 tj[0]! tj[1]! tj[2]!
    let me := median3 te[0]! te[1]! te[2]!
    IO.println s!"len {len}: Jacobi {ms mj}ms, Eisenstein {ms me}ms, \
      ratio {(me.toFloat / mj.toFloat)} (same: {same})"
  for n in [997, 9973, 99991, 1000000, 1014811620352] do
    let (v, t) ← timeTau n
    IO.println s!"ramanujanTau {n}: {ms t}ms ({(ToString.toString v).length} chars)"

end Azurite.Benchmark.RamanujanTau
