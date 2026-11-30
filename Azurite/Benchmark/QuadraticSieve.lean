/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.MillerRabin
import Azurite.AzNat.Factor.QuadraticSieve
import Azurite.Benchmark.Common

open Azurite Azurite.Benchmark

/-!
# The quadratic sieve: timing

`benchmark qs_sieve <limit>`: the sieve kernel alone — clearing the array, sieving one
polynomial with the odd primes up to `B` at two classes each, and scanning — for intervals
and factor bases of the sizes of Silverman's table, `limit` polynomials each (default 200).
Reports the time per polynomial and per byte updated.  `benchmark qs_sieve (1000 + d)`
instead runs the whole method on products of two primes up to `d` digits; `2000 + d`,
`3000 + d` and `4000 + d` vary the parameters and time the matrix step, `5000 + d` shows
where the time of a polynomial goes, `8000 + d` compares one `A` at a time with several
in tasks, `9000 + d` one large prime with two, and `10000 + d` the time of a candidate
by its parts.
-/

namespace Azurite.Benchmark.QuadraticSieve

private def us (ns : UInt64) : String :=
  let m := ns / 1000
  let f := (ns / 10) % 100
  s!"{m}.{if f < 10 then "0" else ""}{f}"

private def msF (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 1000) % 1000
  s!"{m}.{if f < 100 then "0" else ""}{if f < 10 then "0" else ""}{f}"

/-- The first probable prime from `m` on. -/
def nextPrp (m : AzNat) : AzNat := Id.run do
  let mut c := if m.isOdd then m else m + 1
  for _ in [0:100000] do
    if AzNat.millerRabinBase c (AzNat.ofNat 2) && AzNat.millerRabinBase c (AzNat.ofNat 3) then
      return c
    c := c + AzNat.ofNat 2
  return c

/-- `benchmark qs_sieve (1000 + d)`: the whole sieve on products of two primes of equal
length, of 24, 30, …, up to `d` digits, as `qs` runs it (several `A` at a time from
`parDigits` digits on): time, polynomials, candidates, relations. -/
def runFull (maxDigits : Nat) : IO Unit := do
  for d in [24, 30, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80] do
    if d > maxDigits then break
    let h := d / 2
    let n := nextPrp (AzNat.pow (AzNat.ofNat 10) (h - 1) * AzNat.ofNat 3 + 1) *
      nextPrp (AzNat.pow (AzNat.ofNat 10) (d - h - 1) * AzNat.ofNat 7 + 1)
    let P := AzNat.QS.paramsFor d
    let batch := if d ≥ AzNat.QS.parDigits then AzNat.QS.parBatch else 0
    let (r, t) ← timeNsIter 1 fun _ => AzNat.QS.qsWith n P 10000000 batch
    IO.println s!"{d} digits ({n.size} bits), factor base {P.fbSize}, M = {P.M}: {msF t}ms, \
      {r.2.1} polynomials, {r.2.2.1} candidates, {r.2.2.2} relations; found {r.1.isSome}"

/-- The product of two primes of `d` digits in all used by the benchmarks. -/
def sample (d : Nat) : AzNat :=
  let h := d / 2
  nextPrp (AzNat.pow (AzNat.ofNat 10) (h - 1) * AzNat.ofNat 3 + 1) *
    nextPrp (AzNat.pow (AzNat.ofNat 10) (d - h - 1) * AzNat.ofNat 7 + 1)

def timeRun (label : String) (n : AzNat) (P : AzNat.QS.Params) : IO Unit := do
  let batch := if n.size ≥ 118 then AzNat.QS.parBatch else 0
  let (r, t) ← timeNsIter 1 fun _ => AzNat.QS.qsWith n P 10000000 batch
  IO.println s!"   {label}: {msF t}ms, {r.2.1} polynomials, {r.2.2.1} candidates, \
    {r.2.2.2} relations, found {r.1.isSome}"

/-- `benchmark qs_sieve (2000 + d)`: the whole run for a product of two primes of `d` digits
in all, for several bounds of the large prime, several bounds of the primes left out of the
sieve and several slacks (each varied alone from the defaults). -/
def tune (d : Nat) : IO Unit := do
  let n := sample d
  let P := AzNat.QS.paramsFor d
  IO.println s!"{d} digits, factor base {P.fbSize}, M = {P.M}"
  for lp in [1, 10, 30, 100, 300, 1000000] do
    timeRun s!"large prime < {lp} pmax" n { P with lpMult := lp }
  for sk in [0, 20, 40, 80, 160] do
    timeRun s!"primes below {sk} left out" n { P with skip := sk }
  for sl in [2, 4, 6, 8, 10] do
    timeRun s!"slack {sl}" n { P with slack := sl }

/-- `benchmark qs_sieve (4000 + d)`: the relations and the matrix step, timed apart. -/
def matrix (d : Nat) : IO Unit := do
  let n := sample d
  let P := AzNat.QS.paramsFor d
  let batch := if d ≥ AzNat.QS.parDigits then AzNat.QS.parBatch else 0
  let (c, t) ← timeNsIter 1 fun _ =>
    if batch = 0 then AzNat.QS.collect n P 10000000 12
    else AzNat.QS.collectPar n P 10000000 12 batch
  match c with
  | .inl _ => IO.println "a prime of the factor base divides n"
  | .inr (fb, st) =>
    let (g, u) ← timeNsIter 1 fun _ => AzNat.QS.solve fb n st.rels
    let cols := fb.size + 2
    let (deps, v) ← timeNsIter 1 fun _ =>
      (AzNat.QS.dependencies (st.rels.map (AzNat.QS.parityRow cols)) cols).size
    let left := (AzNat.QS.withoutSingletons cols (st.rels.map AzNat.QS.oddColumns)).size
    IO.println s!"{d} digits, factor base {fb.size}, M = {P.M}: relations {msF t}ms \
      ({st.polys} polynomials, {st.tried} candidates, {st.rels.size} relations, \
      {st.parent.size} partial relations kept); matrix and square roots {msF u}ms \
      (found {g.isSome}; {left} relations left without singletons); elimination of the \
      whole matrix {msF v}ms ({deps} dependencies)"

/-- `benchmark qs_sieve (3000 + d)`: the whole run for several sizes of the factor base and
of the interval around those of `paramsFor`. -/
def tuneSize (d : Nat) : IO Unit := do
  let n := sample d
  let P := AzNat.QS.paramsFor d
  IO.println s!"{d} digits"
  for f in [P.fbSize / 2, P.fbSize * 3 / 4, P.fbSize, P.fbSize * 3 / 2] do
    for m in [P.M / 2, P.M, P.M * 2, P.M * 4] do
      timeRun s!"factor base {f}, M = {m}" n { P with fbSize := f, M := m }
      (← IO.getStdout).flush

/-- `benchmark qs_sieve (5000 + d)`: where the time of a polynomial goes, for a product of
two primes of `d` digits in all and the parameters `P`: `polys` polynomials, with the parts
timed apart: the data of an `A` and its first positions; clearing, moving the positions and
sieving; the relations from the sieved array, and of that, measured again on their own, the
scan and the factoring of the candidates. -/
def profile (d polys : Nat) (P : AzNat.QS.Params) (label : String := "") : IO Unit := do
  let n := sample d
  let S := AzNat.QS.setup n P
  let fb := S.fb
  let len := 2 * S.M + 1
  let z := AzNat.QS.filled len (128 - S.threshold)
  let mut a := AzNat.QS.zeros len
  let mut st : AzNat.QS.State := {}
  let mut seed := 0
  let mut done := 0
  let mut tA : UInt64 := 0
  let mut tSieve : UInt64 := 0
  let mut tScan : UInt64 := 0
  let mut tTry : UInt64 := 0
  let mut tHarvest : UInt64 := 0
  for _ in [0:polys] do
    if done ≥ polys then break
    let aIdx := AzNat.QS.chooseA fb S.plan seed
    seed := seed + 1
    let (init, t) ← timeNsIter 1 fun _ =>
      (AzNat.QS.makeA fb aIdx).map fun D =>
        let b := D.Bs.foldl (· + ·) (0 : AzNat)
        (D, b, AzNat.QS.firstPositions fb D b S.M)
    tA := tA + t
    match init with
    | none => continue
    | some (D, b₀, p₁, p₂) =>
      let mut bNeg := false
      let mut b := b₀
      let mut s₁ := p₁
      let mut s₂ := p₂
      for i in [0:2 ^ (D.Bs.size - 1)] do
        if done ≥ polys then break
        let old := a
        a := ByteArray.empty
        if i > 0 then
          let (l, plus) := AzNat.QS.grayStep i
          let r := AzNat.QS.addSigned bNeg b (!plus) (AzNat.ofNat 2 * D.Bs[l]!)
          bNeg := r.1
          b := r.2
          let δ := D.deltas[l]!
          let o₁ := s₁
          let o₂ := s₂
          s₁ := #[]
          s₂ := #[]
          let (q, t) ← timeNsIter 1 fun _ => AzNat.QS.nextPositions S.ps δ plus o₁ o₂
          tSieve := tSieve + t
          s₁ := q.1
          s₂ := q.2
        let c₁ := s₁
        let c₂ := s₂
        let (r, t) ← timeNsIter 1 fun _ =>
          AzNat.QS.sievePoly S.ps c₁ c₂ S.logs (AzNat.QS.clear z old) S.first
        tSieve := tSieve + t
        a := r
        let cur := a
        let (c, t) ← timeNsIter 1 fun _ => AzNat.QS.scanHigh cur
        tScan := tScan + t
        let P₁ := AzNat.QS.polyOf S.kn D.A bNeg b
        let (_, t) ← timeNsIter 1 fun _ =>
          c.foldl (fun acc i => acc + (AzNat.QS.tryCandidate S.ps c₁ c₂ P₁ S.M i).1.size) 0
        tTry := tTry + t
        let st₁ := st
        st := {}
        let (r, t) ← timeNsIter 1 fun _ =>
          AzNat.QS.harvest n fb S.ps S.M S.lpBound P₁ c₁ c₂ st₁ cur
        tHarvest := tHarvest + t
        st := r
        done := done + 1
  let per (t : UInt64) : String := us (t / done.toUInt64)
  IO.println s!"{d} digits{label}, factor base {fb.size}, M = {S.M}, {done} polynomials \
    (us per polynomial): data of A {per tA}; positions and sieve {per tSieve}; relations \
    {per tHarvest} (scan {per tScan}, factoring candidates {per tTry}); in all \
    {per (tA + tSieve + tHarvest)}.  {st.rels.size} relations, {st.parent.size} partial \
    relations kept, {st.tried} candidates"
  (← IO.getStdout).flush

/-- `benchmark qs_sieve (8000 + d)`: the whole sieve on products of two primes of 24, 30, …,
up to `d` digits, one `A` at a time (below 68 digits) and with 8, 12 and 16 values of `A` at
a time in tasks. -/
def parallel (maxDigits : Nat) : IO Unit := do
  for d in [24, 30, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80] do
    if d > maxDigits then break
    let n := sample d
    let P := AzNat.QS.paramsFor d
    let mut out := s!"{d} digits:"
    for batch in (if d ≥ 68 then [8, 12, 16] else [0, 8, 12, 16]) do
      let (r, t) ← timeNsIter 1 fun _ => AzNat.QS.qsWith n P 10000000 batch
      out := out ++ s!"  batch {batch}: {msF t}ms ({r.2.1} polynomials\
        {if r.1.isSome then "" else ", NOT FOUND"})"
    IO.println out
    (← IO.getStdout).flush

/-- `benchmark qs_sieve (9000 + d)`: the whole sieve (as `qs` runs it) on a product of two
primes of `d` digits in all with one large prime and with two, for several bounds of their
product (`lp2Bits`). -/
def twoLargePrimes (d : Nat) : IO Unit := do
  let n := sample d
  let P := AzNat.QS.paramsFor d
  let batch := if d ≥ AzNat.QS.parDigits then AzNat.QS.parBatch else 0
  IO.println s!"{d} digits, factor base {P.fbSize}, M = {P.M}"
  for bits in [0, 6, 9, 12, 15, 18, 21] do
    let (r, t) ← timeNsIter 1 fun _ => AzNat.QS.qsWith n { P with lp2Bits := bits } 10000000 batch
    IO.println s!"   lp2Bits {bits}: {msF t}ms, {r.2.1} polynomials, {r.2.2.1} candidates, \
      {r.2.2.2} relations, found {r.1.isSome}"
    (← IO.getStdout).flush

/-- `benchmark qs_sieve (10000 + d)`: where the time of a candidate goes, for a product of
two primes of `d` digits in all: `polys` polynomials are sieved (one thread), and for their
candidates the parts of `polyFound` are timed apart: the value of the polynomial, the primes
that hit (`hitsGo`), the whole of `tryCandidate` (the divisions are the rest), the cofactor
(`splitCofactor`) and, for the candidates kept, `polyH` and `Rel.check`. -/
def profileCandidates (d polys : Nat) (P : AzNat.QS.Params) : IO Unit := do
  let n := sample d
  let S := AzNat.QS.setup n P
  let fb := S.fb
  let len := 2 * S.M + 1
  let z := AzNat.QS.filled len (128 - S.threshold)
  let pmax := S.ps.back!
  let mut a := AzNat.QS.zeros len
  let mut seed := 0
  let mut done := 0
  let mut cands := 0
  let mut hits := 0
  let mut kept := 0
  let mut full := 0
  let mut tSieve : UInt64 := 0
  let mut tScan : UInt64 := 0
  let mut tValue : UInt64 := 0
  let mut tHits : UInt64 := 0
  let mut tTry : UInt64 := 0
  let mut tSplit : UInt64 := 0
  let mut tH : UInt64 := 0
  let mut tCheck : UInt64 := 0
  let divs := [1, 2, 3, 4, 6, 8]
  let mut tRe : Array UInt64 := Array.replicate divs.length 0
  let mut wrong := 0
  for _ in [0:polys] do
    if done ≥ polys then break
    let aIdx := AzNat.QS.chooseA fb S.plan seed
    seed := seed + 1
    match AzNat.QS.makeA fb aIdx with
    | none => continue
    | some D =>
      let mut bNeg := false
      let mut b := D.Bs.foldl (· + ·) (0 : AzNat)
      let (p₁, p₂) := AzNat.QS.firstPositions fb D b S.M
      let mut s₁ := p₁
      let mut s₂ := p₂
      for i in [0:2 ^ (D.Bs.size - 1)] do
        if done ≥ polys then break
        let old := a
        a := ByteArray.empty
        if i > 0 then
          let (l, plus) := AzNat.QS.grayStep i
          let r := AzNat.QS.addSigned bNeg b (!plus) (AzNat.ofNat 2 * D.Bs[l]!)
          bNeg := r.1
          b := r.2
          let q := AzNat.QS.nextPositions S.ps D.deltas[l]! plus s₁ s₂
          s₁ := q.1
          s₂ := q.2
        let c₁ := s₁
        let c₂ := s₂
        let (r, t) ← timeNsIter 1 fun _ =>
          AzNat.QS.sievePoly S.ps c₁ c₂ S.logs (AzNat.QS.clear z old) S.first
        tSieve := tSieve + t
        a := r
        let cur := a
        let (c, t) ← timeNsIter 1 fun _ => AzNat.QS.scanHigh cur
        tScan := tScan + t
        let Q := AzNat.QS.polyOf S.kn D.A bNeg b
        let (_, t) ← timeNsIter 1 fun _ =>
          c.foldl (fun acc i => acc + (AzNat.QS.polyValue Q S.M i).2.size) 0
        tValue := tValue + t
        let (h, t) ← timeNsIter 1 fun _ =>
          c.foldl (fun acc i => acc + (AzNat.QS.hitsGo S.ps c₁ c₂ i S.ps.size 0 #[]).size) 0
        tHits := tHits + t
        hits := hits + h
        let ref := AzNat.QS.candHits S.ps c₁ c₂ cur c 0
        for q in divs, k in [0:divs.length] do
          let (m, t) ← timeNsIter 1 fun _ => AzNat.QS.candHits S.ps c₁ c₂ cur c q
          tRe := tRe.modify k (· + t)
          if m != ref then wrong := wrong + 1
        let (tried, t) ← timeNsIter 1 fun _ =>
          c.map fun i => (i, AzNat.QS.tryCandidate S.ps c₁ c₂ Q S.M i)
        tTry := tTry + t
        let (split, t) ← timeNsIter 1 fun _ =>
          tried.map fun (i, exps, cof) =>
            (i, exps, cof, AzNat.QS.splitCofactor pmax S.lpBound S.lp2Bound cof)
        tSplit := tSplit + t
        let good := split.filter fun (_, _, _, r) => r.isSome
        let (hs, t) ← timeNsIter 1 fun _ =>
          good.map fun (i, exps, cof, r) => (AzNat.QS.polyH Q n S.M i, exps, cof, r)
        tH := tH + t
        let (ok, t) ← timeNsIter 1 fun _ =>
          hs.foldl (fun acc (h, exps, cof, _) =>
            if ({ h, exps } : AzNat.QS.Rel).check fb n cof then acc + 1 else acc) 0
        tCheck := tCheck + t
        cands := cands + c.size
        kept := kept + ok
        full := full + (good.filter fun (_, _, _, r) => r == some (1, 1)).size
        done := done + 1
  let perC (t : UInt64) : String := us (t / (max cands 1).toUInt64)
  let per (t : UInt64) : String := us (t / (max done 1).toUInt64)
  IO.println s!"{d} digits, lp2Bits {P.lp2Bits}, factor base {fb.size}, M = {S.M}, {done} \
    polynomials, {cands} candidates ({hits / max cands 1} primes hit per candidate), \
    {kept} kept ({full} full)"
  IO.println s!"   us per polynomial: sieve {per tSieve}, scan {per tScan}, candidates \
    {per (tValue + tHits + tTry + tSplit + tH + tCheck - tValue - tHits)}"
  IO.println s!"   us per candidate: tryCandidate {perC tTry} (of it: value {perC tValue}, \
    hits {perC tHits}, divisions {perC (tTry - tValue - tHits)}); cofactor {perC tSplit}; \
    H {perC tH}; check {perC tCheck}"
  let mut line := s!"   hits, us per polynomial: all by division {per tHits}; sieved again"
  for dv in divs, t in tRe do
    line := line ++ s!", reQ {dv}: {per t}"
  IO.println (line ++ s!"; {wrong} differences")
  (← IO.getStdout).flush

def run (limit : Nat) : IO Unit := do
  if limit ≥ 10000 then
    let d := limit - 10000
    let P := AzNat.QS.paramsFor d
    let polys := if d ≥ 72 then 20000 else 5000
    for bits in [0, 15] do
      profileCandidates d polys { P with lp2Bits := bits }
    return
  if limit ≥ 9000 then
    twoLargePrimes (limit - 9000)
    return
  if limit ≥ 8000 then
    parallel (limit - 8000)
    return
  if limit ≥ 7000 then
    -- `7000 + d`: the same for several bounds of the primes left out and several slacks
    let d := limit - 7000
    let P := AzNat.QS.paramsFor d
    for sk in [30, 60, 120, 250] do
      for sl in [3, 5, 7, 9] do
        profile d 3000 { P with skip := sk, slack := sl } s!", skip {sk}, slack {sl}"
    return
  if limit ≥ 6000 then
    -- `6000 + d`: the same for several lengths of the interval, over the same total length
    let d := limit - 6000
    let P := AzNat.QS.paramsFor d
    for (num, den) in [(1, 8), (1, 4), (3, 8), (1, 2), (3, 4), (1, 1), (3, 2)] do
      profile d (6000 * den / num) { P with M := P.M * num / den }
    return
  if limit ≥ 5000 then
    let d := limit - 5000
    profile d 3000 (AzNat.QS.paramsFor d)
    return
  if limit ≥ 4000 then
    matrix (limit - 4000)
    return
  if limit ≥ 3000 then
    tuneSize (limit - 3000)
    return
  if limit ≥ 2000 then
    tune (limit - 2000)
    return
  if limit ≥ 1000 then
    runFull (limit - 1000)
    return
  let polys := if limit = 0 then 200 else limit
  for (len, B) in [(10001, 1500), (50001, 6000), (100001, 15000), (200001, 30000),
      (700001, 60000), (1000001, 100000)] do
    let ps := ((AzNat.primesUpTo B).toList.drop 1).toArray
    let logs : ByteArray := ⟨ps.map fun p => (Nat.log2 p).toUInt8⟩
    let updates := ps.foldl (fun s p => s + 2 * (len / p + 1)) 0
    let z := AzNat.QS.zeros len
    let (found, t) ← timeNsIter 1 fun _ => Id.run do
      let mut a := AzNat.QS.zeros len
      let mut total := 0
      for j in [0:polys] do
        a := AzNat.QS.clear z a
        let r₁ := ps.map fun p => (j * 7919 + 13) % p
        let r₂ := ps.map fun p => (j * 104729 + 5) % p
        a := AzNat.QS.sievePoly ps r₁ r₂ logs a
        total := total + (AzNat.QS.scan a 40).size
      return total
    let (_, tc) ← timeNsIter 1 fun _ => Id.run do
      let mut a := AzNat.QS.zeros len
      let mut total := 0
      for _ in [0:polys] do
        a := AzNat.QS.clear z a
        total := total + (AzNat.QS.scan a 40).size
      return total
    IO.println s!"interval {len}, {ps.size} primes up to {B}: {us (t / polys.toUInt64)} us per \
      polynomial, of which clearing and scanning {us (tc / polys.toUInt64)} us; \
      {updates} byte updates each, {((t - tc).toNat * 100 / (polys * updates))} hundredths of \
      a ns per update ({found} candidates in all)"

end Azurite.Benchmark.QuadraticSieve
