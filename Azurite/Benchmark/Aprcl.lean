/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.APRCL.Select
import Azurite.Texts.CohenLenstra.Impl_7
import Azurite.Benchmark.Common

open Azurite Azurite.APRCL Azurite.Benchmark

/-!
# APR-CL timing

`benchmark aprcl <limit> "digits:D"` finds the first `limit` primes above `10^D`
(composites are rejected almost instantly by the Lucas–Lehmer stage) and, for each,
times the generator (`generateSel`), the checker (`aprclCheck`), and the checker's
stages separately: the Lucas–Lehmer stage, the per-`q` Jacobi checks (with the
number of `(p, q)` tests), the odd-prime checks and the final trial division.
`"paper:180"` / `"paper:247"` run the 1987 paper's Table-4 examples instead.
Times in milliseconds.
-/

namespace Azurite.Benchmark.Aprcl

def ms (ns : UInt64) : String :=
  let m := ns / 1000000
  let f := (ns / 10000) % 100
  s!"{m}.{if f < 10 then "0" else ""}{f}"

def timeOnce {α : Type} (f : Unit → α) : IO (α × UInt64) := timeNsIter 1 f

/-- Profile one number: generator, checker, and the stages. -/
def profile (n : AzNat) (detail : Bool := false) (B : ℕ := 0) : IO Unit := do
  if h : 1 < n.toNat then
    haveI : Fact (1 < n.toNat) := ⟨h⟩
    profileAux n detail B
  else IO.println "n ≤ 1"
where
 profileAux (n : AzNat) (detail : Bool) (B : ℕ) [Fact (1 < n.toNat)] : IO Unit := do
  let digits := (toString n.toNat).length
  let (cert, tGen) ← timeOnce fun _ => generateSel n B
  let (res, tCheck) ← timeOnce fun _ => aprclCheck n cert
  -- stages
  let (llRes, tLL) ← timeOnce fun _ => llStage n cert.ll
  let F := liftedS1 cert.ll cert.t'
  let (qRes, tQ) ← timeOnce fun _ => qStage n F cert.t' cert.qs
  let nTests := (cert.qs.map fun d => (d.q - 1).primeFactorsList.length).sum
  let llPrimes := cert.ll.minus.map (·.1) ++ cert.ll.plus.map (·.1)
  let hs := match qRes with | .pass hs => hs | _ => []
  let (_, tP) ← timeOnce fun _ =>
    Outcome.all (cert.t'.primeFactorsList.map (pCheck n llPrimes hs cert.aux))
  let s := F * AzNat.ofNat (s2Of cert.qs)
  let (_, tFD) ← timeOnce fun _ => finalDiv n s cert.t' 1
  let llOk := match llRes with | .pass _ => "pass" | .fail => "fail" | .composite => "composite"
  IO.println s!"n≈10^{digits - 1} ({digits} digits): result={repr res}  gen={ms tGen}ms  check={ms tCheck}ms"
  IO.println s!"   LL stage={ms tLL}ms ({llOk}, F has {F.toNat.log2 + 1} bits)  t'={cert.t'}  qs={cert.qs.map (·.q)}  (p,q)-tests={nTests}  jacobi={ms tQ}ms  pChecks={ms tP}ms  finalDiv={ms tFD}ms"
  if detail then
    for d in cert.qs do
      let f := CL.indexTableOf (CL.indexTableArr d.q d.g)
      let (_, tIdx) ← timeOnce fun _ => CL.checkIndexTable d.q d.g f
      for p in (d.q - 1).primeFactorsList do
        let k := padicValNat p (d.q - 1)
        let (_, tTab) ← timeOnce fun _ => AzPolyMod.coeffT (CL.jacobiSumT n p k d.q f 1 1) 0
        let J := CL.jacobiSumT n p k d.q f 1 1
        let (_, tPow) ← timeOnce fun _ => AzPolyMod.coeffT (AzPolyMod.cycPow n p k J (uQuot n (p ^ k))) 0
        let (r, tJ) ← timeOnce fun _ => jTest n p k d.q f
        IO.println s!"      q={d.q} p={p} k={k}: indexTable check={ms tIdx}ms  one table={ms tTab}ms  one u-power={ms tPow}ms  jTest={ms tJ}ms  h={repr r}"

/-- The first `k` primes above `m` (odd candidates, certified by `aprclTestSel`). -/
partial def nextPrimes (m : AzNat) (k : ℕ) (acc : List AzNat := []) : List AzNat :=
  if k = 0 then acc.reverse
  else
    let c := if m.isOdd then m else m + 1
    if aprclTestSel c = some true then nextPrimes (c + AzNat.ofNat 2) (k - 1) (c :: acc)
    else nextPrimes (c + AzNat.ofNat 2) k acc

/-- Primitive costs at the size of `n`: `AzNat` mul, mod, `AzZMod` mul, and the `CycT`
multiplication/squaring at `p^k`. -/
def prims (n : AzNat) (p k : ℕ) : IO Unit := do
  if h : 1 < n.toNat then
    haveI : Fact (1 < n.toNat) := ⟨h⟩
    primsAux n p k
  else pure ()
where
 primsAux (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] : IO Unit := do
    let iters := 2000
    let b : AzZMod n := AzZMod.ofAzNat n (n / AzNat.ofNat 7)
    -- distinct operands per iteration, so nothing is shared across the loop
    let as : List (AzZMod n) := (List.range iters).map fun i => AzZMod.ofAzNat n (n / AzNat.ofNat 3 + AzNat.ofNat i)
    let asN : List AzNat := as.map (·.val)
    let prods : List AzNat := asN.map fun x => x * b.val
    let (rMul, tMul) ← timeOnce fun _ => (asN.foldl (fun acc x => acc + x * b.val) 0).size
    let (rMod, tMod) ← timeOnce fun _ => (prods.foldl (fun acc x => acc + x % n) 0).size
    let (rZ, tZ) ← timeOnce fun _ => (as.foldl (fun acc x => acc + x * b) 0).val.size
    let (rS, tS) ← timeOnce fun _ => (as.foldl (fun acc x => acc + x * x) 0).val.size
    let (rA, tA) ← timeOnce fun _ => (as.foldl (fun acc x => acc + (x + b)) 0).val.size
    let per (t : UInt64) := t / iters.toUInt64
    IO.println s!"{n.toNat.log2 + 1}-bit n ({rMul + rMod + rZ + rS + rA - rMul - rMod - rZ - rS - rA}): AzNat mul={per tMul}ns  mod={per tMod}ns  AzZMod mul={per tZ}ns  AzZMod x*x={per tS}ns  add={per tA}ns"
    let f := CL.indexTableOf (CL.indexTableArr 53 2)
    let J : AzPolyMod.CycT n p k := CL.jacobiSumT n p k 53 f 1 1
    -- full-size operands: a large power of `J + 2` has coefficients of the size of `n`
    let J2 := AzPolyMod.cycPow n p k (J + 2) (n / AzNat.ofNat 7)
    let xs : List (AzPolyMod.CycT n p k) := (List.range 100).map fun i => J2 + (i : AzPolyMod.CycT n p k)
    let J := J2 + 1
    let (rR, tRaw) ← timeOnce fun _ => (xs.foldl (fun acc x => acc + (x.val * J.val).coeffs.size) 0)
    IO.println s!"   raw AzPolynomial product (no Φ-reduction) ={tRaw / 100 / 1000}µs ({rR - rR})"
    let (rC, tC) ← timeOnce fun _ => (xs.foldl (fun acc x => acc + AzPolyMod.cycMul n p k x J) 0).val.coeffs.size
    IO.println s!"   cycMul (additive Φ-reduction) ={tC / 100 / 1000}µs ({rC - rC})"
    let (rP, tPM) ← timeOnce fun _ => (xs.foldl (fun acc x => acc + x * J) 0).val.coeffs.size
    let (rQ, tPS) ← timeOnce fun _ => (xs.foldl (fun acc x => acc + x * x) 0).val.coeffs.size
    IO.println s!"CycT p^k={p}^{k} (degree {(p - 1) * p ^ (k - 1)}, {rP + rQ - rP - rQ}): mul={tPM / 100 / 1000}µs  x*x={tPS / 100 / 1000}µs"

/-- The `Finset` version of `squareNat` (`coeffSq` on the antidiagonal). -/
def squareNatFinset (P : AzPolynomial AzNat) : AzPolynomial AzNat :=
  AzPolynomial.normalize
    (Array.ofFn fun d : Fin (2 * P.coeffs.size - 1) => AzPolyMod.coeffSq P.coeff d)

/-- The coefficient reduction of the first `cycMul` (one `%` per product coefficient). -/
def reduceCoeffsOld (n : AzNat) [Fact (1 < n.toNat)] (P : AzPolynomial AzNat) :
    AzPolynomial (AzZMod n) :=
  AzPolynomial.normalize (Array.ofFn fun i : Fin P.coeffs.size => AzZMod.ofAzNat n (P.coeff i))

/-- The first `cycMul`: every product coefficient reduced, then the `Finset` sums of
`reduceCyc`. -/
def cycMulOld (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (a b : AzPolyMod.CycT n p k) :
    AzPolyMod.CycT n p k :=
  AzPolyMod.reduceCyc n p k
    (reduceCoeffsOld n (AzPolyMod.liftNat n p k a * AzPolyMod.liftNat n p k b))

/-- The first `cycSquare` (as `cycMulOld`). -/
def cycSquareOld (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (a : AzPolyMod.CycT n p k) :
    AzPolyMod.CycT n p k :=
  AzPolyMod.reduceCyc n p k (reduceCoeffsOld n (squareNatFinset (AzPolyMod.liftNat n p k a)))

/-- The previous finishing step of `reduceCycNat`: the `m` positive and the `P` negative sums
reduced separately (`m + P` reductions). -/
def cycFinishPrev (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (c : AzNat.DivPrecomputed)
    (hc : c = AzNat.DivPrecomputed.make n) (m P : ℕ) (pos : Array AzNat)
    (negR : Array (AzZMod n)) : AzPolyMod.CycT n p k :=
  AzPolyMod.ofCoeffFn m fun i =>
    AzPolyMod.redPre n c hc (pos.getD i 0) - negR.getD (i % P) 0

/-- The previous `reduceCycNat` (`m + P` reductions). -/
def reduceCycNatPrevWith (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (c : AzNat.DivPrecomputed)
    (hc : c = AzNat.DivPrecomputed.make n) (pk m P : ℕ) (Pol : AzPolynomial AzNat) :
    AzPolyMod.CycT n p k :=
  cycFinishPrev n p k c hc m P
    (AzPolyMod.foldAdd Pol.coeff (fun j => decide (j % pk < m)) (fun j => j % pk)
      Pol.coeffs.size (Array.replicate m 0))
    ((AzPolyMod.foldAdd Pol.coeff (fun j => decide (m ≤ j % pk)) (fun j => j % pk % P)
      Pol.coeffs.size (Array.replicate P 0)).map (AzPolyMod.redPre n c hc))

def reduceCycNatPrev (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (Pol : AzPolynomial AzNat) :
    AzPolyMod.CycT n p k :=
  reduceCycNatPrevWith n p k (AzNat.DivPrecomputed.make n) rfl (p ^ k) ((p - 1) * p ^ (k - 1))
    (p ^ (k - 1)) Pol

def cycMulPrev (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (a b : AzPolyMod.CycT n p k) :
    AzPolyMod.CycT n p k :=
  reduceCycNatPrev n p k (AzPolyMod.liftNat n p k a * AzPolyMod.liftNat n p k b)

def cycSquarePrev (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (a : AzPolyMod.CycT n p k) :
    AzPolyMod.CycT n p k :=
  reduceCycNatPrev n p k (squareNatFinset (AzPolyMod.liftNat n p k a))

/-- `cycSquare` with the `Finset` `coeffSq`. -/
def cycSquareFinset (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (a : AzPolyMod.CycT n p k) :
    AzPolyMod.CycT n p k :=
  AzPolyMod.reduceCycNat n p k (squareNatFinset (AzPolyMod.liftNat n p k a))

/-- `cycMul` and `cycSquare`, the first versions against the current ones (`reduceCycNat`),
alternated: µs per operation, ratio old / new (mode 1: the `m + P`-reduction version
`cycMulPrev`/`cycSquarePrev` as the old one; mode 2: `cycSquareFinset` as the old squaring, the
current `cycMul` on both sides). -/
def reduceAB (n : AzNat) (p k : ℕ) (mode : ℕ := 0) : IO Unit := do
  if h : 1 < n.toNat then
    have : Fact (1 < n.toNat) := ⟨h⟩
    let f := CL.indexTableOf (CL.indexTableArr 53 2)
    let J : AzPolyMod.CycT n p k := CL.jacobiSumT n p k 53 f 1 1
    let J2 := AzPolyMod.cycPow n p k (J + 2) (n / AzNat.ofNat 7)
    let xs : List (AzPolyMod.CycT n p k) :=
      (List.range 100).map fun i => J2 + (i : AzPolyMod.CycT n p k)
    let ys : List (AzPolyMod.CycT n p k) :=
      (List.range 100).map fun i => J2 + ((i + 1000) : AzPolyMod.CycT n p k)
    let J := J2 + 1
    let mut best : Array UInt64 := #[0, 0, 0, 0]
    for r in [0:6] do
      let zs := if r % 2 = 0 then xs else ys
      let (_, tMo) ← timeOnce fun _ =>
        (zs.foldl (fun acc x => acc + (if mode = 1 then cycMulPrev n p k x J
          else if mode = 2 then AzPolyMod.cycMul n p k x J
          else cycMulOld n p k x J)) 0).val.coeffs.size
      let (_, tMn) ← timeOnce fun _ =>
        (zs.foldl (fun acc x => acc + AzPolyMod.cycMul n p k x J) 0).val.coeffs.size
      let (_, tSo) ← timeOnce fun _ =>
        (zs.foldl (fun acc x => acc + (if mode = 1 then cycSquarePrev n p k x
          else if mode = 2 then cycSquareFinset n p k x
          else cycSquareOld n p k x)) 0).val.coeffs.size
      let (_, tSn) ← timeOnce fun _ =>
        (zs.foldl (fun acc x => acc + AzPolyMod.cycSquare n p k x) 0).val.coeffs.size
      let ts := #[tMo, tMn, tSo, tSn]
      best := (List.range 4).toArray.map fun i =>
        if r = 0 then ts[i]! else min best[i]! ts[i]!
    let us (t : UInt64) := s!"{t.toNat / 100 / 1000}.{(t.toNat / 100 / 100) % 10}"
    let ratio (a b : UInt64) := s!"{a.toNat * 100 / max b.toNat 1}"
    IO.println s!"{n.toNat.log2 + 1} bits p^k={p}^{k}: mul old={us best[0]!} new={us best[1]!} \
      (old/new %={ratio best[0]! best[1]!})  sq old={us best[2]!} new={us best[3]!} \
      (old/new %={ratio best[2]! best[3]!})"
  else pure ()

/-- The stages of `cycMul`, timed separately (ns per operation, best of 5 rounds, 200 distinct
operands): the two lifts to `AzNat` polynomials, their product, the coefficient reduction modulo
`n`, the `Finset` sums of `reduceCyc` (coefficient array only), the one-pass `reduceCycNat`
(which replaces the reduction and the sums), the cyclotomic polynomial
`Φ_{p^k}` over `ℤ/n` alone, `ofPoly` of the summed array (the `modByMonic` by `Φ`), and the
whole `cycMul`. -/
def cycProfile (n : AzNat) (p k : ℕ) : IO Unit := do
  if h : 1 < n.toNat then
    have : Fact (1 < n.toNat) := ⟨h⟩
    let f := CL.indexTableOf (CL.indexTableArr 53 2)
    let J : AzPolyMod.CycT n p k := CL.jacobiSumT n p k 53 f 1 1
    let J2 := AzPolyMod.cycPow n p k (J + 2) (n / AzNat.ofNat 7)
    let xs : Array (AzPolyMod.CycT n p k) :=
      (Array.range 200).map fun (i : ℕ) => J2 + (i : AzPolyMod.CycT n p k)
    let J := J2 + 1
    let iters := xs.size
    let m := (p - 1) * p ^ (k - 1)
    let P := p ^ (k - 1)
    let lifts := xs.map fun x => AzPolyMod.liftNat n p k x
    let LJ := AzPolyMod.liftNat n p k J
    let prods := lifts.map fun a => a * LJ
    let reds := prods.map fun c => AzPolyMod.reduceCoeffs n c
    let sums (c : AzPolynomial (AzZMod n)) : Array (AzZMod n) :=
      let N := c.coeffs.size
      Array.ofFn fun i : Fin m =>
        (∑ j ∈ (Finset.range N).filter (fun j => j % p ^ k = i), c.coeff j)
          - ∑ j ∈ (Finset.range N).filter
              (fun j => m ≤ j % p ^ k ∧ j % p ^ k % P = i % P), c.coeff j
    let summed := reds.map sums
    let mut best : Array UInt64 := #[]
    for r in [0:5] do
      let (_, tLift) ← timeOnce fun _ => xs.foldl (fun acc x =>
        acc + (AzPolyMod.liftNat n p k x).coeffs.size + (AzPolyMod.liftNat n p k J).coeffs.size) 0
      let (_, tProd) ← timeOnce fun _ =>
        lifts.foldl (fun acc a => acc + (a * LJ).coeffs.size) 0
      let (_, tRed) ← timeOnce fun _ =>
        prods.foldl (fun acc c => acc + (AzPolyMod.reduceCoeffs n c).coeffs.size) 0
      let (_, tSum) ← timeOnce fun _ => reds.foldl (fun acc c => acc + (sums c).size) 0
      let (_, tPhi) ← timeOnce fun _ => xs.foldl (fun acc x =>
        acc + (AzPolynomial.cyclotomicPrimePow (AzZMod n) p (k + x.val.coeffs.size * 0)).coeffs.size) 0
      let (_, tOf) ← timeOnce fun _ => summed.foldl (fun acc a =>
        acc + (AzPolyMod.ofPoly (f := AzPolynomial.cyclotomicPrimePow (AzZMod n) p k)
          (AzPolynomial.normalize a)).val.coeffs.size) 0
      let (_, tNat) ← timeOnce fun _ =>
        prods.foldl (fun acc c => acc + (AzPolyMod.reduceCycNat n p k c).val.coeffs.size) 0
      let (_, tAll) ← timeOnce fun _ =>
        xs.foldl (fun acc x => acc + (AzPolyMod.cycMul n p k x J).val.coeffs.size) 0
      let ts := #[tLift, tProd, tRed, tSum, tPhi, tOf, tNat, tAll]
      best := if r = 0 then ts else (List.range ts.size).toArray.map fun i => min best[i]! ts[i]!
    let per (t : UInt64) := t.toNat / iters
    IO.println s!"{n.toNat.log2 + 1} bits p^k={p}^{k} (m={m}): lifts={per best[0]!} \
      product={per best[1]!} reduceCoeffs={per best[2]!} sums={per best[3]!} \
      Φ={per best[4]!} ofPoly={per best[5]!} reduceCycNat={per best[6]!} | \
      cycMul={per best[7]!} ns"
  else pure ()

def run (limit : Nat) (cfg : Std.HashMap String String) : IO Unit := do
  if cfg.contains "cycprof" then
    for d in [19, 25, 100, 247] do
      let n := AzNat.ofNat (10 ^ d + 1)
      for (p, k) in [(3, 1), (2, 4), (7, 1), (13, 1), (3, 3)] do
        cycProfile n p k
    return
  if cfg.contains "reduce" || cfg.contains "offset" || cfg.contains "sq" then
    for d in [19, 25, 38, 57, 100, 200, 400] do
      let n := AzNat.ofNat (10 ^ d + 1)
      for (p, k) in [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (3, 3)] do
        reduceAB n p k (if cfg.contains "offset" then 1 else if cfg.contains "sq" then 2 else 0)
    return
  if cfg.contains "prims" then
    prims (AzNat.ofNat CL.prime247_2_892) 13 1
    prims (AzNat.ofNat CL.prime247_2_892) 2 4
    prims (AzNat.ofNat CL.prime180_table2) 13 1
    prims (AzNat.ofNat (10 ^ 100 + 267)) 7 1
    return
  match cfg.get? "paper" with
  | some "180" => profile (AzNat.ofNat CL.prime180_table2) (cfg.contains "detail") (configGetNat cfg "B" 0)
  | some "247" => profile (AzNat.ofNat CL.prime247_2_892) (cfg.contains "detail") (configGetNat cfg "B" 0)
  | _ =>
    let d := configGetNat cfg "digits" 30
    let detail := cfg.contains "detail"
    let start := AzNat.ofNat (10 ^ d) + 1
    let (ps, tSearch) ← timeOnce fun _ => nextPrimes start limit
    IO.println s!"-- {limit} prime(s) above 10^{d} found in {ms tSearch}ms (search includes rejected composites)"
    for p in ps do
      profile p detail

end Azurite.Benchmark.Aprcl
