/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.QuadraticSieve.Matrix

@[expose] public section

/-!
# The quadratic sieve

A divisor finder for `AzNat.factor`, for numbers with two large prime factors: the multiple
polynomial quadratic sieve (R. D. Silverman, *The multiple polynomial quadratic sieve*, Math.
Comp. 48 (1987), 329–339, after C. Pomerance and P. L. Montgomery) with self-initializing
polynomials (see "Polynomials" below).  A search: nothing is proven, and what it returns is
checked by the caller.

The method: collect *relations* `H² ≡ ± ∏ pᵢ^eᵢ (mod n)` over a fixed set of small
primes (the factor base), more of them than there are primes; some subset then has every
exponent even in the product, which gives `X² ≡ Y² (mod n)` and, half of the time,
`gcd(X − Y, n)` strictly between `1` and `n`.  The relations come from the values of
quadratic polynomials `Q(x)` with `H² ≡ Q(x)`, found by a sieve; many polynomials with a
short interval each keep the values small.  A value that factors except for one prime below
a bound is kept too, and two with the same prime make a relation.

**The sieve.**  For a polynomial `Q` and a prime `p` of the factor base, `p ∣ Q(x)` exactly
for `x` in two residue classes modulo `p`.  A byte array indexed by `x` receives `⌊log₂ p⌉`
at every position of those classes (`sieveAdd`, `sievePoly`); the positions where the sum
comes close to `log₂ |Q(x)|` are the candidates for a `Q(x)` that factors over the factor
base.  The array starts at `128` less the threshold at every position (`clear` copies a
block of that value), so that the candidates are the positions with the high bit set, found
sixteen positions at a time (`scanHigh`).

**What makes it fast.**  A `UInt64` in an `Array UInt64`, and the state of a `for` loop with
several variables, are heap objects.  The loops that run once per prime or per position are
therefore recursions on machine words or small natural numbers, with unchecked reads and
writes of the byte array where the bound is proven once (`sieveAddGo`, `scanHighGo`), and the
rows of the matrix are arrays of small natural numbers.  From `parDigits` digits on, several
`A` are sieved at the same time, each in a task (`collectPar`): the results are joined in the
order of the `A`, so a run is the same whatever the scheduling.

The parts: `QuadraticSieve/Sieve.lean` (the kernel), `Polynomial.lean` (parameters, factor
base, polynomials), `Relation.lean`, `Matrix.lean`; this file collects the relations and
runs the whole.  The tests are in `Azurite/AzNat/Tests/QuadraticSieve.lean`.
-/

namespace Azurite.AzNat.QS

/-! ### The sieve as a whole -/

/-- `⌊log₂ p⌉`. -/
def logRound (p : Nat) : Nat :=
  let f := Nat.log2 p
  if p * p ≥ 2 ^ (2 * f + 1) then f + 1 else f

/-- The state of the search: the relations, the partial relations as a forest on their large
primes (`parent`: for a large prime, its parent, `1` or a large prime, and the relation with
the two; see `absorb`), the
number of the next `A`, the sets of primes already used for an `A`, and counters
(polynomials, candidates tried). -/
structure State where
  rels : Array Rel := #[]
  parent : Std.HashMap Nat (Nat × Rel) := {}
  seed : Nat := 0
  used : Std.HashSet (List Nat) := {}
  polys : Nat := 0
  tried : Nat := 0

/-- How the `A` are chosen: the number `s` of primes, the target `√(2 kn)/M`, and the range
of indices in the factor base from which all but the last prime are drawn. -/
structure AChoice where
  s : Nat
  target : AzNat
  lo : Nat
  hi : Nat

/-- The plan for choosing the `A`: `s` primes of about `target^(1/s)`, which is to be at most
half the largest prime of the factor base and about `2^11.5` when the factor base allows. -/
def planA (fb : Array (Nat × Nat × Nat)) (target : AzNat) : AChoice :=
  let pmax := (fb.back!).1
  let L := target.size
  let qb10 := min 115 (10 * (Nat.log2 pmax - 1))
  let s := max 2 ((10 * L + qb10 - 1) / qb10)
  let q₀ := (rootInt target s).toNat
  let center := (fb.findIdx? fun (p, _, _) => p ≥ q₀).getD (fb.size - 1)
  let w := max (s + 4) 12
  let lo := max 2 (center - min center w)
  ⟨s, target, lo, min fb.size (center + w)⟩

/-- **The primes of the next `A`**: `s − 1` distinct indices from the range, chosen by a
linear congruential sequence from `seed`, and the prime of the factor base that brings the
product closest to the target.  Sorted; primes dividing `kn` are avoided. -/
def chooseA (fb : Array (Nat × Nat × Nat)) (c : AChoice) (seed : Nat) : Array Nat := Id.run do
  let mut x : UInt64 := (seed.toUInt64 + 1) * 0x9E3779B97F4A7C15
  let mut idx : Array Nat := #[]
  let width := c.hi - c.lo
  for _ in [0:20 * c.s] do
    if idx.size ≥ c.s - 1 then break
    x := x * 6364136223846793005 + 1442695040888963407
    let j := c.lo + ((x >>> 33).toNat % (max width 1))
    if j < fb.size && !idx.contains j && (fb[j]!).2.1 ≠ 0 then idx := idx.push j
  let prod := idx.foldl (fun acc j => acc * ofNat (fb[j]!).1) (1 : AzNat)
  let ideal := (c.target / prod).toNat
  -- the prime closest to `ideal` among those not chosen
  let mut best := fb.size
  let mut bestDist := 0
  for j in [1:fb.size] do
    let (p, t, _) := fb[j]!
    if t ≠ 0 && !idx.contains j then
      let d := if p ≥ ideal then p - ideal else ideal - p
      if best = fb.size || d < bestDist then
        best := j
        bestDist := d
      else if p > ideal then break
  if best < fb.size then idx := idx.push best
  return idx.qsort (· < ·)

/-- What the sieving of some polynomials gives, before it is joined with the rest: the
relations, the partial relations with their two large primes `L₁ ≤ L₂` (`L₁ = 1` when there
is only one), and the numbers of polynomials and of candidates. -/
structure Found where
  full : Array Rel := #[]
  part : Array (Nat × Nat × Rel) := #[]
  polys : Nat := 0
  tried : Nat := 0

/-- **What the cofactor of a candidate is good for**: `(1, 1)` when there is none, `(1, L)`
for one large prime below `lpBound`, `(L₁, L₂)` with `L₁ ≤ L₂` for a product of two of them
below `lp2Bound` (split by Brent's rho method in a machine word; `lp2Bound = 0` for none),
and `none` otherwise.  The cofactor has no prime factor up to `pmax` and `lpBound ≤ pmax²`,
so a factor below `lpBound` is a prime. -/
def splitCofactor (pmax lpBound lp2Bound : Nat) (c : AzNat) : Option (Nat × Nat) :=
  if c = 1 then some (1, 1)
  else if c.size > 62 then none
  else
    let v := c.toNat
    if v < lpBound then some (1, v)
    else if v ≥ lp2Bound || v ≤ pmax * pmax then none
    else if Word.isProbablePrime v.toUInt64 then none
    else
      match (Word.rhoBrent v.toUInt64 1 32 (1 <<< 14)).orElse fun _ =>
          Word.rhoBrent v.toUInt64 3 32 (1 <<< 16) with
      | none => none
      | some d =>
        let a := d.toNat
        let b := v / a
        if 1 < a && a * b = v && a < lpBound && b < lpBound then some (min a b, max a b)
        else none

/-- **The relations of one polynomial**, from the array `a` sieved with the starting
positions `s₁`, `s₂` (it started at `128` less the threshold, so that the candidates are the
positions that reach `128`): turn the candidates into relations, added to `f`. -/
def polyFound (n : AzNat) (fb : Array (Nat × Nat × Nat)) (ps : Array Nat)
    (M lpBound : Nat) (P : Poly) (s₁ s₂ : Array Nat) (a : ByteArray) (f : Found)
    (lp2Bound : Nat := 0) (reQ : Nat := 0) :
    Found :=
  Id.run do
  let cands := scanHigh a
  let pmax := ps.back!
  let mut full := f.full
  let mut part := f.part
  for (i, hits) in cands.zip (candHits ps s₁ s₂ a cands reQ) do
    let (exps, cof) := tryWith ps s₁ P M i hits
    match splitCofactor pmax lpBound lp2Bound cof with
    | none => pure ()
    | some (l₁, l₂) =>
      let rel : Rel := { h := polyH P n M i, exps }
      if l₂ = 1 then
        if rel.check fb n 1 then full := full.push rel
      else if rel.check fb n cof then part := part.push (l₁, l₂, rel)
  return { full, part, polys := f.polys + 1, tried := f.tried + cands.size }

/-- The way from the vertex `v` to the root of its tree: the edges as (vertex, parent,
relation), and the root. -/
def pathToRoot (parent : Std.HashMap Nat (Nat × Rel)) (v : Nat) :
    Array (Nat × Nat × Rel) × Nat :=
  go (parent.size + 1) v #[]
where
  go : Nat → Nat → Array (Nat × Nat × Rel) → Array (Nat × Nat × Rel) × Nat
    | 0, v, acc => (acc, v)
    | fuel + 1, v, acc =>
      match parent.get? v with
      | none => (acc, v)
      | some (p, r) => go fuel p (acc.push (v, p, r))

/-- **The relation of a cycle** of partial relations, given as edges (two large primes, or
`1` and one, and the relation): the product, in which every large prime occurs an even
number of times; half of them go to `lp`. -/
def cycleRel (n : AzNat) (edges : Array (Nat × Nat × Rel)) : Rel := Id.run do
  let mut h : AzNat := 1 % n
  let mut exps : Array (Nat × Nat) := #[]
  let mut primes : Array Nat := #[]
  for (u, v, r) in edges do
    h := h * r.h % n
    exps := exps ++ r.exps
    if u ≠ 1 then primes := primes.push u
    if v ≠ 1 then primes := primes.push v
  let sorted := primes.qsort (· < ·)
  let mut lp : AzNat := 1 % n
  for k in [0:sorted.size / 2] do
    lp := lp * ofNat sorted[2 * k]! % n
  return { h, exps, lp }

/-- **Join what was found to the state.**  The partial relations are the edges of a graph
on the large primes and `1` (one large prime: an edge from `1`), kept as a forest in
`parent`.  An edge between two trees joins them (the tree without `1` is turned so that its
end of the edge is the root); an edge inside a tree closes a cycle, and the product of the
relations around it is a relation (`cycleRel`), which is checked before it is kept. -/
def absorb (n : AzNat) (fb : Array (Nat × Nat × Nat)) (st : State) (f : Found) : State :=
  Id.run do
  let mut rels := st.rels ++ f.full
  let mut parent := st.parent
  for (a, b, rel) in f.part do
    let (pa, ra) := pathToRoot parent a
    let (pb, rb) := pathToRoot parent b
    if ra = rb then
      -- the two ways share their end: leave it out
      let mut i := pa.size
      let mut j := pb.size
      for _ in [0:pa.size] do
        if i = 0 || j = 0 || (pa[i - 1]!).1 ≠ (pb[j - 1]!).1 then break
        i := i - 1
        j := j - 1
      let both := cycleRel n ((pa.extract 0 i ++ pb.extract 0 j).push (a, b, rel))
      if both.check fb n 1 then rels := rels.push both
    else
      let (x, px, y) := if ra = 1 then (b, pb, a) else (a, pa, b)
      for (c, p, r) in px do
        parent := parent.insert p (c, r)
      parent := parent.insert x (y, rel)
  return { st with rels, parent, polys := st.polys + f.polys, tried := st.tried + f.tried }

/-- The relations of one polynomial, joined to the state at once. -/
def harvest (n : AzNat) (fb : Array (Nat × Nat × Nat)) (ps : Array Nat)
    (M lpBound : Nat) (P : Poly) (s₁ s₂ : Array Nat) (st : State) (a : ByteArray)
    (lp2Bound : Nat := 0) (reQ : Nat := 0) :
    State :=
  absorb n fb st (polyFound n fb ps M lpBound P s₁ s₂ a {} lp2Bound reQ)

/-- What is fixed for a run: `kn`, the factor base with its primes and their logarithms, the
half-length of the interval, the bound for the large prime and that for a product of two
(`0` for none), the number of primes left out of
the sieve, the threshold (at most `128`) and the plan for the `A`. -/
structure Setup where
  kn : AzNat
  fb : Array (Nat × Nat × Nat)
  ps : Array Nat
  logs : ByteArray
  M : Nat
  lpBound : Nat
  lp2Bound : Nat
  first : Nat
  threshold : UInt8
  plan : AChoice
  /-- Which primes are found by sieving again (`candHits`; `0`: none). -/
  reQ : Nat := 0

/-- **The setup** of a run for `n` with the parameters `P`. -/
def setup (n : AzNat) (P : Params) : Setup :=
  let k := multiplier n
  let kn := ofNat k * n
  let fb := factorBase kn P.fbSize
  let ps := fb.map (·.1)
  let logs : ByteArray := ⟨ps.map fun p => (logRound p).toUInt8⟩
  let pmax := ps.back!
  let lpBound := pmax * min pmax P.lpMult
  let M := P.M
  -- the primes left out of the sieve, and what they contribute on average
  let first := (ps.filter (· < P.skip)).size
  let skipLoss := ((ps.toList.take first).foldl
    (fun (acc : Float) p => acc + 2 * Float.log2 p.toFloat / p.toFloat) 0).toUInt64.toNat
  -- `log₂ (M √(kn/2))`, less the large prime (or two), the primes left out and the slack
  let target := Nat.log2 M + (kn.size - 1) / 2
  let lp2Bound := if P.lp2Bits = 0 then 0 else min (lpBound <<< P.lp2Bits) (lpBound * lpBound)
  let threshold := (min 128 (target - min target
    (Nat.log2 (max lpBound lp2Bound) + P.slack + skipLoss))).toUInt8
  { kn, fb, ps, logs, M, lpBound, lp2Bound, first, threshold,
    plan := planA fb (sqrt (ofNat 2 * kn) / ofNat M),
    reQ := P.reQ }

/-- **The positions for the next polynomial** of an `A`: every position less (`plus`) or
plus `δ` modulo its prime, in place; the marks of the primes of `A` (positions not below the
prime) stay. -/
def nextPositions (ps δ : Array Nat) (plus : Bool) (s₁ s₂ : Array Nat) :
    Array Nat × Array Nat :=
  go ps.size 0 s₁ s₂
where
  /-- From the `j`-th prime on (a recursion, so that a prime costs no allocation). -/
  go : Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
    | 0, _, s₁, s₂ => (s₁, s₂)
    | fuel + 1, j, s₁, s₂ =>
      if j < ps.size then
        let p := ps[j]!
        let v := s₁[j]!
        if v < p then
          let d := if plus then p - δ[j]! else δ[j]!
          let w := s₂[j]!
          go fuel (j + 1) (s₁.set! j ((v + d) % p)) (s₂.set! j ((w + d) % p))
        else go fuel (j + 1) s₁ s₂
      else (s₁, s₂)

/-- **The relations** for `n` with the parameters `P`: sieve polynomials (at most `maxPolys`)
until there are `extra` more relations than columns.  The factor base, the relations, and
the numbers of polynomials and of candidates; or a divisor met on the way (a prime of the
factor base). -/
def collect (n : AzNat) (P : Params) (maxPolys extra : Nat) (st₀ : Option State := none) :
    Sum AzNat (Array (Nat × Nat × Nat) × State) := Id.run do
  let S := setup n P
  let fb := S.fb
  if fb.size < 10 then return .inr (fb, {})
  for p in S.ps do
    if n % ofNat p = 0 && ofNat p < n then return .inl (ofNat p)
  let z := filled (2 * S.M + 1) (128 - S.threshold)
  let mut a := zeros (2 * S.M + 1)
  let mut st : State := st₀.getD {}
  let goal := fb.size + 2 + extra
  for _ in [0:maxPolys] do
    if st.rels.size ≥ goal || st.polys ≥ maxPolys then break
    -- the next `A`
    let aIdx := chooseA fb S.plan st.seed
    st := { st with seed := st.seed + 1 }
    if st.used.contains aIdx.toList then continue
    st := { st with used := st.used.insert aIdx.toList }
    match makeA fb aIdx with
    | none => continue
    | some D =>
      let s := D.Bs.size
      let mut bNeg := false
      let mut b := D.Bs.foldl (· + ·) (0 : AzNat)
      let (p₁, p₂) := firstPositions fb D b S.M
      let mut s₁ := p₁
      let mut s₂ := p₂
      for i in [0:2 ^ (s - 1)] do
        if st.rels.size ≥ goal then break
        if i > 0 then
          let (l, plus) := grayStep i
          let r := addSigned bNeg b (!plus) (ofNat 2 * D.Bs[l]!)
          bNeg := r.1
          b := r.2
          let q := nextPositions S.ps D.deltas[l]! plus s₁ s₂
          s₁ := q.1
          s₂ := q.2
        a := sievePoly S.ps s₁ s₂ S.logs (clear z a) S.first
        st := harvest n fb S.ps S.M S.lpBound (polyOf S.kn D.A bNeg b) s₁ s₂ st a S.lp2Bound
          S.reQ
  return .inr (fb, st)

/-- **All the polynomials of one `A`**: what they give.  A function of its arguments alone,
with its own array, so that several `A` can be sieved at the same time. -/
def sieveA (n : AzNat) (S : Setup) (z : ByteArray) (D : AData) : Found := Id.run do
  let s := D.Bs.size
  let mut a := zeros (2 * S.M + 1)
  let mut f : Found := {}
  let mut bNeg := false
  let mut b := D.Bs.foldl (· + ·) (0 : AzNat)
  let (p₁, p₂) := firstPositions S.fb D b S.M
  let mut s₁ := p₁
  let mut s₂ := p₂
  for i in [0:2 ^ (s - 1)] do
    if i > 0 then
      let (l, plus) := grayStep i
      let r := addSigned bNeg b (!plus) (ofNat 2 * D.Bs[l]!)
      bNeg := r.1
      b := r.2
      let q := nextPositions S.ps D.deltas[l]! plus s₁ s₂
      s₁ := q.1
      s₂ := q.2
    a := sievePoly S.ps s₁ s₂ S.logs (clear z a) S.first
    f := polyFound n S.fb S.ps S.M S.lpBound (polyOf S.kn D.A bNeg b) s₁ s₂ a f S.lp2Bound
      S.reQ
  return f

/-- **The relations, with several `A` at a time**: as `collect`, but the `A` are taken
`batch` at a time and each is sieved in a task of its own (`sieveA`); what the tasks give is
joined in the order of the `A`, so the result does not depend on the scheduling.  A round is
always finished, so up to `batch` values of `A` more than needed are sieved. -/
def collectPar (n : AzNat) (P : Params) (maxPolys extra batch : Nat)
    (st₀ : Option State := none) : Sum AzNat (Array (Nat × Nat × Nat) × State) := Id.run do
  let S := setup n P
  let fb := S.fb
  if fb.size < 10 then return .inr (fb, {})
  for p in S.ps do
    if n % ofNat p = 0 && ofNat p < n then return .inl (ofNat p)
  let z := filled (2 * S.M + 1) (128 - S.threshold)
  let mut st : State := st₀.getD {}
  let goal := fb.size + 2 + extra
  for _ in [0:maxPolys] do
    if st.rels.size ≥ goal || st.polys ≥ maxPolys then break
    -- the next `batch` values of `A`
    let mut ds : Array AData := #[]
    for _ in [0:4 * batch] do
      if ds.size ≥ batch then break
      let aIdx := chooseA fb S.plan st.seed
      st := { st with seed := st.seed + 1 }
      if st.used.contains aIdx.toList then continue
      st := { st with used := st.used.insert aIdx.toList }
      match makeA fb aIdx with
      | none => continue
      | some D => ds := ds.push D
    let tasks := ds.map fun D => Task.spawn fun _ => sieveA n S z D
    for t in tasks do
      st := absorb n fb st t.get
  return .inr (fb, st)

/-- **The self-initializing quadratic sieve** with the parameters `P` and at most
`maxPolys` polynomials: a divisor of the odd composite `n` (not a prime power) strictly
between `1` and `n`, if one is found; with the number of polynomials, of
candidates and of relations.  With `batch ≠ 0`, that many `A` are sieved at a time, in
tasks (`collectPar`). -/
def qsWith (n : AzNat) (P : Params) (maxPolys : Nat) (batch : Nat := 0) :
    Option AzNat × Nat × Nat × Nat :=
  Id.run do
    if n.isEven || n.size ≤ 2 then return (none, 0, 0, 0)
    let mut st : Option State := none
    let mut extra := 12
    for _ in [0:20] do
      match (if batch = 0 then collect n P maxPolys extra st
          else collectPar n P maxPolys extra batch st) with
      | .inl g => return (some g, 0, 0, 0)
      | .inr (fb, s) =>
        if s.rels.size < fb.size + 2 + extra then return (none, s.polys, s.tried, s.rels.size)
        match solve fb n s.rels with
        | some g => return (some g, s.polys, s.tried, s.rels.size)
        | none =>
          st := some s
          extra := extra + 16
    return (none, 0, 0, 0)

/-- From this many decimal digits on, `qs` sieves `parBatch` values of `A` at a time.  Below,
a run is a few `A` long and a round of them is mostly wasted.  Measured 2026-11-29 on twelve
cores (six of them fast), one `A` at a time / 8 / 12 / 16 at a time, ms: 24 digits
2.4 / 5.1 / 8.3 / 11.2; 30: 5.5 / 4.2 / 6.2 / 7.8; 36: 14.9 / 9.6 / 7.5 / 9.4;
40: 34.8 / 13.3 / 18.0 / 12.4; 48: 243 / 85 / 73 / 72; 56: 1610 / 418 / 353 / 372;
64: 8226 / 1767 / 1672 / 1767. -/
def parDigits : Nat := 36

/-- The number of `A` sieved at a time by `qs`. -/
def parBatch : Nat := 12

/-- **The quadratic sieve** with the parameters for the size of `n`. -/
def qs (n : AzNat) (maxPolys : Nat := 1000000) : Option AzNat :=
  let d := (n.size * 30103 + 99999) / 100000
  (qsWith n (paramsFor d) maxPolys (if d ≥ parDigits then parBatch else 0)).1

end Azurite.AzNat.QS
