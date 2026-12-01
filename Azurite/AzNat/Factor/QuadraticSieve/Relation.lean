/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.QuadraticSieve.Polynomial

@[expose] public section

/-!
# The quadratic sieve: relations

A relation and its check (`Rel`, `Rel.check`), the primes that can divide a candidate
(`hitsGo`, `resieve`, `candHits`) and its factorization over the factor base (`tryWith`).
-/

namespace Azurite.AzNat.QS

/-! ### Relations -/

/-- A relation `H² ≡ ± ∏ pᵢ^eᵢ (mod n)`: `H`, and the exponents by column (column `0` is
the sign, `1` the prime `2`, `2 + i` the `i`-th prime of the factor base); a column may occur
several times. -/
structure Rel where
  h : AzNat
  exps : Array (Nat × Nat)
  /-- A further factor of the right-hand side that occurs squared (the large prime of two
  partial relations multiplied together). -/
  lp : AzNat := 1

instance : Inhabited Rel := ⟨{ h := 0, exps := #[] }⟩

/-- The prime of a column. -/
def columnPrime (fb : Array (Nat × Nat × Nat)) (c : Nat) : Nat :=
  if c = 1 then 2 else (fb.getD (c - 2) (1, 0, 0)).1

/-- Does the relation hold?  (`H² ≡ ± ∏ pᵢ^eᵢ · lp² · extra (mod n)`.) -/
def Rel.check (fb : Array (Nat × Nat × Nat)) (n : AzNat) (r : Rel) (extra : AzNat) : Bool :=
  Id.run do
    let mut prod := extra * r.lp % n * r.lp % n
    -- the primes (below `2^31`) are gathered in a word before they are multiplied in
    let mut w : Nat := 1
    let mut neg := false
    for (c, e) in r.exps do
      if c = 0 then
        if e % 2 = 1 then neg := !neg
      else
        let p := columnPrime fb c
        for _ in [0:e] do
          if w < 2147483648 then w := w * p
          else
            prod := prod * ofNat w % n
            w := p
    prod := prod * ofNat w % n
    let lhs := r.h * r.h % n
    return lhs = (if neg then (n - prod) % n else prod)

/-- The indices from `j` on (at most `fuel` of them) of the primes that can divide `Q(x)` at
position `i`: those with `i` in one of their classes, and the primes of `A` (marked by
`s₁ ≥ p`); added to `acc`.  A recursion, so that a prime costs no allocation. -/
def hitsGo (ps s₁ s₂ : Array Nat) (i : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    if j < ps.size then
      let p := ps[j]!
      let a := s₁[j]!
      hitsGo ps s₁ s₂ i fuel (j + 1)
        (if a ≥ p || (let r := i % p; r = a || r = s₂[j]!) then acc.push j else acc)
    else acc

/-- The positions `i, i + p, …` below `n` (at most `steps` of them) that are candidates
(value at least `128`), each with the index `j` of the prime, as `position · 2^24 + j`,
added to `acc`. -/
def resieveGo (a : ByteArray) (p n : USize) (hn : n.toNat ≤ a.size) (j : Nat) :
    Nat → USize → Array Nat → Array Nat
  | 0, _, acc => acc
  | steps + 1, i, acc =>
    if h : i < n then
      have hi : i.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
      resieveGo a p n hn j steps (i + p)
        (if a.uget i hi ≥ 128 then acc.push (i.toNat <<< 24 ||| j) else acc)
    else acc

/-- **Sieve again** with the primes from the index `big` on, over the sieved array `a`: which
of them hit which candidate, as the sorted numbers `position · 2^24 + index` (a prime of
`A`, marked by `s₁ ≥ p`, with every candidate of `cands`).  The cost is that of sieving with
these primes, whatever the number of candidates. -/
def resieve (ps s₁ s₂ : Array Nat) (a : ByteArray) (cands : Array Nat) (big : Nat) :
    Array Nat :=
  if h : a.size < USize.size then
    (go a.size.toUSize (by simp [Nat.mod_eq_of_lt h]) (ps.size - big) big #[]).qsort (· < ·)
  else #[]
where
  /-- From the `j`-th prime on. -/
  go (n : USize) (hn : n.toNat ≤ a.size) : Nat → Nat → Array Nat → Array Nat
    | 0, _, acc => acc
    | fuel + 1, j, acc =>
      if j < ps.size then
        let p := ps[j]!
        let x := s₁[j]!
        if x < p then
          let acc := resieveGo a p.toUSize n hn j a.size x.toUSize acc
          let y := s₂[j]!
          go n hn fuel (j + 1)
            (if y ≠ x then resieveGo a p.toUSize n hn j a.size y.toUSize acc else acc)
        else go n hn fuel (j + 1) (cands.foldl (fun acc i => acc.push (i <<< 24 ||| j)) acc)
      else acc

/-- The number of primes below `b` in the increasing array `ps`. -/
def countBelow (ps : Array Nat) (b : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := ps.size
  for _ in [0:64] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    if ps[mid]! < b then lo := mid + 1 else hi := mid
  return lo

/-- **The primes that can divide each candidate** (as `hitsGo` gives them, in the same
order).  For `reQ = 0` by `hitsGo`.  Otherwise the primes `p` with
`4 p · (number of candidates) ≥ reQ · (length of the array)` are found by sieving again
(`resieve`: about `2 · length / p` steps for the prime, against one test for every
candidate), and only the smaller ones by `hitsGo`. -/
def candHits (ps s₁ s₂ : Array Nat) (a : ByteArray) (cands : Array Nat) (reQ : Nat) :
    Array (Array Nat) := Id.run do
  if reQ = 0 || cands.isEmpty then return cands.map fun i => hitsGo ps s₁ s₂ i ps.size 0 #[]
  let big := countBelow ps ((a.size * reQ + 4 * cands.size - 1) / (4 * cands.size))
  let extra := if big < ps.size then resieve ps s₁ s₂ a cands big else #[]
  let mut k := 0
  let mut out : Array (Array Nat) := Array.mkEmpty cands.size
  for i in cands do
    let mut hits := hitsGo ps s₁ s₂ i big 0 #[]
    for _ in [0:extra.size] do
      if k < extra.size && extra[k]! >>> 24 = i then
        hits := hits.push (extra[k]! &&& 16777215)
        k := k + 1
      else break
    out := out.push hits
  return out

/-- **Try a candidate**: factor `Q(x)` at position `i` over the factor base, given the
indices `hits` of the primes that can divide it (those with `i` in one of their classes, and
the primes of `A`, marked by `s₁ ≥ p`, which count once more: the relation is for
`A Q(x)`).  The exponents and the cofactor that is left. -/
def tryWith (ps s₁ : Array Nat) (P : Poly)
    (M i : Nat) (hits : Array Nat) : Array (Nat × Nat) × AzNat := Id.run do
  let (neg, v₀) := polyValue P M i
  let mut v := v₀
  let mut exps : Array (Nat × Nat) := if neg then #[(0, 1)] else #[]
  -- the prime 2
  let tz := (v.trailingZeros).getD 0
  if tz > 0 then
    v := v >>> tz
    exps := exps.push (1, tz)
  for j in hits do
    let p := ps[j]!
    let d := p.toUInt64
    if hd : d ≠ 0 then
      let mut e := if s₁[j]! ≥ p then 1 else 0
      for _ in [0:200] do
        let (q, r) := divModUInt64 v d hd
        if r ≠ 0 then break
        v := q
        e := e + 1
      if e > 0 then exps := exps.push (j + 2, e)
  return (exps, v)

/-- **Try a candidate**, the primes that can divide it found by `hitsGo`. -/
def tryCandidate (ps s₁ s₂ : Array Nat) (P : Poly) (M i : Nat) : Array (Nat × Nat) × AzNat :=
  tryWith ps s₁ P M i (hitsGo ps s₁ s₂ i ps.size 0 #[])

end Azurite.AzNat.QS
