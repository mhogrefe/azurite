/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.QuadraticSieve

/-! Tests of the quadratic sieve. -/

section Tests

open Azurite.AzNat

#guard (QS.sieveAdd 3 5 10 1 (QS.zeros 10)).toList == [0, 5, 0, 0, 5, 0, 0, 5, 0, 0]
#guard (QS.sieveAdd 3 5 2 1 (QS.zeros 10)).toList == [0, 5, 0, 0, 5, 0, 0, 0, 0, 0]
#guard (QS.sievePoly #[3, 5] #[1, 0] #[2, 0] ⟨#[2, 3]⟩ (QS.zeros 12)).toList ==
  [3, 2, 2, 0, 2, 5, 0, 2, 2, 0, 5, 2]
#guard QS.scan (QS.sievePoly #[3, 5] #[1, 0] #[2, 0] ⟨#[2, 3]⟩ (QS.zeros 12)) 3 == #[0, 5, 10]
-- from `128 − 3`, the same positions reach `128`; and blocks of eight with a tail
#guard QS.scanHigh (QS.sievePoly #[3, 5] #[1, 0] #[2, 0] ⟨#[2, 3]⟩ (QS.filled 12 125)) ==
  #[0, 5, 10]
#guard (List.range 40).all fun len =>
  let a := QS.sievePoly #[3, 7] #[1, 0] #[2, 3] ⟨#[100, 60]⟩ (QS.filled len 0)
  QS.scanHigh a == QS.scan a 128
#guard (QS.clear (QS.zeros 20) (QS.sieveAdd 3 5 10 1 (QS.zeros 10))).toList ==
  List.replicate 10 0
-- the sieve against the definition: the value at `x` is the sum of the logs of the primes
-- with `x` in one of their two classes
#guard
  let ps := #[3, 5, 7, 11, 13, 17, 19, 23]
  let r₁ := ps.map fun p => 2 % p
  let r₂ := ps.map fun p => (p - 2) % p
  let logs : ByteArray := ⟨ps.map fun p => (Nat.log2 p).toUInt8⟩
  let a := QS.sievePoly ps r₁ r₂ logs (QS.zeros 500)
  (List.range 500).all fun x =>
    a.get! x == ((List.range ps.size).foldl (fun s i =>
      if x % ps[i]! == r₁[i]! || x % ps[i]! == r₂[i]! then s + Nat.log2 ps[i]! else s) 0).toUInt8

-- arithmetic modulo small primes
#guard [3, 97, 65537, 4294967291].all fun p =>
  [0, 1, 96, 18446744073709551615, 18446744073709551616, 10 ^ 40 + 12345, 2 ^ 200 - 1].all
    fun a => QS.modSmall (ofNat a) p == a % p
#guard QS.powModSmall 3 10 1009 == 3 ^ 10 % 1009 && QS.legendreSmall 2 7 == 1
#guard QS.legendreSmall 3 7 == 6
#guard [3, 5, 7, 11, 13, 17, 97, 257, 1009, 65537, 104729].all fun p =>
  (List.range 30).all fun a =>
    let s := a * a % p
    let r := QS.sqrtModSmall s p
    r * r % p == s
-- polynomials: for every polynomial of an `A`, `b² ≡ kn (mod A)`, `A C' + b² = kn`, and the
-- starting positions kept up to date by the Gray-code steps are roots of `Q` modulo every
-- prime of the factor base outside `A`
#guard
  let n := ofNat (1000000007 * 1000000009)
  let kn := n
  let fb := QS.factorBase kn 60
  let M := 500
  match QS.makeA fb #[5, 9, 14, 20] with
  | none => false
  | some D => Id.run do
    let ps := fb.map (·.1)
    let mut bNeg := false
    let mut b := D.Bs.foldl (· + ·) (ofNat 0)
    let (p₁, p₂) := QS.firstPositions fb D b M
    let mut s₁ := p₁
    let mut s₂ := p₂
    let mut ok := true
    let mut seen : List (Bool × Azurite.AzNat) := []
    for i in [0:8] do
      if i > 0 then
        let (l, plus) := QS.grayStep i
        let r := QS.addSigned bNeg b (!plus) (ofNat 2 * D.Bs[l]!)
        bNeg := r.1
        b := r.2
        let q := QS.nextPositions ps D.deltas[l]! plus s₁ s₂
        s₁ := q.1
        s₂ := q.2
      let P := QS.polyOf kn D.A bNeg b
      ok := ok && b * b % D.A == kn % D.A && D.A * P.C' + b * b == kn && !seen.contains (bNeg, b)
      seen := (bNeg, b) :: seen
      for j in [0:fb.size] do
        let p := ps[j]!
        if s₁[j]! < p then
          ok := ok && (QS.polyValue P M s₁[j]!).2 % ofNat p == 0
            && (QS.polyValue P M s₂[j]!).2 % ofNat p == 0
        else ok := ok && D.aIdx.contains j
    return ok
#guard ((List.range 7).map fun i => QS.grayStep (i + 1)) ==
  [(0, false), (1, false), (0, true), (2, false), (0, false), (1, true), (0, true)]
#guard QS.addSigned false (ofNat 5) true (ofNat 8) == (true, ofNat 3)
#guard QS.addSigned true (ofNat 5) true (ofNat 8) == (true, ofNat 13)
-- dependencies: three rows with `r₀ + r₁ + r₂ = 0`
#guard
  let rows := #[QS.bitFlip (QS.bitFlip (QS.bitZeros 5) 0) 3, QS.bitFlip (QS.bitZeros 5) 3,
    QS.bitFlip (QS.bitZeros 5) 0, QS.bitFlip (QS.bitZeros 5) 4]
  (QS.dependencies rows 5).map (fun d => (List.range 4).filter (QS.bitTest d)) == #[[0, 1, 2]]
-- singletons: relation 3 has column 9 alone; without it relation 2 has column 7 alone
#guard QS.withoutSingletons 12 #[#[1, 2], #[1, 2], #[2, 7], #[7, 9], #[]] == #[0, 1, 4]
#guard QS.oddColumns { h := 1, exps := #[(3, 1), (4, 2), (5, 3), (3, 1), (6, 1)] } == #[5, 6]
-- end to end
private def qsSplits (n : Nat) : Bool :=
  match QS.qs (ofNat n) 20000 with
  | some d => 1 < d.toNat && d.toNat < n && n % d.toNat == 0
  | none => false

#guard qsSplits (1000000007 * 1000000009)
#guard qsSplits (100000000003 * 100000000019)
#guard qsSplits (1000003 * 1000033 * 1000037)
#guard QS.qs (ofNat (2 * 1000003)) == none

-- several `A` at a time, in tasks: a divisor, and the same run every time
private def qsParallel (n : Nat) : Option Nat × Nat :=
  let r := QS.qsWith (ofNat n) (QS.paramsFor 24) 20000 4
  (r.1.map toNat, r.2.1)
#guard
  let n := 1000000000039 * 3000000000013
  let r := qsParallel n
  r.1.any (fun d => 1 < d && d < n && n % d == 0) && r == qsParallel n

-- two large primes: a cycle of three partial relations (`3 · 5`, `5 · 7`, `3 · 7`) and one
-- of two with one large prime each give relations with `lp = 3 · 5 · 7` and `lp = 11`
-- (the `H` are chosen so that the products pass the check)
#guard
  let r (h : Nat) : QS.Rel := { h := ofNat h, exps := #[] }
  let st := QS.absorb (ofNat 1000000007) #[] {}
    { part := #[(3, 5, r 3), (5, 7, r 5), (1, 11, r 11), (3, 7, r 7), (1, 11, r 1)] }
  st.rels.map (fun x => (x.h.toNat, x.lp.toNat)) == #[(105, 105), (11, 11)] &&
    st.parent.size == 3
#guard (QS.cycleRel (ofNat 1009) #[(3, 5, ⟨2, #[], 1⟩), (5, 7, ⟨3, #[], 1⟩),
  (3, 7, ⟨5, #[], 1⟩)]).lp == ofNat 105
#guard QS.splitCofactor 1000 30000 (1 <<< 40) (ofNat (1009 * 1013)) == some (1009, 1013)
#guard QS.splitCofactor 1000 30000 (1 <<< 40) (ofNat 20011) == some (1, 20011)
#guard QS.splitCofactor 1000 30000 (1 <<< 40) (ofNat 1000003) == none
#guard QS.splitCofactor 1000 30000 0 (ofNat (1009 * 1013)) == none
-- the whole method with two large primes
#guard
  let n := 1000000000000000003 * 3000000000000000037
  ((QS.qsWith (ofNat n) { QS.paramsFor 37 with lp2Bits := 14 } 100000).1.map toNat).any
    fun d => 1 < d && d < n && n % d == 0

-- the primes that hit the candidates, found by sieving again: as by division (the prime `7`
-- is marked as a prime of `A`, the candidates are the positions `4`, `17` and `23`)
#guard
  let a : ByteArray :=
    ⟨(Array.range 40).map fun i => if i == 4 || i == 17 || i == 23 then 130 else 5⟩
  let ps := #[3, 5, 7, 11, 13]
  let s₁ := #[1, 2, 7, 6, 4]
  let s₂ := #[2, 4, 7, 1, 10]
  let h := QS.candHits ps s₁ s₂ a #[4, 17, 23] 0
  h == #[#[0, 1, 2, 4], #[0, 1, 2, 3, 4], #[0, 2, 3, 4]] &&
    [1, 2, 4, 8, 100].all fun q => QS.candHits ps s₁ s₂ a #[4, 17, 23] q == h
#guard QS.countBelow #[3, 5, 7, 11] 7 == 2 && QS.countBelow #[3, 5, 7, 11] 12 == 4
-- the same run with and without it
#guard
  let n := ofNat (1000000000039 * 3000000000013)
  let r (q : Nat) := QS.qsWith n { QS.paramsFor 24 with reQ := q } 20000
  r 0 == r 1 && r 0 == r 4

end Tests
