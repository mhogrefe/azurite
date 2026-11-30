/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.ECM
import Azurite.AzNat.RhoTwoWord

/-!
# The elliptic curve method for numbers of two machine words

The method of `Azurite/AzNat/ECM.lean` — the same curves, the same points, the same two
stages — for an odd `n` of 64 to 126 bits, with every residue in two `UInt64` words
(`TwoWord.mulMont`, `R = 2^128`, which is also the `R` of `MontCtx` for such an `n`) and the
ladder and the inner loop of the second stage written as recursions on words.  A search:
nothing is proven, and `AzNat.factor` checks what it returns.  The tests compare its result
with that of the `AzNat` version curve by curve.
-/

namespace Azurite.AzNat.TwoWord

/-- The modulus, `−n⁻¹ mod 2^64`, and `a₂₄` of the curve. -/
structure Curve where
  n₁ : UInt64
  n₀ : UInt64
  ninv : UInt64
  a₁ : UInt64
  a₀ : UInt64

/-- `a − b mod n` for `a, b < n`. -/
@[inline] def subMod (n₁ n₀ a₁ a₀ b₁ b₀ : UInt64) : UInt64 × UInt64 :=
  let lt := a₁ < b₁ || (a₁ == b₁ && a₀ < b₀)
  let d₀ := a₀ - b₀
  let d₁ := a₁ - b₁ - (if a₀ < b₀ then 1 else 0)
  let s₀ := if lt then n₀ else 0
  let s₁ := if lt then n₁ else 0
  let t₀ := d₀ + s₀
  (d₁ + s₁ + (if t₀ < d₀ then 1 else 0), t₀)

/-- `2 P`: `(X₁, X₀, Z₁, Z₀)`. -/
@[inline] def dbl (c : Curve) (x₁ x₀ z₁ z₀ : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := addMod c.n₁ c.n₀ x₁ x₀ z₁ z₀
  let b := subMod c.n₁ c.n₀ x₁ x₀ z₁ z₀
  let s := mulMont c.n₁ c.n₀ c.ninv a.1 a.2 a.1 a.2
  let d := mulMont c.n₁ c.n₀ c.ninv b.1 b.2 b.1 b.2
  let t := subMod c.n₁ c.n₀ s.1 s.2 d.1 d.2
  let x := mulMont c.n₁ c.n₀ c.ninv s.1 s.2 d.1 d.2
  let at' := mulMont c.n₁ c.n₀ c.ninv c.a₁ c.a₀ t.1 t.2
  let e := addMod c.n₁ c.n₀ d.1 d.2 at'.1 at'.2
  let z := mulMont c.n₁ c.n₀ c.ninv t.1 t.2 e.1 e.2
  (x.1, x.2, z.1, z.2)

/-- `P + Q` given `D = P − Q`. -/
@[inline] def add (c : Curve) (px₁ px₀ pz₁ pz₀ qx₁ qx₀ qz₁ qz₀ dx₁ dx₀ dz₁ dz₀ : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let pm := subMod c.n₁ c.n₀ px₁ px₀ pz₁ pz₀
  let pp := addMod c.n₁ c.n₀ px₁ px₀ pz₁ pz₀
  let qm := subMod c.n₁ c.n₀ qx₁ qx₀ qz₁ qz₀
  let qp := addMod c.n₁ c.n₀ qx₁ qx₀ qz₁ qz₀
  let u := mulMont c.n₁ c.n₀ c.ninv pm.1 pm.2 qp.1 qp.2
  let v := mulMont c.n₁ c.n₀ c.ninv pp.1 pp.2 qm.1 qm.2
  let s := addMod c.n₁ c.n₀ u.1 u.2 v.1 v.2
  let d := subMod c.n₁ c.n₀ u.1 u.2 v.1 v.2
  let s2 := mulMont c.n₁ c.n₀ c.ninv s.1 s.2 s.1 s.2
  let d2 := mulMont c.n₁ c.n₀ c.ninv d.1 d.2 d.1 d.2
  let x := mulMont c.n₁ c.n₀ c.ninv dz₁ dz₀ s2.1 s2.2
  let z := mulMont c.n₁ c.n₀ c.ninv dx₁ dx₀ d2.1 d2.2
  (x.1, x.2, z.1, z.2)

/-- A point `(X : Z)` in words. -/
structure Pt where
  x₁ : UInt64
  x₀ : UInt64
  z₁ : UInt64
  z₀ : UInt64

/-- The steps of the ladder for the bits `i − 1, …, 0` of `k`, from `(R₀, R₁)`: the pair
`(k P, (k + 1) P)` at the end. -/
def ladderGo (c : Curve) (px₁ px₀ pz₁ pz₀ : UInt64) (k : Nat) :
    Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Pt × Pt
  | 0, ax₁, ax₀, az₁, az₀, bx₁, bx₀, bz₁, bz₀ => (⟨ax₁, ax₀, az₁, az₀⟩, ⟨bx₁, bx₀, bz₁, bz₀⟩)
  | i + 1, ax₁, ax₀, az₁, az₀, bx₁, bx₀, bz₁, bz₀ =>
    let s := add c ax₁ ax₀ az₁ az₀ bx₁ bx₀ bz₁ bz₀ px₁ px₀ pz₁ pz₀
    if k.testBit i then
      let d := dbl c bx₁ bx₀ bz₁ bz₀
      ladderGo c px₁ px₀ pz₁ pz₀ k i s.1 s.2.1 s.2.2.1 s.2.2.2 d.1 d.2.1 d.2.2.1 d.2.2.2
    else
      let d := dbl c ax₁ ax₀ az₁ az₀
      ladderGo c px₁ px₀ pz₁ pz₀ k i d.1 d.2.1 d.2.2.1 d.2.2.2 s.1 s.2.1 s.2.2.1 s.2.2.2

/-- `(k P, (k + 1) P)`, `k ≥ 1`. -/
def ladder (c : Curve) (P : Pt) (k : Nat) : Pt × Pt :=
  let d := dbl c P.x₁ P.x₀ P.z₁ P.z₀
  ladderGo c P.x₁ P.x₀ P.z₁ P.z₀ k (Nat.log2 k) P.x₁ P.x₀ P.z₁ P.z₀ d.1 d.2.1 d.2.2.1 d.2.2.2

/-- `2 P` as a point. -/
def dblPt (c : Curve) (P : Pt) : Pt :=
  let d := dbl c P.x₁ P.x₀ P.z₁ P.z₀
  ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩

/-- `P + Q` given `D = P − Q`, as points. -/
def addPt (c : Curve) (P Q D : Pt) : Pt :=
  let s := add c P.x₁ P.x₀ P.z₁ P.z₀ Q.x₁ Q.x₀ Q.z₁ Q.z₀ D.x₁ D.x₀ D.z₁ D.z₀
  ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩

/-- One row of the second stage: the factors `(X_T − X_j)(Z_T + Z_j) + X_j Z_j − X_T Z_T` for
the `j` (from the `i`-th on) with a prime `kw ± j`, multiplied into `acc`.  `tab` holds six
words per `j`: `X_j`, `Z_j`, `X_j Z_j`. -/
def stage2Row (c : Curve) (isP : ByteArray) (js : Array Nat) (tab : Array UInt64) (kw : Nat)
    (tx₁ tx₀ tz₁ tz₀ xz₁ xz₀ : UInt64) : Nat → Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, acc₁, acc₀ => (acc₁, acc₀)
  | fuel + 1, i, acc₁, acc₀ =>
    let j := js.getD i 0
    if isP.get! (kw - j) != 0 || (kw + j < isP.size && isP.get! (kw + j) != 0) then
      let b := 6 * i
      let a := subMod c.n₁ c.n₀ tx₁ tx₀ (tab.getD b 0) (tab.getD (b + 1) 0)
      let s := addMod c.n₁ c.n₀ tz₁ tz₀ (tab.getD (b + 2) 0) (tab.getD (b + 3) 0)
      let m := mulMont c.n₁ c.n₀ c.ninv a.1 a.2 s.1 s.2
      let e := addMod c.n₁ c.n₀ m.1 m.2 (tab.getD (b + 4) 0) (tab.getD (b + 5) 0)
      let f := subMod c.n₁ c.n₀ e.1 e.2 xz₁ xz₀
      let r := mulMont c.n₁ c.n₀ c.ninv acc₁ acc₀ f.1 f.2
      stage2Row c isP js tab kw tx₁ tx₀ tz₁ tz₀ xz₁ xz₀ fuel (i + 1) r.1 r.2
    else stage2Row c isP js tab kw tx₁ tx₀ tz₁ tz₀ xz₁ xz₀ fuel (i + 1) acc₁ acc₀

/-- **The second stage** (as `ECM.stage2`): the gcd with `n` of the product over the primes
in `(B₁, B₂]`. -/
def stage2 (c : Curve) (n : AzNat) (Q : Pt) (B₁ B₂ : Nat) (isP : ByteArray) : AzNat :=
  Id.run do
    let w := 210
    if B₂ ≤ B₁ || B₁ < 2 * w then return 1
    let mut js : Array Nat := #[]
    let mut tab : Array UInt64 := #[]
    let mut prev := Q
    let mut cur := Q
    for j in [1:w / 2] do
      if j = 2 then
        cur := dblPt c Q
      else if j > 2 then
        let next := addPt c cur Q prev
        prev := cur
        cur := next
      if Nat.gcd j w = 1 then
        let xz := mulMont c.n₁ c.n₀ c.ninv cur.x₁ cur.x₀ cur.z₁ cur.z₀
        js := js.push j
        tab := ((((tab.push cur.x₁).push cur.x₀).push cur.z₁).push cur.z₀).push xz.1 |>.push xz.2
    let W := (ladder c Q w).1
    let k₀ := B₁ / w
    let start := ladder c W (k₀ - 1)
    let mut tPrev := start.1
    let mut t := start.2
    let mut acc₁ : UInt64 := 0
    let mut acc₀ : UInt64 := 1
    for k in [k₀:B₂ / w + 2] do
      let xz := mulMont c.n₁ c.n₀ c.ninv t.x₁ t.x₀ t.z₁ t.z₀
      let r := stage2Row c isP js tab (k * w) t.x₁ t.x₀ t.z₁ t.z₀ xz.1 xz.2 js.size 0 acc₁ acc₀
      acc₁ := r.1
      acc₀ := r.2
      let tNext := addPt c t W tPrev
      tPrev := t
      t := tNext
    return gcd (toAzNat acc₁ acc₀) n

/-- The words of a number below `2^128`. -/
def words (a : AzNat) : UInt64 × UInt64 := (a.limbs.getD 1 0, a.limbs.getD 0 0)

/-- **One curve** (as `ECM.curveWith`), for `n` of 64 to 126 bits. -/
def curveWith (ctx : MontCtx) (n : AzNat) (σ B₁ B₂ : Nat) (powers : Array Nat)
    (isP : ByteArray) : Option AzNat := Id.run do
  match ECM.suyama ctx n σ with
  | none => return none
  | some (.inl g) => return ECM.proper n g
  | some (.inr (a24, P)) =>
    let nw := words n
    let aw := words a24
    let c : Curve := ⟨nw.1, nw.2, montNegInv nw.2, aw.1, aw.2⟩
    let xw := words P.x
    let zw := words P.z
    let mut Q : Pt := ⟨xw.1, xw.2, zw.1, zw.2⟩
    for e in powers do
      Q := (ladder c Q e).1
    let g := gcd (toAzNat Q.z₁ Q.z₀) n
    if g ≠ 1 then return ECM.proper n g
    return ECM.proper n (stage2 c n Q B₁ B₂ isP)

/-- One curve, with its own tables. -/
def curve (n : AzNat) (σ B₁ B₂ : Nat) : Option AzNat :=
  curveWith (MontCtx.make n) n σ B₁ B₂ (ECM.stage1Powers B₁) (ECM.primeFlags B₁ B₂)

end Azurite.AzNat.TwoWord

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

-- curve by curve the two versions give the same result (found or not, and the same divisor)
#guard (List.range 12).all fun i =>
  let n := N (10000000019 * 10000000033 * 1000003)
  TwoWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 8).all fun i =>
  let n := N ((2 ^ 61 - 1) * (2 ^ 62 + 135))
  TwoWord.curve n (6 + i) 500 500 == ECM.curve n (6 + i) 500 500
#guard (List.range 6).all fun i =>
  let n := N (2 ^ 64 + 13)
  TwoWord.curve n (20 + i) 500 20000 == ECM.curve n (20 + i) 500 20000
-- and some of those curves do find something
#guard ((List.range 12).filter fun i =>
  (TwoWord.curve (N (10000000019 * 10000000033 * 1000003)) (6 + i) 500 20000).isSome).length ≥ 3
#guard TwoWord.subMod 1 5 0 3 0 4 == (1, 4)
#guard TwoWord.subMod 1 5 1 3 0 4 == (0, 18446744073709551615)

end Tests
