/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.EcmTwoWord

/-!
# The elliptic curve method for numbers of three and four machine words

The method of `Azurite/AzNat/ECM.lean` for an odd `n` of 127 to 252 bits, with every residue
a record of four `UInt64` words (`W4`) and the Montgomery product written out on words
(`R = 2^256`, which is also the `R` of `MontCtx` for such an `n`).  On `AzNat` every limb
written is a heap object; here a product costs one record.  A search: nothing is proven, and
`AzNat.factor` checks what it returns.  The tests compare its result with that of the `AzNat`
version curve by curve.
-/

namespace Azurite.AzNat.FourWord

/-- A number below `2^256`: four words, the most significant first. -/
structure W4 where
  w₃ : UInt64
  w₂ : UInt64
  w₁ : UInt64
  w₀ : UInt64
  deriving BEq

/-- The words of an `AzNat` below `2^256`. -/
def ofAzNat (a : AzNat) : W4 :=
  ⟨a.limbs.getD 3 0, a.limbs.getD 2 0, a.limbs.getD 1 0, a.limbs.getD 0 0⟩

/-- The number of four words. -/
def toAzNat (a : W4) : AzNat := ofLimbs #[a.w₀, a.w₁, a.w₂, a.w₃]

/-- `a ≥ b`. -/
@[inline] def ge (a b : W4) : Bool :=
  a.w₃ > b.w₃ || (a.w₃ == b.w₃ && (a.w₂ > b.w₂ || (a.w₂ == b.w₂ &&
    (a.w₁ > b.w₁ || (a.w₁ == b.w₁ && a.w₀ ≥ b.w₀)))))

/-- `a₃ a₂ a₁ a₀ − s mod 2^256`, with the borrow. -/
@[inline] def subWords (a₃ a₂ a₁ a₀ : UInt64) (s : W4) : W4 × UInt64 :=
  let d₀ := a₀ - s.w₀
  let b₀ : UInt64 := if a₀ < s.w₀ then 1 else 0
  let e₁ := a₁ - s.w₁
  let d₁ := e₁ - b₀
  let b₁ : UInt64 := if a₁ < s.w₁ || e₁ < b₀ then 1 else 0
  let e₂ := a₂ - s.w₂
  let d₂ := e₂ - b₁
  let b₂ : UInt64 := if a₂ < s.w₂ || e₂ < b₁ then 1 else 0
  let e₃ := a₃ - s.w₃
  let d₃ := e₃ - b₂
  let b₃ : UInt64 := if a₃ < s.w₃ || e₃ < b₂ then 1 else 0
  (⟨d₃, d₂, d₁, d₀⟩, b₃)

/-- `a + b mod 2^256`. -/
@[inline] def addWords (a b : W4) : W4 :=
  let s₀ := a.w₀ + b.w₀
  let c₀ : UInt64 := if s₀ < a.w₀ then 1 else 0
  let u₁ := a.w₁ + b.w₁
  let s₁ := u₁ + c₀
  let c₁ : UInt64 := if u₁ < a.w₁ || s₁ < u₁ then 1 else 0
  let u₂ := a.w₂ + b.w₂
  let s₂ := u₂ + c₁
  let c₂ : UInt64 := if u₂ < a.w₂ || s₂ < u₂ then 1 else 0
  ⟨a.w₃ + b.w₃ + c₂, s₂, s₁, s₀⟩

/-- `a + b mod n` for `a, b < n < 2^252`. -/
@[inline] def addMod (n a b : W4) : W4 :=
  let s := addWords a b
  if ge s n then (subWords s.w₃ s.w₂ s.w₁ s.w₀ n).1 else s

/-- `a − b mod n` for `a, b < n`. -/
@[inline] def subMod (n a b : W4) : W4 :=
  let d := subWords a.w₃ a.w₂ a.w₁ a.w₀ b
  if d.2 = 0 then d.1 else addWords d.1 n

/-- One round of the Montgomery product: `(t + x b + m n) / 2^64` for the five words `t`,
with `m` chosen to clear the lowest word. -/
@[inline] def round (n b : W4) (ninv x t₄ t₃ t₂ t₁ t₀ : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let p₀ := UInt64.mulAddWithCarry x b.w₀ t₀ 0
  let p₁ := UInt64.mulAddWithCarry x b.w₁ t₁ p₀.1
  let p₂ := UInt64.mulAddWithCarry x b.w₂ t₂ p₁.1
  let p₃ := UInt64.mulAddWithCarry x b.w₃ t₃ p₂.1
  let s₄ := t₄ + p₃.1
  let c₅ : UInt64 := if s₄ < t₄ then 1 else 0
  let m := p₀.2 * ninv
  let q₀ := UInt64.mulAddWithCarry m n.w₀ p₀.2 0
  let q₁ := UInt64.mulAddWithCarry m n.w₁ p₁.2 q₀.1
  let q₂ := UInt64.mulAddWithCarry m n.w₂ p₂.2 q₁.1
  let q₃ := UInt64.mulAddWithCarry m n.w₃ p₃.2 q₂.1
  let r₃ := s₄ + q₃.1
  let r₄ := c₅ + (if r₃ < s₄ then 1 else 0)
  (r₄, r₃, q₃.2, q₂.2, q₁.2)

/-- `a b R⁻¹ mod n` for `a, b < n < 2^252`, `n` odd, `ninv = −n⁻¹ mod 2^64`, `R = 2^256`. -/
def mulMont (n : W4) (ninv : UInt64) (a b : W4) : W4 :=
  let t := round n b ninv a.w₀ 0 0 0 0 0
  let t := round n b ninv a.w₁ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let t := round n b ninv a.w₂ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let t := round n b ninv a.w₃ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  let r : W4 := ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  if t.1 != 0 || ge r n then (subWords r.w₃ r.w₂ r.w₁ r.w₀ n).1 else r

/-- A point `(X : Z)`. -/
structure Pt where
  x : W4
  z : W4

/-- The modulus, `−n⁻¹ mod 2^64` and `a₂₄`. -/
structure Curve where
  n : W4
  ninv : UInt64
  a24 : W4

/-- `2 P`. -/
def dbl (c : Curve) (P : Pt) : Pt :=
  let a := addMod c.n P.x P.z
  let b := subMod c.n P.x P.z
  let s := mulMont c.n c.ninv a a
  let d := mulMont c.n c.ninv b b
  let t := subMod c.n s d
  ⟨mulMont c.n c.ninv s d, mulMont c.n c.ninv t (addMod c.n d (mulMont c.n c.ninv c.a24 t))⟩

/-- `P + Q` given `D = P − Q`. -/
def add (c : Curve) (P Q D : Pt) : Pt :=
  let u := mulMont c.n c.ninv (subMod c.n P.x P.z) (addMod c.n Q.x Q.z)
  let v := mulMont c.n c.ninv (addMod c.n P.x P.z) (subMod c.n Q.x Q.z)
  let s := addMod c.n u v
  let d := subMod c.n u v
  ⟨mulMont c.n c.ninv D.z (mulMont c.n c.ninv s s),
    mulMont c.n c.ninv D.x (mulMont c.n c.ninv d d)⟩

/-- The steps of the ladder for the bits `i − 1, …, 0` of `k`. -/
def ladderGo (c : Curve) (P : Pt) (k : Nat) : Nat → Pt → Pt → Pt × Pt
  | 0, r₀, r₁ => (r₀, r₁)
  | i + 1, r₀, r₁ =>
    let s := add c r₀ r₁ P
    if k.testBit i then ladderGo c P k i s (dbl c r₁) else ladderGo c P k i (dbl c r₀) s

/-- `(k P, (k + 1) P)`, `k ≥ 1`. -/
def ladder (c : Curve) (P : Pt) (k : Nat) : Pt × Pt :=
  ladderGo c P k (Nat.log2 k) P (dbl c P)

/-- **The second stage** (as `ECM.stage2`). -/
def stage2 (c : Curve) (n : AzNat) (Q : Pt) (B₁ B₂ : Nat) (isP : ByteArray) : AzNat :=
  Id.run do
    let w := 210
    if B₂ ≤ B₁ || B₁ < 2 * w then return 1
    let mut tab : Array (Nat × W4 × W4 × W4) := #[(1, Q.x, Q.z, mulMont c.n c.ninv Q.x Q.z)]
    let mut prev := Q
    let mut cur := dbl c Q
    for j in [2:w / 2] do
      if Nat.gcd j w = 1 then tab := tab.push (j, cur.x, cur.z, mulMont c.n c.ninv cur.x cur.z)
      let next := add c cur Q prev
      prev := cur
      cur := next
    let W := (ladder c Q w).1
    let k₀ := B₁ / w
    let start := ladder c W (k₀ - 1)
    let mut tPrev := start.1
    let mut t := start.2
    let mut acc : W4 := ⟨0, 0, 0, 1⟩
    for k in [k₀:B₂ / w + 2] do
      let kw := k * w
      let xz := mulMont c.n c.ninv t.x t.z
      for (j, xj, zj, xzj) in tab do
        if isP.get! (kw - j) != 0 || (kw + j < isP.size && isP.get! (kw + j) != 0) then
          let m := mulMont c.n c.ninv (subMod c.n t.x xj) (addMod c.n t.z zj)
          acc := mulMont c.n c.ninv acc (subMod c.n (addMod c.n m xzj) xz)
      let tNext := add c t W tPrev
      tPrev := t
      t := tNext
    return gcd (toAzNat acc) n

/-- **One curve** (as `ECM.curveWith`), for `n` of 127 to 252 bits. -/
def curveWith (ctx : MontCtx) (n : AzNat) (σ B₁ B₂ : Nat) (powers : Array Nat)
    (isP : ByteArray) : Option AzNat := Id.run do
  match ECM.suyama ctx n σ with
  | none => return none
  | some (.inl g) => return ECM.proper n g
  | some (.inr (a24, P)) =>
    let nw := ofAzNat n
    let c : Curve := ⟨nw, montNegInv nw.w₀, ofAzNat a24⟩
    let mut Q : Pt := ⟨ofAzNat P.x, ofAzNat P.z⟩
    for e in powers do
      Q := (ladder c Q e).1
    let g := gcd (toAzNat Q.z) n
    if g ≠ 1 then return ECM.proper n g
    return ECM.proper n (stage2 c n Q B₁ B₂ isP)

/-- One curve, with its own tables. -/
def curve (n : AzNat) (σ B₁ B₂ : Nat) : Option AzNat :=
  curveWith (MontCtx.make n) n σ B₁ B₂ (ECM.stage1Powers B₁) (ECM.primeFlags B₁ B₂)

end Azurite.AzNat.FourWord

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

/-- The Montgomery product against its definition: `r · 2^256 ≡ a b` and `r < n`. -/
private def mulOk (n a b : Nat) : Bool :=
  let w := FourWord.ofAzNat (N n)
  let r := (FourWord.toAzNat (FourWord.mulMont w (montNegInv w.w₀) (FourWord.ofAzNat (N a))
    (FourWord.ofAzNat (N b)))).toNat
  r < n && (r * 2 ^ 256) % n == (a * b) % n

#guard mulOk (2 ^ 200 + 235) 3 5 && mulOk (2 ^ 252 - 129) (2 ^ 252 - 130) (2 ^ 252 - 130)
#guard mulOk (2 ^ 130 + 5) (2 ^ 130 + 4) (2 ^ 130 + 4) && mulOk (2 ^ 252 - 129) 0 7
#guard (List.range 300).all fun i =>
  let n := 2 ^ 251 + 2 ^ 190 * (i * i + 1) + 2 ^ 70 * (7 * i + 3) + 2 * i + 1
  mulOk n ((3 ^ (150 + i)) % n) ((7 ^ (90 + i)) % n)
#guard (List.range 200).all fun i =>
  let n := 2 ^ (127 + i % 60) + 2 ^ 64 * (i + 1) + 2 * i + 1
  mulOk n ((3 ^ (100 + i)) % n) ((7 ^ (60 + i)) % n)
-- sums and differences modulo `n`
#guard (List.range 200).all fun i =>
  let n := 2 ^ 251 + 2 ^ 190 * (i * i + 1) + 2 * i + 1
  let a := (3 ^ (150 + i)) % n
  let b := (7 ^ (90 + i)) % n
  let w := FourWord.ofAzNat (N n)
  (FourWord.toAzNat (FourWord.addMod w (FourWord.ofAzNat (N a)) (FourWord.ofAzNat (N b)))).toNat
      == (a + b) % n &&
    (FourWord.toAzNat (FourWord.subMod w (FourWord.ofAzNat (N a)) (FourWord.ofAzNat (N b)))).toNat
      == (a + n - b) % n

-- curve by curve the same result as on `AzNat`
#guard (List.range 8).all fun i =>
  let n := N (10000000019 * (10 ^ 30 + 57))
  FourWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 6).all fun i =>
  let n := N (1000000007 * 1000000009 * (10 ^ 50 + 151))
  FourWord.curve n (6 + i) 500 20000 == ECM.curve n (6 + i) 500 20000
#guard (List.range 4).all fun i =>
  let n := N (10 ^ 40 + 1)
  FourWord.curve n (30 + i) 300 300 == ECM.curve n (30 + i) 300 300
#guard ((List.range 8).filter fun i =>
  (FourWord.curve (N (10000000019 * (10 ^ 30 + 57))) (6 + i) 500 20000).isSome).length ≥ 1

end Tests
