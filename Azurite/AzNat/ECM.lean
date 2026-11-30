/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Algorithm.PrimeSieve
import Azurite.AzNat.Gcd
import Azurite.AzNat.InvMod
import Azurite.AzNat.Montgomery
import Azurite.AzNat.Parity

/-!
# The elliptic curve method

A divisor finder for `AzNat.factor`: H. W. Lenstra, Jr., *Factoring integers with elliptic
curves*, Ann. of Math. 126 (1987); P. L. Montgomery, *Speeding the Pollard and elliptic curve
methods of factorization*, Math. Comp. 48 (1987); P. Zimmermann, B. Dodson, *20 years of
ECM*, ANTS VII (2006).  It is a search: nothing is proven, and what it returns is checked by
the caller.

For a random curve `E` over `ℤ/n` and a point `Q` on it, `M Q` with
`M = ∏_{q ≤ B₁} q^⌊log_q B₁⌋` is the point at infinity modulo a prime `p ∣ n` whenever the
order of `E` modulo `p` — some number within `2√p` of `p + 1`, a different one for every
curve — divides `M`; a gcd with `n` then shows `p`.  The cost depends on the size of `p`,
not of `n`, and a curve that fails is replaced by another.

**Curves and arithmetic** (Montgomery): `B y² = x³ + A x² + x`, points as `(X : Z)` without
`y`.  With `a₂₄ = (A + 2)/4`:

* doubling: `X' = (X + Z)² (X − Z)²`, `Z' = t ((X − Z)² + a₂₄ t)`, `t = (X + Z)² − (X − Z)²`;
* addition of `P`, `Q` with known difference `D`:
  `X' = Z_D (u + v)²`, `Z' = X_D (u − v)²`, `u = (X_P − Z_P)(X_Q + Z_Q)`,
  `v = (X_P + Z_P)(X_Q − Z_Q)`;
* `k P` by the binary ladder on the pair `(m P, (m + 1) P)`.

**Choice of the curve** (Suyama): for `σ ≥ 6`, `u = σ² − 5`, `v = 4σ`, the point
`(u³ : v³)` on the curve with `a₂₄ = (v − u)³ (3u + v) / (16 u³ v)`; its order is divisible
by 12.

**Second stage**, for one more prime `q ≤ B₂` in the order: with `w = 210`, the points
`j Q` (`0 < j < 105` prime to `w`) and `T_k = k w Q` (each from the two before it), `q Q` is
at infinity for `q = k w ± j` exactly when `T_k` and `j Q` have the same `x`, that is when
`X_T Z_j − X_j Z_T ≡ 0`.  These are multiplied together over the pairs with a prime, as
`(X_T − X_j)(Z_T + Z_j) + X_j Z_j − X_T Z_T`: two multiplications per pair.

All residues are in Montgomery form (`MontCtx`).
-/

namespace Azurite.AzNat.ECM

/-- `a + b mod n` for `a, b < n`. -/
@[inline] def addM (n a b : AzNat) : AzNat :=
  let s := a + b
  if n ≤ s then s - n else s

/-- `a − b mod n` for `a, b < n`. -/
@[inline] def subM (n a b : AzNat) : AzNat := if b ≤ a then a - b else a + n - b

/-- A point `(X : Z)`. -/
structure Pt where
  x : AzNat
  z : AzNat

/-- `2 P`. -/
def dbl (ctx : MontCtx) (n a24 : AzNat) (P : Pt) : Pt :=
  let s := ctx.sqr (addM n P.x P.z)
  let d := ctx.sqr (subM n P.x P.z)
  let t := subM n s d
  ⟨ctx.mul s d, ctx.mul t (addM n d (ctx.mul a24 t))⟩

/-- `P + Q`, given `D = P − Q`. -/
def add (ctx : MontCtx) (n : AzNat) (P Q D : Pt) : Pt :=
  let u := ctx.mul (subM n P.x P.z) (addM n Q.x Q.z)
  let v := ctx.mul (addM n P.x P.z) (subM n Q.x Q.z)
  ⟨ctx.mul D.z (ctx.sqr (addM n u v)), ctx.mul D.x (ctx.sqr (subM n u v))⟩

/-- `(k P, (k + 1) P)` by the binary ladder, `k ≥ 1`. -/
def ladder (ctx : MontCtx) (n a24 : AzNat) (P : Pt) (k : Nat) : Pt × Pt := Id.run do
  let mut r₀ := P
  let mut r₁ := dbl ctx n a24 P
  let bits := Nat.log2 k
  for i in [0:bits] do
    if k.testBit (bits - 1 - i) then
      r₀ := add ctx n r₀ r₁ P
      r₁ := dbl ctx n a24 r₁
    else
      r₁ := add ctx n r₀ r₁ P
      r₀ := dbl ctx n a24 r₀
  return (r₀, r₁)

/-- The largest power of `q` not exceeding `B`. -/
def primePower (q B : Nat) : Nat := Id.run do
  let mut e := q
  for _ in [0:64] do
    if e * q > B then break
    e := e * q
  return e

/-- A divisor strictly between `1` and `n` from a gcd, if it is one. -/
def proper (n g : AzNat) : Option AzNat := if g = 1 || g = n then none else some g

/-- **Suyama's curve** for `σ`: `a₂₄` and the starting point, in Montgomery form; or a
divisor of `n`, should the inversion show one; `none` if `σ` is unusable. -/
def suyama (ctx : MontCtx) (n : AzNat) (σ : Nat) : Option (Sum AzNat (AzNat × Pt)) :=
  let s := ofNat σ % n
  let u := (s * s + n - ofNat 5 % n) % n
  let v := (ofNat 4 * s) % n
  let u3 := u * u % n * u % n
  let v3 := v * v % n * v % n
  let vu := (v + n - u) % n
  let num := vu * vu % n * vu % n * ((ofNat 3 * u + v) % n) % n
  let den := ofNat 16 * u3 % n * v % n
  let g := gcd den n
  if g = n then none
  else if g ≠ 1 then some (.inl g)
  else
    let a24 := num * invMod den n % n
    some (.inr (ctx.toMont a24, ⟨ctx.toMont u3, ctx.toMont v3⟩))

/-- The primes in `(B₁, B₂]` as flags in a byte array of `B₂ + 211` entries. -/
def primeFlags (B₁ B₂ : Nat) : ByteArray := Id.run do
  let mut isP : ByteArray := ByteArray.emptyWithCapacity (B₂ + 211)
  for _ in [0:B₂ + 211] do
    isP := isP.push 0
  for p in primesUpTo B₂ do
    if p > B₁ then isP := isP.set! p 1
  return isP

/-- **The second stage** from `Q` (see the file header): the gcd with `n` of the product over
the primes in `(B₁, B₂]`, given as `isP = primeFlags B₁ B₂`. -/
def stage2 (ctx : MontCtx) (n a24 : AzNat) (Q : Pt) (B₁ B₂ : Nat) (isP : ByteArray) :
    AzNat := Id.run do
  let w := 210
  if B₂ ≤ B₁ || B₁ < 2 * w then return 1
  -- `j Q` for `0 < j < w/2` prime to `w`, as `(j, X, Z, X Z)`
  let mut tab : Array (Nat × AzNat × AzNat × AzNat) := #[(1, Q.x, Q.z, ctx.mul Q.x Q.z)]
  let mut prev := Q
  let mut cur := dbl ctx n a24 Q
  for j in [2:w / 2] do
    if Nat.gcd j w = 1 then tab := tab.push (j, cur.x, cur.z, ctx.mul cur.x cur.z)
    let next := add ctx n cur Q prev
    prev := cur
    cur := next
  -- `T_k = k w Q` from `k₀ = ⌊B₁/w⌋`
  let W := (ladder ctx n a24 Q w).1
  let k₀ := B₁ / w
  let start := ladder ctx n a24 W (k₀ - 1)
  let mut tPrev := start.1
  let mut t := start.2
  let mut acc := ctx.one
  for k in [k₀:B₂ / w + 2] do
    let c := k * w
    let xz := ctx.mul t.x t.z
    for (j, xj, zj, xzj) in tab do
      if isP.get! (c - j) != 0 || (c + j < isP.size && isP.get! (c + j) != 0) then
        let m := ctx.mul (subM n t.x xj) (addM n t.z zj)
        acc := ctx.mul acc (subM n (addM n m xzj) xz)
    let tNext := add ctx n t W tPrev
    tPrev := t
    t := tNext
  return gcd acc n

/-- **One curve**: Suyama's curve for `σ`, the first stage over the prime powers `powers`
(those up to `B₁`) and the second up to `B₂` with `isP = primeFlags B₁ B₂`.  A divisor of the
odd `n` strictly between `1` and `n`, if the curve gives one. -/
def curveWith (ctx : MontCtx) (n : AzNat) (σ B₁ B₂ : Nat) (powers : Array Nat)
    (isP : ByteArray) : Option AzNat := Id.run do
  match suyama ctx n σ with
  | none => return none
  | some (.inl g) => return proper n g
  | some (.inr (a24, P)) =>
    let mut Q := P
    for e in powers do
      Q := (ladder ctx n a24 Q e).1
    let g := gcd Q.z n
    if g ≠ 1 then return proper n g
    return proper n (stage2 ctx n a24 Q B₁ B₂ isP)

/-- The prime powers of the first stage: for every prime `q ≤ B₁`, the largest power of `q`
not exceeding `B₁`. -/
def stage1Powers (B₁ : Nat) : Array Nat := (primesUpTo B₁).map fun q => primePower q B₁

/-- One curve, with its own tables (for a single curve; `ecm` shares them). -/
def curve (n : AzNat) (σ B₁ B₂ : Nat) : Option AzNat :=
  curveWith (MontCtx.make n) n σ B₁ B₂ (stage1Powers B₁) (primeFlags B₁ B₂)

/-- The number of curves run at the same time. -/
def parCurves : Nat := 12

/-- **`(List.range count).findSome? f`, with `f` evaluated at `batch` indices at a time**, each
in a task: the first `some` in the order of the indices, so the value is that of the
sequential search whatever the scheduling.  A round is always finished. -/
def findSomePar {α : Type} (batch count : Nat) (f : Nat → Option α) : Option α :=
  go count 0
where
  /-- From the index `i` on. -/
  go : Nat → Nat → Option α
    | 0, _ => none
    | fuel + 1, i =>
      if i ≥ count then none
      else
        let k := max 1 (min batch (count - i))
        let tasks := (List.range k).map fun j => Task.spawn fun _ => f (i + j)
        match tasks.findSome? (·.get) with
        | some r => some r
        | none => go fuel (i + k)

/-- **The elliptic curve method** with `curves` curves (`σ = σ₀, σ₀ + 1, …`) and the bounds
`B₁ < B₂`, `parCurves` of them at a time: a divisor of the odd `n` strictly between `1` and
`n`, if one is found. -/
def ecm (n : AzNat) (curves B₁ B₂ : Nat) (σ₀ : Nat := 6) : Option AzNat :=
  if n.isEven || n.size ≤ 2 then none
  else
    let ctx := MontCtx.make n
    let powers := stage1Powers B₁
    let isP := primeFlags B₁ B₂
    findSomePar parCurves curves fun i => curveWith ctx n (σ₀ + i) B₁ B₂ powers isP

/-- The levels of `ecmLevels`: first-stage bound and number of curves, for prime factors of
about 15, 20, 25, 30, 35 and 40 digits (the customary values). -/
def levels : List (Nat × Nat) :=
  [(2000, 25), (11000, 90), (50000, 300), (250000, 700), (1000000, 1800), (3000000, 5100)]

/-- **The elliptic curve method by levels**: the levels of `levels` from the `first`-th on,
at most `count` of them, each with `B₂ = 100 B₁` (at most `5 · 10^7`) and its own range of
`σ`. -/
def ecmLevels (n : AzNat) (first count : Nat) : Option AzNat :=
  ((levels.zipIdx.drop first).take count).findSome? fun ((B₁, curves), i) =>
    ecm n curves B₁ (min (100 * B₁) 50000000) (6 + 10000 * i)

end Azurite.AzNat.ECM

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

-- the search in tasks gives what the sequential search gives
#guard (List.range 40).all fun c => [1, 3, 12].all fun b =>
  let f (i : Nat) : Option Nat := if i % 7 = 5 ∨ i = 30 then some (i * i) else none
  ECM.findSomePar b c f == (List.range c).findSome? f &&
    ECM.findSomePar b c (fun _ => none (α := Nat)) == none

/-- The arithmetic on Suyama's curve for `σ` modulo `n`: `(a b) P` by one ladder and by two,
`2P` by doubling and by the ladder, and `3P = 2P + P`, all as equalities of `X/Z`. -/
private def arithOk (n σ a b : Nat) : Bool :=
  let m := N n
  let ctx := MontCtx.make m
  match ECM.suyama ctx m σ with
  | some (.inr (a24, P)) =>
    let same (S T : ECM.Pt) : Bool := ctx.mul S.x T.z == ctx.mul T.x S.z
    let ab := (ECM.ladder ctx m a24 P (a * b)).1
    let a_b := (ECM.ladder ctx m a24 (ECM.ladder ctx m a24 P a).1 b).1
    let two := ECM.ladder ctx m a24 P 2
    let d := ECM.dbl ctx m a24 P
    same ab a_b && same two.1 d && same two.2 (ECM.add ctx m d P P)
      && same (ECM.ladder ctx m a24 P 1).2 d
  | _ => false

#guard arithOk (10 ^ 30 + 57) 6 5 7 && arithOk (10 ^ 30 + 57) 11 97 101
#guard arithOk (2 ^ 127 - 1) 7 1000 3 && arithOk 1000003 9 12 35

/-- Does `ecm` split `n` with these parameters? -/
private def splits (n curves B₁ B₂ : Nat) : Bool :=
  match ECM.ecm (N n) curves B₁ B₂ with
  | some d => 1 < d.toNat && d.toNat < n && n % d.toNat == 0
  | none => false

#guard splits (1000003 * (10 ^ 30 + 57)) 20 500 20000
#guard splits (10000000019 * (10 ^ 50 + 151)) 30 500 30000
#guard splits (1000000007 * 1000000009 * (2 ^ 89 - 1)) 30 500 30000
-- the second stage finds what the first alone does not
#guard [7, 8, 10].any fun σ =>
  let n := N (10000000019 * (10 ^ 50 + 151))
  (ECM.curve n σ 500 30000).isSome && (ECM.curve n σ 500 500).isNone
#guard (ECM.ecmLevels (N (10000000019 * (10 ^ 30 + 57))) 0 1).map toNat == some 10000000019
-- nothing to find in a prime; even and tiny numbers are refused
#guard ECM.ecm (N (10 ^ 30 + 57)) 3 500 20000 == none
#guard ECM.ecm (N (2 * 1000003)) 3 500 20000 == none && ECM.ecm (N 3) 3 500 20000 == none

end Tests
