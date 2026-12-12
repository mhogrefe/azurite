/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Mul
public import Azurite.AzZMod.Instances
public import Azurite.AzNat.Kronecker
public import Azurite.AzNat.Kronecker2
public import Azurite.AzNat.BlockRem
public import Azurite.AzNat.LogBase2
public import Azurite.AzNat.Instances
public import Azurite.AzNat.Pow2
public import Azurite.AzInt.Instances
public import Azurite.AzInt.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# Polynomial multiplication over `ℤ/m` by Kronecker substitution

`mulKronecker p q` packs the residues of each factor into one number, `w` limbs apart
(`AzNat.kroneckerPack`), multiplies the two numbers with `AzNat`'s multiplication and reads
the coefficients of the product back, reducing each modulo `m`.  The width `w` is chosen so
that a coefficient of the product of the lifts — a sum of at most `min (len p) (len q)`
products of residues — stays below `2^(64 w)`.  One large product instead of
`len p · len q` modular ones; correctness is `Equiv/Kronecker.lean`.
-/

namespace Azurite.AzPolynomial

/-- Limbs per coefficient for a product with `n` coefficients in all in the two factors:
`2^(64 w) > n · m²`. -/
def kroneckerWidth (m : AzNat) (n : Nat) : Nat :=
  (2 * m.size + n.log2 + 1 + 63) / 64

/-- The `cnt` blocks of `w` limbs of `x` from limb `off` on, each extracted and reduced. -/
def blockReduceSlow (m : AzNat) [NeZero m.toNat] (w off cnt : Nat) (x : Array UInt64) :
    Array (AzZMod m) :=
  Array.ofFn fun (j : Fin cnt) =>
    AzZMod.ofAzNat m (AzNat.ofLimbs (x.extract (off + j.val * w) (off + j.val * w + w)))

/-- **The blocks of a limb array modulo `m`**: the `cnt` blocks of `w` limbs of `x` from limb
`off` on.  For a one-limb `m` by the one-limb division on the limbs themselves
(`AzNat.blockRemsMod`); else block by block.  (Two prepared-divisor readers for longer
moduli were measured on 2026-11-25 and removed: at most 5 % on products, nothing on modular
powers; see `docs/module_map.md`.) -/
def blockReduce (m : AzNat) [NeZero m.toNat] (w off cnt : Nat) (x : Array UInt64) :
    Array (AzZMod m) :=
  if h1 : m.limbs.size = 1 then
    AzNat.blockRemsMod m h1 (fun c hc => (⟨c, hc⟩ : AzZMod m)) w off cnt x
  else blockReduceSlow m w off cnt x

/-- **The coefficients of a packed product**: the `n` blocks of `w` limbs of `x`, reduced
modulo `m` (`blockReduce`). -/
def kroneckerRead (m : AzNat) [NeZero m.toNat] (w n : Nat) (x : AzNat) : Array (AzZMod m) :=
  blockReduce m w 0 n x.limbs

/-- **The coefficients of a two-point product**: the `k`-th is the block of `2 w` limbs at limb
`k w` of `xe` (`k` even) or `xo` (`k` odd), reduced modulo `m`. -/
def kroneckerRead2 (m : AzNat) [NeZero m.toNat] (w n : Nat) (xe xo : AzNat) :
    Array (AzZMod m) :=
  let es := blockReduce m (2 * w) 0 ((n + 1) / 2) xe.limbs
  let os := blockReduce m (2 * w) w (n / 2) xo.limbs
  Array.ofFn fun (k : Fin n) =>
    if k.val % 2 = 0 then es[k.val / 2]?.getD 0 else os[k.val / 2]?.getD 0

/-- **Multiplication over `ℤ/m` by Kronecker substitution.**  A square (`p = q`) packs once and
squares the packed number. -/
def mulKronecker {m : AzNat} [NeZero m.toNat] (p q : AzPolynomial (AzZMod m)) :
    AzPolynomial (AzZMod m) :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let w := kroneckerWidth m (p.coeffs.size + q.coeffs.size)
    let a := AzNat.kroneckerPack w (p.coeffs.map (·.val))
    let x := if p = q then AzNat.square a
      else a * AzNat.kroneckerPack w (q.coeffs.map (·.val))
    normalize (kroneckerRead m w (p.coeffs.size + q.coeffs.size - 1) x)

/-- **Multiplication over `ℤ/m` by Kronecker substitution at two points**, `2^(64 w)` and
`−2^(64 w)` for `w` half the width of `mulKronecker` (rounded up): two products of numbers of
`len · w` limbs instead of one of numbers of `len · 2w` limbs.  A square (`p = q`) evaluates
once and squares the two values. -/
def mulKronecker2 {m : AzNat} [NeZero m.toNat] (p q : AzPolynomial (AzZMod m)) :
    AzPolynomial (AzZMod m) :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let w := (kroneckerWidth m (p.coeffs.size + q.coeffs.size) + 1) / 2
    let a := AzNat.kroneckerEvalPair w (p.coeffs.map (·.val))
    let uv : AzNat × AzInt :=
      if p = q then (AzNat.square a.1, (AzNat.square a.2.abs).toAzInt)
      else
        let b := AzNat.kroneckerEvalPair w (q.coeffs.map (·.val))
        (a.1 * b.1, a.2 * b.2)
    let h := AzNat.kroneckerHalves uv.1 uv.2
    normalize (kroneckerRead2 m w (p.coeffs.size + q.coeffs.size - 1) h.1 h.2)

/-- Use the two-point product: the width `w` of the one-point product is even or at least 7
(so that two products at half the width, rounded up, are cheaper than one), the shorter
factor has at least three coefficients and at least `64 / w`, and the longer one at most
`12000 / w`.  Measured with `benchmark poly_kronecker 100 "two:1"` (2026-11-25): below 64
limbs in the shorter packed factor the extra additions cost more than the products save;
from there on the two-point product takes 0.75–0.93 of the time (0.75–0.8 for even `w` from
128 limbs on); above 12000 limbs, where the product of the packed numbers is close to the
range of the FFT, it loses again. -/
def useKronecker2 {m : AzNat} [NeZero m.toNat] (p q : AzPolynomial (AzZMod m)) : Bool :=
  let w := kroneckerWidth m (p.coeffs.size + q.coeffs.size)
  let lo := min p.coeffs.size q.coeffs.size
  let hi := max p.coeffs.size q.coeffs.size
  (w % 2 == 0 || decide (7 ≤ w)) && decide (3 ≤ lo) && decide (64 ≤ lo * w) &&
    decide (hi * w ≤ 12000)

/-! ### Natural-number coefficients

The width comes from the data: with `s₁`, `s₂` the largest limb counts of the coefficients, a
coefficient of the product is below `n · 2^(64 (s₁ + s₂))`. -/

/-- **Multiplication over `AzNat` by Kronecker substitution.** -/
def mulKroneckerNat (p q : AzPolynomial AzNat) : AzPolynomial AzNat :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let w := AzNat.maxLimbs p.coeffs + AzNat.maxLimbs q.coeffs +
      ((p.coeffs.size + q.coeffs.size).log2 + 1 + 63) / 64
    let x := AzNat.kroneckerPack w p.coeffs * AzNat.kroneckerPack w q.coeffs
    normalize <| Array.ofFn fun (k : Fin (p.coeffs.size + q.coeffs.size - 1)) =>
      AzNat.kroneckerCoeff w x k.val

/-! ### Integer coefficients

A polynomial with signed coefficients is packed as the difference of two packed numbers (its
positive and its negative coefficients), so that the product of the two signed numbers is
the value of the product at `2^(64 w)`.  Adding `∑ₖ 2^(64 w − 1) · 2^(64 w k)` makes every
block nonnegative; each coefficient is its block minus `2^(64 w − 1)`. -/

/-- The nonnegative coefficients (zero in place of the others). -/
def posParts (a : Array AzInt) : Array AzNat :=
  a.map fun c => if c.sign then c.abs else 0

/-- The absolute values of the negative coefficients (zero in place of the others). -/
def negParts (a : Array AzInt) : Array AzNat :=
  a.map fun c => if c.sign then 0 else c.abs

/-- `∑ aᵢ · 2^(64 w i)` for signed coefficients of absolute value below `2^(64 w)`. -/
def kroneckerPackInt (w : Nat) (a : Array AzInt) : AzInt :=
  (AzNat.kroneckerPack w (posParts a)).toAzInt - (AzNat.kroneckerPack w (negParts a)).toAzInt

/-- **Multiplication over `AzInt` by Kronecker substitution.**  A square (`p = q`) packs once
and squares the packed number. -/
def mulKroneckerInt (p q : AzPolynomial AzInt) : AzPolynomial AzInt :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let w := AzNat.maxLimbs (p.coeffs.map (·.abs)) + AzNat.maxLimbs (q.coeffs.map (·.abs)) +
      ((p.coeffs.size + q.coeffs.size).log2 + 2 + 63) / 64
    let half := AzNat.pow2 (64 * w - 1)
    let off := AzNat.kroneckerPack w (Array.replicate (p.coeffs.size + q.coeffs.size - 1) half)
    let prod : AzInt := if p = q then (AzNat.square (kroneckerPackInt w p.coeffs).abs).toAzInt
      else kroneckerPackInt w p.coeffs * kroneckerPackInt w q.coeffs
    let y := (prod + off.toAzInt).abs
    normalize <| Array.ofFn fun (k : Fin (p.coeffs.size + q.coeffs.size - 1)) =>
      (AzNat.kroneckerCoeff w y k.val).toAzInt - half.toAzInt

/-! ### When to use it

Measured with `benchmark poly_kronecker` (2026-11-23).  Over `AzZMod m` the reductions of
the schoolbook product dominate and Kronecker wins from three coefficients on at every
modulus size.  Over `AzInt` and `AzNat` there is nothing to save but the multiplications,
so it wins only when the factors are long compared with their coefficients, and only when
the coefficients are of similar size (the width is set by the largest). -/

/-- Half of the blocks or more are filled: `2 · (total limbs) ≥ len · s`. -/
def kroneckerDense (a : Array AzNat) (s : Nat) : Bool :=
  decide (a.size * s ≤ 2 * AzNat.sumLimbs a)

/-- Use Kronecker substitution over `AzNat`: the shorter factor has at least `4 s + 4`
coefficients, for `s` the largest limb count, and both factors are dense. -/
def useKroneckerNat (p q : AzPolynomial AzNat) : Bool :=
  let s := max (AzNat.maxLimbs p.coeffs) (AzNat.maxLimbs q.coeffs)
  decide (4 * s + 4 ≤ min p.coeffs.size q.coeffs.size) &&
    kroneckerDense p.coeffs s && kroneckerDense q.coeffs s

/-- Use Kronecker substitution over `AzInt`: the shorter factor has at least `8 s`
coefficients (`16 s` above four limbs), for `s ≥ 1` the largest limb count, and both factors
are dense.  Measured 2026-12-11 with 16-limb coefficients: Karatsuba is 1.3 times faster at 64
coefficients, the two are even at 256, Kronecker is 1.9 times faster at 1024 and 3.3 times at
4096. -/
def useKroneckerInt (p q : AzPolynomial AzInt) : Bool :=
  let a := p.coeffs.map (·.abs)
  let b := q.coeffs.map (·.abs)
  let s := max (AzNat.maxLimbs a) (AzNat.maxLimbs b)
  decide (1 ≤ s) && decide ((if s ≤ 4 then 8 else 16) * s ≤ min a.size b.size) &&
    kroneckerDense a s && kroneckerDense b s

end Azurite.AzPolynomial
