/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Kronecker
public import Azurite.AzNat.KroneckerBits
public import Azurite.AzNat.Square

@[expose] public section

/-!
# Kronecker multiplication with blocks of bits

`mulKroneckerBitsNat` and `mulKroneckerBitsInt` are `mulKroneckerNat` and `mulKroneckerInt`
with blocks of `b` bits instead of whole limbs: for coefficients of `s₁` and `s₂` bits and `n`
coefficients in all, `b = s₁ + s₂ + log₂ n + 1` (one more bit for signed coefficients), where
the limb versions take `64 (⌈s₁/64⌉ + ⌈s₂/64⌉ + 1)` bits.  A square (`p = q`) packs once and
squares the packed number.  Correctness: `Equiv/KroneckerBits.lean`.
-/

namespace Azurite.AzPolynomial

/-- **Multiplication over `AzNat` by Kronecker substitution with `b`-bit blocks.** -/
def mulKroneckerBitsNat (p q : AzPolynomial AzNat) : AzPolynomial AzNat :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let b := AzNat.maxSize p.coeffs + AzNat.maxSize q.coeffs +
      (p.coeffs.size + q.coeffs.size).log2 + 1
    let x := if p = q then AzNat.square (AzNat.packBits b p.coeffs)
      else AzNat.packBits b p.coeffs * AzNat.packBits b q.coeffs
    normalize <| Array.ofFn fun (k : Fin (p.coeffs.size + q.coeffs.size - 1)) =>
      x.getBits (b * k.val) (b * k.val + b)

/-- `∑ aᵢ 2^(b i)` for signed coefficients, as the difference of two packed numbers. -/
def packBitsInt (b : Nat) (a : Array AzInt) : AzInt :=
  (AzNat.packBits b (posParts a)).toAzInt - (AzNat.packBits b (negParts a)).toAzInt

/-- **Multiplication over `AzInt` by Kronecker substitution with `b`-bit blocks.**  Adding
`2^(b - 1)` to every block of the product makes the blocks nonnegative. -/
def mulKroneckerBitsInt (p q : AzPolynomial AzInt) : AzPolynomial AzInt :=
  if p.coeffs.size == 0 || q.coeffs.size == 0 then 0
  else
    let n := p.coeffs.size + q.coeffs.size
    let b := AzNat.maxSize (p.coeffs.map (·.abs)) + AzNat.maxSize (q.coeffs.map (·.abs)) +
      n.log2 + 2
    let half := AzNat.pow2 (b - 1)
    let off := AzNat.packBits b (Array.replicate (n - 1) half)
    let prod : AzInt := if p = q then (AzNat.square (packBitsInt b p.coeffs).abs).toAzInt
      else packBitsInt b p.coeffs * packBitsInt b q.coeffs
    let y := (prod + off.toAzInt).abs
    normalize <| Array.ofFn fun (k : Fin (n - 1)) =>
      (y.getBits (b * k.val) (b * k.val + b)).toAzInt - half.toAzInt

/-! ### Bits or limbs

Measured 2026-12-11 (`benchmark poly_kronecker_bits 1 "maxlen:4096"`, lengths 16–4096): with
coefficients of at most four limbs the blocks of bits are faster than whole limbs everywhere
(1.3–10 times with 8- to 200-bit coefficients, squares included); with 16-limb coefficients the
two are within 10 %, whole limbs ahead from 1024 coefficients on. -/

/-- Blocks of bits rather than whole limbs: coefficients of at most 8 limbs. -/
def useBitsNat (p q : AzPolynomial AzNat) : Bool :=
  decide (max (AzNat.maxLimbs p.coeffs) (AzNat.maxLimbs q.coeffs) ≤ 8)

/-- Blocks of bits rather than whole limbs: coefficients of at most 8 limbs. -/
def useBitsInt (p q : AzPolynomial AzInt) : Bool :=
  decide (max (AzNat.maxLimbs (p.coeffs.map (·.abs))) (AzNat.maxLimbs (q.coeffs.map (·.abs))) ≤ 8)

end Azurite.AzPolynomial
