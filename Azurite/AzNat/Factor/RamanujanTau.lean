/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor
public import Azurite.AzNat.DivExact
public import Azurite.AzNat.Pow
public import Azurite.AzInt.Instances
public import Azurite.AzPolynomial.FastMul
public import Azurite.AzPolynomial.Truncate
public import Azurite.AzPolynomial.KroneckerBits

@[expose] public section

/-!
# Ramanujan's tau function

`Δ(q) = q ∏ (1 - q ^ k) ^ 24 = ∑ τ(n) q ^ n`.

**The series** (FLINT's `arith_ramanujan_tau_series`). By Jacobi's identity
`∏ (1 - q ^ k) ^ 3 = ∑_{k ≥ 0} (-1) ^ k (2k + 1) q ^ (k (k + 1) / 2)`,
`Δ(q) = q (∑_{k ≥ 0} (-1) ^ k (2k + 1) q ^ (k (k + 1) / 2)) ^ 8`. `ramanujanTauSeries len`
squares the sparse series directly (`jacobiSquare`, about `2 len` products of small numbers),
then squares twice as polynomials over `AzInt` by Kronecker substitution with blocks of bits
(`mulKroneckerBitsInt`, called directly: the coefficients range from a few bits to several
limbs, which the general dispatcher's density test rejects), everything cut to `len - 1` terms.

`ramanujanTauSeriesEisenstein len` is a second method: from `1728 Δ = E₄ ^ 3 - E₆ ^ 2`, with
`S₃ = ∑ σ₃(n) q ^ n`, `S₅ = ∑ σ₅(n) q ^ n`,

  `∑ τ(n) q ^ n = (5 S₃ + 7 S₅) / 12 + 100 S₃ ^ 2 + 8000 S₃ ^ 3 - 147 S₅ ^ 2`,

with `σ₃`, `σ₅` from a divisor sieve (`sigmaTable`) and three Kronecker products over `AzNat`.

**One value.** `τ` is multiplicative, and `τ(p ^ (e + 2)) = τ(p) τ(p ^ (e + 1)) - p ^ 11 τ(p ^ e)`
for primes `p` (Mordell). So `ramanujanTauOfFactor f` takes the series up to the largest prime
of `f`, reads `τ(p)` for each prime and runs the recurrence (`ramanujanTauPrimePow`), and
`ramanujanTau n` does this for `f = factor n`; `τ(0) = 0`.

Correctness (`toInt_ramanujanTau`, `toInt_ramanujanTauOfFactor`, `coeff_ramanujanTauSeries`,
`coeff_ramanujanTauSeriesEisenstein`,
against `Azurite.RamanujanTau.ramanujanTau`, the q-expansion of Mathlib's `Δ`):
`Azurite/AzNat/Equiv/Factor/RamanujanTau.lean`.
-/

namespace Azurite.AzNat

/-- Adds `v` to the entries at `m, m + d, m + 2d, …` (`cnt` indices; those past the end are
skipped). -/
def addEvery (d : Nat) (v : AzNat) : Nat → Nat → Array AzNat → Array AzNat
  | 0, _, a => a
  | cnt + 1, m, a => addEvery d v cnt (m + d) (a.modify m (· + v))

/-- For `cnt` values `d = D, D + 1, …`, adds `d ^ k` at the positive multiples of `d` below the
size of the array. -/
def sigmaSieve (k : Nat) : Nat → Nat → Array AzNat → Array AzNat
  | 0, _, a => a
  | cnt + 1, d, a => sigmaSieve k cnt (d + 1) (addEvery d (pow (ofNat d) k) ((a.size - 1) / d) d a)

/-- `σ_k(n)` for `n < len` (`σ_k(0) = 0`), by a sieve over the divisors. -/
def sigmaTable (k len : Nat) : Array AzNat :=
  sigmaSieve k (len - 1) 1 (Array.replicate len 0)

/-- `τ(n)` for `n < len`:
`(5 σ₃(n) + 7 σ₅(n)) / 12 + 100 (S₃ ^ 2)ₙ + 8000 (S₃ ^ 3)ₙ - 147 (S₅ ^ 2)ₙ`. -/
def ramanujanTauCoeffsEisenstein (len : Nat) : Array AzInt :=
  let s3 := sigmaTable 3 len
  let s5 := sigmaTable 5 len
  let p3 := AzPolynomial.normalize s3
  let p5 := AzPolynomial.normalize s5
  let q2 := AzPolynomial.truncate (len - 1) (AzPolynomial.mulKroneckerBitsNat p3 p3)
  let q3 := AzPolynomial.mulKroneckerBitsNat p3 q2
  let r2 := AzPolynomial.mulKroneckerBitsNat p5 p5
  Array.ofFn fun i : Fin len =>
    let a := divExact (5 * (s3[i.1]?).getD 0 + 7 * (s5[i.1]?).getD 0) 12
    (a + 100 * q2.coeff i + 8000 * q3.coeff i).toAzInt - (147 * r2.coeff i).toAzInt

/-- The series cut to `len` terms by `ramanujanTauCoeffsEisenstein`: the polynomial
`∑_{n < len} τ(n) x ^ n`. -/
def ramanujanTauSeriesEisenstein (len : Nat) : AzPolynomial AzInt :=
  AzPolynomial.normalize (ramanujanTauCoeffsEisenstein len)

/-- `k (k + 1) / 2`. -/
def triangle (k : Nat) : Nat := k * (k + 1) / 2

/-- `(-1) ^ k (2k + 1)`, the coefficient of `q ^ (k (k + 1) / 2)` in Jacobi's series. -/
def jacobiCoeff (k : Nat) : AzInt :=
  if k % 2 = 0 then ((2 * k + 1 : Nat) : AzInt) else -((2 * k + 1 : Nat) : AzInt)

/-- Adds `c · jacobiCoeff j` at index `t + triangle j` for `j < cnt` (past the end: skipped). -/
def jacobiSqRow (t : Nat) (c : AzInt) : Nat → Array AzInt → Array AzInt
  | 0, a => a
  | j + 1, a => jacobiSqRow t c j (a.modify (t + triangle j) (· + c * jacobiCoeff j))

/-- Adds `jacobiCoeff i · jacobiCoeff j` at `triangle i + triangle j` for `i < cnt`, `j < K`. -/
def jacobiSqLoop (K : Nat) : Nat → Array AzInt → Array AzInt
  | 0, a => a
  | i + 1, a => jacobiSqLoop K i (jacobiSqRow (triangle i) (jacobiCoeff i) K a)

/-- The square of Jacobi's series `∑_{k < K} (-1) ^ k (2k + 1) q ^ (k (k + 1) / 2)` below degree
`L`, computed directly from its `K` nonzero terms. -/
def jacobiSquare (L K : Nat) : Array AzInt :=
  jacobiSqLoop K K (Array.replicate L 0)

/-- `τ(n)` for `n < len`, by Jacobi's identity
`Δ(q) = q (∑_{k ≥ 0} (-1) ^ k (2k + 1) q ^ (k (k + 1) / 2)) ^ 8`: the square of the sparse series
directly, then two squarings, all cut to `len - 1` terms. -/
def ramanujanTauCoeffs (len : Nat) : Array AzInt :=
  let L := len - 1
  let K := Nat.sqrt (2 * L) + 1
  let p2 := AzPolynomial.normalize (jacobiSquare L K)
  let p4 := AzPolynomial.truncate (L - 1) (AzPolynomial.mulKroneckerBitsInt p2 p2)
  let p8 := AzPolynomial.mulKroneckerBitsInt p4 p4
  Array.ofFn fun i : Fin len => if i.1 = 0 then 0 else p8.coeff (i.1 - 1)

/-- **The series of Ramanujan's tau function**, cut to `len` terms: the polynomial
`∑_{n < len} τ(n) x ^ n` (FLINT's `arith_ramanujan_tau_series`), by Jacobi's identity. -/
def ramanujanTauSeries (len : Nat) : AzPolynomial AzInt :=
  AzPolynomial.normalize (ramanujanTauCoeffs len)

/-- The recurrence `u_{i+2} = t u_{i+1} - c u_i`, run `i` steps from `(u, u')`. -/
def tauPrimePowLoop (t c : AzInt) : Nat → AzInt → AzInt → AzInt
  | 0, u, _ => u
  | i + 1, u, u' => tauPrimePowLoop t c i u' (t * u' - c * u)

/-- `τ(p ^ e)` from `t = τ(p)`, for a prime `p`: `u₀ = 1`, `u₁ = t`,
`u_{i+2} = t u_{i+1} - p ^ 11 u_i`. -/
def ramanujanTauPrimePow (p : AzNat) (t : AzInt) (e : Nat) : AzInt :=
  tauPrimePowLoop t (pow p 11).toAzInt e 1 t

/-- **Ramanujan's tau function from a factorization**: `∏ τ(p ^ e)` over the pairs `(p, e)` of
`f`, with `τ(p)` read from `ramanujanTauCoeffs` up to the largest `p`. For `f = factor n` with
`n ≠ 0` this is `τ(n)`; `[]` gives `1`. -/
def ramanujanTauOfFactor (f : List (AzNat × Nat)) : AzInt :=
  let s := ramanujanTauCoeffs (f.foldl (fun m pe => max m pe.1.toNat) 0 + 1)
  f.foldl (fun acc pe => acc * ramanujanTauPrimePow pe.1 ((s[pe.1.toNat]?).getD 0) pe.2) 1

/-- **Ramanujan's tau function** `τ(n)`, the `n`th coefficient of `q ∏ (1 - q ^ k) ^ 24`;
`τ(0) = 0`. -/
def ramanujanTau (n : AzNat) : AzInt :=
  if n.size = 0 then 0 else ramanujanTauOfFactor (factor n)

end Azurite.AzNat
