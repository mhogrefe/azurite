/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.QuadraticSieve.Sieve
public import Azurite.AzNat.AddMul
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# The quadratic sieve: parameters, factor base and polynomials

The parameters by size (`Params`, `paramsFor`), the multiplier and the factor base, and the
self-initializing polynomials (`makeA`, `polyOf`, `firstPositions`, `grayStep`).
-/

namespace Azurite.AzNat.QS

/-! ### Parameters -/

/-- The parameters of the sieve: the number of odd primes in the factor base, the half
length `M` of the interval, the bound for the large prime as a multiple of the largest prime
of the factor base, the slack of the threshold in bits, and the bound below which the primes
of the factor base are left out of the sieve (their expected contribution is taken off the
threshold instead), and for two large primes the number of bits by which their product may
exceed the bound for one (`0`: one large prime only). -/
structure Params where
  fbSize : Nat
  M : Nat
  lpMult : Nat := 200
  slack : Nat := 7
  skip : Nat := 30
  lp2Bits : Nat := 0
  /-- The primes `p` with `4 p c ≥ reQ (2 M + 1)` are found by sieving again, where `c` is
  the number of candidates of the polynomial (`candHits`; `0`: none are). -/
  reQ : Nat := 4

/-- The parameters for a number of `d` decimal digits.  Up to 56 digits from measurements
with self-initializing polynomials (`docs/factor_plan.md`): a short interval and a larger
factor base than for one polynomial per `A`; above that extrapolated. -/
def paramsFor (d : Nat) : Params :=
  if d ≤ 27 then { fbSize := 100, M := 5000, lpMult := 30, slack := 4 }
  else if d ≤ 33 then { fbSize := 200, M := 12000, lpMult := 30, slack := 4 }
  else if d ≤ 39 then { fbSize := 400, M := 15000, lpMult := 30, slack := 4 }
  else if d ≤ 45 then { fbSize := 700, M := 25000, lpMult := 30, slack := 4 }
  else if d ≤ 49 then { fbSize := 1200, M := 50000 }
  else if d ≤ 53 then { fbSize := 2000, M := 60000 }
  else if d ≤ 57 then { fbSize := 3000, M := 65000 }
  else if d ≤ 61 then { fbSize := 4000, M := 80000 }
  else if d ≤ 65 then { fbSize := 5500, M := 100000 }
  else if d ≤ 69 then { fbSize := 8000, M := 130000 }
  else if d ≤ 73 then { fbSize := 11000, M := 160000 }
  else if d ≤ 77 then { fbSize := 15000, M := 200000 }
  else if d ≤ 81 then { fbSize := 20000, M := 250000 }
  else if d ≤ 85 then { fbSize := 26000, M := 300000 }
  else if d ≤ 90 then { fbSize := 34000, M := 350000 }
  else { fbSize := 45000, M := 400000 }

/-- **The multiplier**: the `k` among some small squarefree numbers that makes the small
primes divide the values of the polynomials most often (the modified Knuth–Schroeppel
function, Silverman (18), with the usual contribution of `2`). -/
def multiplier (n : AzNat) : Nat := Id.run do
  let primes := ((primesUpTo 300).toList.drop 1)
  let residues := primes.map fun p => (n % ofNat p).toNat
  let n8 := (n % ofNat 8).toNat
  let mut best := 1
  let mut bestScore : Float := -1000
  for k in [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 23, 26, 29, 30, 31, 33, 35, 37,
      39, 41, 43, 47] do
    let mut score : Float := -0.5 * Float.log k.toFloat
    if k * n8 % 2 = 1 then
      score := score + (match k * n8 % 8 with
        | 1 => 2.0
        | 5 => 1.0
        | _ => 0.5) * Float.log 2
    for (p, r) in primes.zip residues do
      let kn := k * r % p
      if k % p = 0 then score := score + Float.log p.toFloat / p.toFloat
      else if kn ≠ 0 ∧ legendreSmall kn p = 1 then
        score := score + 2 * Float.log p.toFloat / p.toFloat
    if score > bestScore && k * n8 % 2 = 1 then
      best := k
      bestScore := score
  return best

/-- **The factor base** for `kn`: the first `size` odd primes `p` for which `kn` is a square
modulo `p` (or divisible by `p`), each with a square root of `kn` and `2^64 mod p`. -/
def factorBase (kn : AzNat) (size : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut fb : Array (Nat × Nat × Nat) := #[]
  for bound in [size * 30 + 1000, size * 60 + 5000, size * 200 + 100000] do
    fb := #[]
    for p in primesUpTo bound do
      if fb.size ≥ size then break
      if p = 2 then continue
      let a := (kn % ofNat p).toNat
      if a = 0 ∨ legendreSmall a p = 1 then
        fb := fb.push (p, sqrtModSmall a p, powModSmall 2 64 p)
    if fb.size ≥ size then break
  return fb

/-! ### Polynomials (self-initialization)

`Q(x) = A x² + 2 b x − C'` with `b² ≡ kn (mod A)` and `C' = (kn − b²)/A`, so that
`(A x + b)² = A Q(x) + kn`: with `H = A x + b`, `H² ≡ A Q(x) (mod n)`.  `A ≈ √(2 kn)/M` keeps
`|Q|` below about `M √(kn/2)` on `[−M, M]`.

`A` is a product of `s` primes `q₁, …, q_s` of the factor base (they enter the relation with
one more in their exponents).  With `B_l = γ_l A/q_l`, `γ_l = t_l (A/q_l)⁻¹ mod q_l` for a
root `t_l` of `kn` modulo `q_l`, every `b = ± B₁ ± ⋯ ± B_s` has `b² ≡ kn (mod A)`: one `A`
gives `2^(s−1)` polynomials.  They are gone through in Gray-code order, so that `b` changes by
one `± 2 B_l` at a time, and the roots of `Q` modulo a prime `p` of the factor base,
`(± t_p − b) A⁻¹`, change by `∓ 2 B_l A⁻¹ mod p`, a number computed once per `A`: changing
polynomial costs two additions per prime (S. Contini's self-initializing quadratic sieve,
after Pomerance, Smith and Tuler, and Alford and Pomerance). -/

/-- A polynomial: `A`, `b` as a sign (`true`: negative) and an absolute value, and `C'`. -/
structure Poly where
  A : AzNat
  bNeg : Bool
  b : AzNat
  C' : AzNat

/-- `a ^ e mod m` on `AzNat` for a one-word exponent. -/
def powModAz (a : AzNat) (e : Nat) (m : AzNat) : AzNat := Id.run do
  let mut r : AzNat := 1 % m
  let mut b := a % m
  let mut k := e
  for _ in [0:64] do
    if k = 0 then break
    if k % 2 = 1 then r := r * b % m
    b := b * b % m
    k := k / 2
  return r

/-- What depends only on `A`: the indices in the factor base of its primes, the `B_l`,
`A⁻¹ mod p` for every prime of the factor base (`0` for the primes of `A`), and
`2 B_l A⁻¹ mod p` for every `l` and `p`. -/
structure AData where
  A : AzNat
  aIdx : Array Nat
  Bs : Array AzNat
  ainv : Array Nat
  deltas : Array (Array Nat)

/-- **The data of an `A`** given by the indices of its primes; `none` if one of them divides
`kn`. -/
def makeA (fb : Array (Nat × Nat × Nat)) (aIdx : Array Nat) : Option AData := do
  let A := aIdx.foldl (fun acc j => acc * ofNat (fb[j]!).1) (1 : AzNat)
  let Bs ← aIdx.mapM fun j =>
    let (q, t, _) := fb[j]!
    let Aq := A / ofNat q
    let γ := t * powModSmall (modSmall Aq q) (q - 2) q % q
    if γ = 0 then none else some (Aq * ofNat (if 2 * γ > q then q - γ else γ))
  let ainv := fb.map fun (p, _, _) =>
    let a := modSmall A p
    if a = 0 then 0 else powModSmall a (p - 2) p
  let deltas := Bs.map fun B =>
    (fb.zip ainv).map fun ((p, _, _), ai) => 2 * modSmall B p % p * ai % p
  pure ⟨A, aIdx, Bs, ainv, deltas⟩

/-- The sum of two signed numbers (sign `true`: negative). -/
def addSigned (aNeg : Bool) (a : AzNat) (cNeg : Bool) (c : AzNat) : Bool × AzNat :=
  if aNeg == cNeg then (aNeg, a + c)
  else if c ≤ a then (aNeg, a - c)
  else (cNeg, c - a)

/-- The polynomial with this `A` and `b`. -/
def polyOf (kn A : AzNat) (bNeg : Bool) (b : AzNat) : Poly := ⟨A, bNeg, b, (kn - b * b) / A⟩

/-- The starting positions for the first polynomial of `A` (`b = B₁ + ⋯ + B_s`), in the array
for `[−M, M]`: `(± t − b) A⁻¹ + M mod p`; `(p, p)` for the primes of `A`. -/
def firstPositions (fb : Array (Nat × Nat × Nat)) (D : AData) (b : AzNat) (M : Nat) :
    Array Nat × Array Nat :=
  let both := (fb.zip D.ainv).map fun ((p, t, _), ai) =>
    if ai = 0 then (p, p)
    else
      let bm := modSmall b p
      (((t + p - bm) % p * ai + M) % p, ((2 * p - t - bm) % p * ai + M) % p)
  (both.map (·.1), both.map (·.2))

/-- The step from the `i`-th polynomial of `A` to the next (`i ≥ 1`): the index `l` of the
`B_l` that changes sign, and whether `2 B_l` is added (`true`) or subtracted. -/
def grayStep (i : Nat) : Nat × Bool := Id.run do
  -- `i = 2^l · odd`
  let mut l := 0
  let mut odd := i
  for _ in [0:64] do
    if odd % 2 = 1 then break
    odd := odd / 2
    l := l + 1
  -- the sign is `(−1)^⌈i / 2^(l+1)⌉ = (−1)^((odd + 1)/2)`
  return (l, (odd + 1) / 2 % 2 = 0)

/-- `Q(x)` for `x = i − M` as a sign (`true`: negative) and an absolute value. -/
def polyValue (P : Poly) (M i : Nat) : Bool × AzNat :=
  let xNeg := decide (i < M)
  let x := ofNat (if xNeg then M - i else i - M)
  let ax2 := P.A * x * x
  -- `2 b x` is added in one fused pass (`2x` is one limb), never formed
  let x2 := ofNat (2 * (if xNeg then M - i else i - M))
  let pos := if xNeg == P.bNeg then addMul ax2 P.b x2 else ax2
  let neg := if xNeg == P.bNeg then P.C' else addMul P.C' P.b x2
  if neg ≤ pos then (false, pos - neg) else (true, neg - pos)

/-- `H = A x + b mod n` for `x = i − M`. -/
def polyH (P : Poly) (n : AzNat) (M i : Nat) : AzNat :=
  let xNeg := decide (i < M)
  let ax := P.A * ofNat (if xNeg then M - i else i - M) % n
  let bm := P.b % n
  ((if xNeg then n - ax else ax) + (if P.bNeg then n - bm else bm)) % n

end Azurite.AzNat.QS
