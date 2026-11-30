/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Algorithm.PrimeSieve
import Azurite.AzNat.FactorWord
import Azurite.AzNat.Gcd
import Azurite.AzNat.InvMod
import Azurite.AzNat.Parity
import Azurite.AzNat.SqrtRem
import Azurite.AzNat.TrailingZeros
import Azurite.AzNat.RootInt
import Std.Data.HashMap
import Std.Data.HashSet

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
-/

namespace Azurite.AzNat.QS

/-- An unchecked write keeps the size. -/
theorem size_uset (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

/-- Add `v` at the positions `i, i + p, i + 2p, …` below `n`, which is at most the size of
the array (at most `steps` of them).  Indices and bound are machine words, and the bytes are
read and written unchecked. -/
def sieveAddGo (p : USize) (v : UInt8) (n : USize) :
    Nat → USize → (a : ByteArray) → n.toNat ≤ a.size → ByteArray
  | 0, _, a, _ => a
  | steps + 1, i, a, hn =>
    if h : i < n then
      have hi : i.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hn
      sieveAddGo p v n steps (i + p) (a.uset i (a.uget i hi + v) (by simpa using hi))
        (by rw [size_uset]; exact hn)
    else a

/-- Add `v` at the positions `i, i + p, i + 2p, …` below the size of the array (at most
`steps` of them). -/
def sieveAdd (p : USize) (v : UInt8) (steps : Nat) (i : USize) (a : ByteArray) : ByteArray :=
  if h : a.size < USize.size then
    sieveAddGo p v a.size.toUSize steps i a (by simp [Nat.mod_eq_of_lt h])
  else a

/-- **One polynomial**: for the `i`-th prime `ps[i]`, `i ≥ first`, add `logs[i]` at the
positions of the residue classes `r₁[i]` and `r₂[i]` (reduced modulo `ps[i]`; once if they
coincide; not at all if `r₁[i] ≥ ps[i]`, which marks a prime without classes). -/
def sievePoly (ps r₁ r₂ : Array Nat) (logs : ByteArray) (a : ByteArray) (first : Nat := 0) :
    ByteArray :=
  go a.size ps.size first a
where
  /-- The primes from the `i`-th on (at most `fuel` of them); written as a recursion so that
  a prime costs no allocation. -/
  go (len : Nat) : Nat → Nat → ByteArray → ByteArray
    | 0, _, a => a
    | fuel + 1, i, a =>
      if i < ps.size then
        let p := ps[i]!
        let x := r₁[i]!
        if x < p then
          let v := logs.get! i
          let a := sieveAdd p.toUSize v len x.toUSize a
          let y := r₂[i]!
          go len fuel (i + 1) (if y ≠ x then sieveAdd p.toUSize v len y.toUSize a else a)
        else go len fuel (i + 1) a
      else a

/-- The positions from `i` on (at most `steps` of them) whose value is at least `t`, added to
`acc`. -/
def scanGo (a : ByteArray) (t : UInt8) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | steps + 1, i, acc =>
    if i < a.size then scanGo a t steps (i + 1) (if a.get! i ≥ t then acc.push i else acc)
    else acc

/-- **The candidates**: the positions whose value is at least `t`. -/
def scan (a : ByteArray) (t : UInt8) : Array Nat := scanGo a t a.size 0 #[]

/-- The index `i + k` is in the array when `i + 15` is. -/
theorem idx_lt (a : ByteArray) (i k : USize) (c : Nat) (hk : k.toNat = c) (hc : c ≤ 15)
    (hi : i.toNat + 15 < a.size) : (i + k).toNat < a.size := by
  have h : (i + k).toNat ≤ i.toNat + k.toNat := by
    rw [USize.toNat_add]
    exact Nat.mod_le _ _
  omega

/-- The positions from `i` on, sixteen at a time while `i < lim` (at most `steps` times) and
then the rest, whose value is at least `128`, added to `acc`: a block is looked at byte by
byte only if the high bit is set somewhere in it.  Machine-word indices and unchecked
reads. -/
def scanHighGo (a : ByteArray) (lim : USize) (hl : lim.toNat + 15 ≤ a.size) :
    Nat → USize → Array Nat → Array Nat
  | 0, _, acc => acc
  | steps + 1, i, acc =>
    if h : i < lim then
      have hi : i.toNat + 15 < a.size := by
        have := USize.lt_iff_toNat_lt.mp h
        omega
      let o := a.uget i (by omega) |||
        a.uget (i + 1) (idx_lt a i 1 1 (by simp) (by omega) hi) |||
        a.uget (i + 2) (idx_lt a i 2 2 (by simp) (by omega) hi) |||
        a.uget (i + 3) (idx_lt a i 3 3 (by simp) (by omega) hi) |||
        a.uget (i + 4) (idx_lt a i 4 4 (by simp) (by omega) hi) |||
        a.uget (i + 5) (idx_lt a i 5 5 (by simp) (by omega) hi) |||
        a.uget (i + 6) (idx_lt a i 6 6 (by simp) (by omega) hi) |||
        a.uget (i + 7) (idx_lt a i 7 7 (by simp) (by omega) hi) |||
        a.uget (i + 8) (idx_lt a i 8 8 (by simp) (by omega) hi) |||
        a.uget (i + 9) (idx_lt a i 9 9 (by simp) (by omega) hi) |||
        a.uget (i + 10) (idx_lt a i 10 10 (by simp) (by omega) hi) |||
        a.uget (i + 11) (idx_lt a i 11 11 (by simp) (by omega) hi) |||
        a.uget (i + 12) (idx_lt a i 12 12 (by simp) (by omega) hi) |||
        a.uget (i + 13) (idx_lt a i 13 13 (by simp) (by omega) hi) |||
        a.uget (i + 14) (idx_lt a i 14 14 (by simp) (by omega) hi) |||
        a.uget (i + 15) (idx_lt a i 15 15 (by simp) (by omega) hi)
      scanHighGo a lim hl steps (i + 16)
        (if o ≥ 128 then scanGo a 128 16 i.toNat acc else acc)
    else scanGo a 128 16 i.toNat acc

/-- **The candidates** of an array that started at `128 − t` for the threshold `t`: the
positions whose value is at least `128`. -/
def scanHigh (a : ByteArray) : Array Nat :=
  if h : 16 ≤ a.size ∧ a.size < USize.size then
    scanHighGo a (a.size - 15).toUSize
      (by simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.2)]; omega)
      (a.size / 16 + 1) 0 #[]
  else scanGo a 128 a.size 0 #[]

/-- A byte array of `n` bytes `v`. -/
def filled (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    a := a.push v
  return a

/-- A byte array of `n` zeros. -/
def zeros (n : Nat) : ByteArray := filled n 0

/-- `a` with every byte that of `z` (at least as long; zeros, or the starting value), by
copying. -/
def clear (z a : ByteArray) : ByteArray := z.copySlice 0 a 0 a.size

/-! ### Arithmetic modulo small primes

Everything here is below `2^31`, so that products stay below `2^62` (unboxed `Nat`). -/

/-- `a ^ e mod p`. -/
def powModSmall (a e p : Nat) : Nat := go 64 (a % p) e (1 % p)
where
  /-- `r · b ^ k mod p`, bit by bit of `k` (a recursion on small numbers: no allocation). -/
  go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, r => r
    | fuel + 1, b, k, r =>
      if k = 0 then r else go fuel (b * b % p) (k / 2) (if k % 2 = 1 then r * b % p else r)

/-- `a mod p` for a `p` below `2^32`, in machine words: half a limb at a time from the top. -/
def modSmall (a : AzNat) (p : Nat) : Nat := (go p.toUInt64 a.limbs.size 0).toNat
where
  /-- The remainder of `r · 2^(64 i)` plus the lowest `i` limbs. -/
  go (p : UInt64) : Nat → UInt64 → UInt64
    | 0, r => r
    | i + 1, r =>
      let w := a.limbs[i]!
      let r := ((r <<< 32) ||| (w >>> 32)) % p
      go p i (((r <<< 32) ||| (w &&& 0xFFFFFFFF)) % p)

/-- The Legendre symbol of `a` modulo an odd prime `p`, as `0`, `1`, or `p − 1`. -/
def legendreSmall (a p : Nat) : Nat := powModSmall a ((p - 1) / 2) p

/-- A square root of `a` modulo an odd prime `p` (Tonelli–Shanks); `a` a square. -/
def sqrtModSmall (a p : Nat) : Nat := Id.run do
  let a := a % p
  if a = 0 then return 0
  if p % 4 = 3 then return powModSmall a ((p + 1) / 4) p
  -- `p − 1 = 2^s q`
  let mut q := p - 1
  let mut s := 0
  for _ in [0:64] do
    if q % 2 = 1 then break
    q := q / 2
    s := s + 1
  -- a non-residue
  let mut z := 2
  for _ in [0:p] do
    if legendreSmall z p = p - 1 then break
    z := z + 1
  let mut m := s
  let mut c := powModSmall z q p
  let mut t := powModSmall a q p
  let mut r := powModSmall a ((q + 1) / 2) p
  for _ in [0:64] do
    if t = 1 then break
    -- the least `i` with `t^(2^i) = 1`
    let mut i := 0
    let mut u := t
    for _ in [0:m] do
      if u = 1 then break
      u := u * u % p
      i := i + 1
    let b := powModSmall c (2 ^ (m - i - 1)) p
    m := i
    c := b * b % p
    t := t * c % p
    r := r * b % p
  return r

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
  let bx2 := ofNat 2 * P.b * x
  let pos := if xNeg == P.bNeg then ax2 + bx2 else ax2
  let neg := if xNeg == P.bNeg then P.C' else P.C' + bx2
  if neg ≤ pos then (false, pos - neg) else (true, neg - pos)

/-- `H = A x + b mod n` for `x = i − M`. -/
def polyH (P : Poly) (n : AzNat) (M i : Nat) : AzNat :=
  let xNeg := decide (i < M)
  let ax := P.A * ofNat (if xNeg then M - i else i - M) % n
  let bm := P.b % n
  ((if xNeg then n - ax else ax) + (if P.bNeg then n - bm else bm)) % n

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

/-! ### Linear algebra over the field with two elements

Rows are bit vectors, sixty bits to a small natural number (which, unlike a `UInt64` in an
array, is not a heap object, so that adding two rows allocates nothing but the result): the
parities of the exponents, and beside them the set of relations the row is a sum of. -/

/-- A bit vector of `bits` zeros. -/
def bitZeros (bits : Nat) : Array Nat := Array.replicate (bits / 60 + 1) 0

/-- Flip a bit. -/
def bitFlip (a : Array Nat) (i : Nat) : Array Nat :=
  a.modify (i / 60) (· ^^^ (1 <<< (i % 60)))

/-- Is the bit set? -/
def bitTest (a : Array Nat) (i : Nat) : Bool :=
  (a.getD (i / 60) 0 >>> (i % 60)) % 2 == 1

/-- `a` with its lowest `k` entries added to those of `b` (in place when `a` is not
shared). -/
def xorLow (b : Array Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | k + 1, a => xorLow b k (a.set! k (a[k]! ^^^ b[k]!))

/-- The highest set bit among the lowest `k` entries, if any. -/
def bitHighestBelow (a : Array Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    let x := a[k]!
    if x ≠ 0 then some (60 * k + Nat.log2 x) else bitHighestBelow a k

/-- **Reduce a row** by the pivots, from its highest column down (it is zero from entry `k`
on; at most `fuel` pivots): the column where it becomes a new pivot (`none` if it becomes
zero), the reduced row and its history, of which only the lowest `hw` entries can be set.
Only the entries that can be set are added. -/
def reduce (pivots : Array (Option (Array Nat × Array Nat))) (hw : Nat) :
    Nat → Nat → Array Nat → Array Nat → Option Nat × Array Nat × Array Nat
  | 0, _, row, hist => (none, row, hist)
  | fuel + 1, k, row, hist =>
    match bitHighestBelow row k with
    | none => (none, row, hist)
    | some c =>
      match pivots.getD c none with
      | some (prow, phist) =>
        reduce pivots hw fuel (c / 60 + 1) (xorLow prow (c / 60 + 1) row) (xorLow phist hw hist)
      | none => (some c, row, hist)

/-- **Dependencies**: for the parity rows `rows` (over `cols` columns), sets of rows (as bit
vectors) whose sum is zero.  Each row is reduced by the pivots found so far, from its
highest column down; a row that becomes zero gives a dependency.  The high columns are the
large primes, which few relations contain: most rows become a pivot at once, and the rows
stay sparse for long. -/
def dependencies (rows : Array (Array Nat)) (cols : Nat) : Array (Array Nat) := Id.run do
  let mut pivots : Array (Option (Array Nat × Array Nat)) := Array.replicate cols none
  let mut deps : Array (Array Nat) := #[]
  for r in [0:rows.size] do
    let row := rows[r]!
    let (c, row, hist) :=
      reduce pivots (r / 60 + 1) (cols + 1) row.size row (bitFlip (bitZeros rows.size) r)
    match c with
    | none => if row.all (· == 0) then deps := deps.push hist
    | some c => pivots := pivots.set! c (some (row, hist))
  return deps

/-- **A divisor from a dependency**: `X = ∏ H`, `Y = ∏ p^(e/2)` over the relations of the
set, and `gcd(X − Y, n)`. -/
def fromDependency (fb : Array (Nat × Nat × Nat)) (n : AzNat) (rels : Array Rel)
    (dep : Array Nat) : Option AzNat := Id.run do
  let mut x : AzNat := 1 % n
  let mut y : AzNat := 1 % n
  let mut exps : Array Nat := Array.replicate (fb.size + 2) 0
  for r in [0:rels.size] do
    if bitTest dep r then
      let rel := rels[r]!
      x := x * rel.h % n
      if rel.lp != 1 then y := y * rel.lp % n
      for (c, e) in rel.exps do
        exps := exps.modify c (· + e)
  for c in [1:exps.size] do
    let e := exps[c]!
    if e % 2 = 1 then return none
    if e > 0 then y := y * powModAz (ofNat (columnPrime fb c)) (e / 2) n % n
  let g := gcd ((x + n - y) % n) n
  if g = 1 || g = n then none else some g

/-- The parity row of a relation. -/
def parityRow (cols : Nat) (r : Rel) : Array Nat :=
  r.exps.foldl (fun row (c, e) => if e % 2 = 1 then bitFlip row c else row) (bitZeros cols)

/-- The columns of a relation with an odd exponent in all. -/
def oddColumns (r : Rel) : Array Nat :=
  r.exps.foldl (fun acc (c, e) =>
    if e % 2 = 1 then (if acc.contains c then acc.erase c else acc.push c) else acc) #[]

/-- **Singletons removed**: the relations (by index) that are left when those with a column
that is odd in no other relation are taken out, again and again: such a relation can be in
no dependency.  `odd` lists the odd columns of every relation. -/
def withoutSingletons (cols : Nat) (odd : Array (Array Nat)) : Array Nat := Id.run do
  let mut active : Array Nat := Array.range odd.size
  for _ in [0:odd.size + 1] do
    let mut count : Array Nat := Array.replicate cols 0
    for r in active do
      for c in odd[r]! do
        count := count.modify c (· + 1)
    let keep := active.filter fun r => odd[r]!.all fun c => count[c]! ≥ 2
    if keep.size = active.size then break
    active := keep
  return active

/-- **A divisor from the relations**, if some dependency gives one.  The relations that can
be in no dependency are removed first, the columns that are left are numbered anew, and of
the relations only a few more than there are columns are kept: the elimination is cubic in
these numbers. -/
def solve (fb : Array (Nat × Nat × Nat)) (n : AzNat) (rels : Array Rel) : Option AzNat :=
  Id.run do
    let cols := fb.size + 2
    let odd := rels.map oddColumns
    let kept := withoutSingletons cols odd
    -- the columns in use, in their order
    let mut index : Array Nat := Array.replicate cols cols
    for r in kept do
      for c in odd[r]! do
        index := index.set! c 0
    let mut used := 0
    for c in [0:cols] do
      if index[c]! = 0 then
        index := index.set! c used
        used := used + 1
    let kept := kept.extract 0 (used + 40)
    let rows := kept.map fun r =>
      odd[r]!.foldl (fun row c => bitFlip row index[c]!) (bitZeros used)
    let deps := dependencies rows used
    let sub := kept.map (rels[·]!)
    return deps.toList.findSome? fun d => fromDependency fb n sub d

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
