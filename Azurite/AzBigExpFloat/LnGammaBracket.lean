/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.LnEncl
public import Azurite.AzBigExpFloat.Ziv
public import Azurite.AzBigExpFloat.Conversion
public import Azurite.AzNat.Combinatorics.TangentNumbers

@[expose] public section

/-!
## The bracket of `ln Γ(x)` for `x > 0`

Stirling's series (DLMF 5.11.1) with the argument shifted to where it converges fast:

  `ln Γ(x) = ln Γ(y) − ln (x (x+1) ⋯ (x+δ−1))`,   `y = x + δ`,
  `ln Γ(y) = (y − ½) ln y − y + ½ ln (2π) + ∑_{k=1}^{n−1} (−1)^(k+1) a_k / y^(2k−1) + r`,

`a_k = T_k / ((2k−1) (4^(2k) − 2^(2k)))` with the tangent numbers `T_k`
(`AzNat.tangentNumbers`), and the remainder `r` between `0` and the first omitted term
(`stirlingMu_eq_sum_add`, `Theory/Transcendental/LogGammaStirling.lean`).

* **The shift** (`lnGammaShift`): `y ≥ 2^L` with `2^L` between a quarter of the working precision and
  the whole of it (`gammaShiftExp`).  For `2^(E−1) ≤ x < 2^E`: nothing when `E > L`,
  `2^L − 2^(E−1)` when `1 ≤ E ≤ L`, `2^L` when `x < 1`.  The rising product (`risingEncl`) takes its
  factors in groups of pairs, and is followed by one logarithm.
* **The series** (`stirlingSumLoop`): the terms are added, on enclosures, until one is below
  the tolerance or the table of tangent numbers ends, each at the precision that its size asks
  for (`altSumLoop`); that term is not added but bounds the
  remainder, on its own side.  So the enclosure is valid whatever the number of terms is, and
  nothing about the speed of convergence enters the proof.
* Everything is evaluated on enclosures (`Encl`) at `V = w + 2L + 8 + 2⌊lg w⌋` bits (the
  last term for what the general logarithm loses beyond 2048 bits).  There are two logarithms
  (`lnOfEncl`): `ln y`, and `½ ln (2π / P²) = ½ ln (2π) − ln P` for the constant and the rising
  product `P` together.

`lnGammaBracket x e w` encloses `ln Γ(x)` for every positive float `x`, whatever `e` and `w ≥ 64`
are (`Equiv/LnGammaBracket.lean`); the exponent only chooses the shift.  It is
`lnGammaBracketEncl` at the exact enclosure of `x`; the same function on an enclosure of a
rational serves `AzBigExpFloat/LnGammaRat.lean`.  Its width is not
bounded by a theorem: near the zeros `x = 1` and `x = 2` the terms cancel, and the caller
(`AzBigExpFloat/LnGamma.lean`) adds the bits that are lost there to the working precision.
-/

namespace Azurite.AzBigExpFloat

/-- The exponent `L` of the threshold `2^L` from which Stirling's series is used at Ziv level
`w`: `2^L ∈ (w/4, w/2]` (measured: for the polygamma functions and the complex
`Γ` a larger shift costs more than it saves in the series). -/
def lnGammaShiftExp (w : Nat) : Nat := (w / 4).log2 + 1

/-- A larger threshold `2^L ∈ (m, 2m]`, `m = min (w/4 + w²/k) (w/2)`: between `w/4` and `w`.  The cost of the
series and of the table of tangent numbers grows faster with `w` than the one of the shift, so that the best threshold
grows faster than `w`; `k` is where the shift of a function pays (measured 2027-01-02: `8192` for `ln Γ`, `32768` for
`ψ`, whose shift takes divisions, and for `B`, where three values of `ln Γ` share a table). -/
def gammaShiftExp (k w : Nat) : Nat := (min (w / 4 + w * w / k) (w / 2)).log2 + 1

/-- The shift `δ` for a positive float `x` with `2^(e−1) ≤ x < 2^e` (or the lower end `x` of an
enclosure): `x + δ ≥ 2^L`, and `δ = 0` only when `x ≥ 1`. -/
def lnGammaShift (x : AzBigExpFloat) (e : AzInt) (L : Nat) : Nat :=
  let s :=
    if e.sign then
      if L < e.abs.toNat then 0
      else if e.abs.toNat = 0 then 2 ^ L
      else 2 ^ L - 2 ^ (e.abs.toNat - 1)
    else 2 ^ L
  max s (if le one x then 0 else 1)

/-- The least `m ≥ m₀` (among `fuel` candidates) with `2 (w + 24) ≤ m (4E + 7 − ⌊lg m⁴⌋)`. -/
def lnGammaTermsGo (w E : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m =>
    if 2 * (w + 24) ≤ m * (4 * E + 7 - (m * m * m * m).log2) then m
    else lnGammaTermsGo w E fuel (m + 1)

/-- The number of tangent numbers at Ziv level `w` for an argument `2^(E−1) ≤ y < 2^E`.  The
term of index `m` of Stirling's series is about `(m / (π e y))^(2m)`, i.e. `m` times
`2 lg (π e 2^(E−1) / m) ≥ (4E + 7 − ⌊lg m⁴⌋) / 2` bits; the least `m` that reaches `w + 24`
bits, plus three.  (Too few only costs a wider bracket: the series is closed by its last
term whatever it is.) -/
def lnGammaTerms (w E : Nat) : Nat := lnGammaTermsGo w E (w / 2) 1 + 3

/-- The coefficients below the leading one of `(z + c) (p zⁿ + l₀ zⁿ⁻¹ + ⋯)`. -/
def linMulCoeffs (c : AzNat) : AzNat → List AzNat → List AzNat
  | p, [] => [c * p]
  | p, a :: l => (a + c * p) :: linMulCoeffs c a l

/-- The coefficients of `∏_{j ≤ k < j+m} (z + k (i − 1 − k))`, from the highest to the lowest, without the leading `1`. -/
def risingCoeffs (i : Nat) : Nat → Nat → List AzNat
  | 0, _ => []
  | m + 1, j => linMulCoeffs (AzNat.ofNat (j * (i - 1 - j))) 1 (risingCoeffs i m (j + 1))

/-- `[zᵐ, …, z², z]`. -/
def powersDown (V : Nat) (Z : Encl) : Nat → List Encl
  | 0 => []
  | m + 1 =>
    match powersDown V Z m with
    | [] => [Z]
    | p :: l => Encl.mul V p Z :: p :: l

/-- `acc + l₀ zⁿ⁻¹ + ⋯ + lₙ₋₁` from the coefficients `l` and the powers `[zⁿ⁻¹, …, z]`. -/
def evalPowers (V : Nat) : List AzNat → List Encl → Encl → Encl
  | [], _, acc => acc
  | a :: _, [], acc => Encl.add V acc (Encl.exact (ofAzNat a))
  | a :: l, p :: ps, acc =>
    evalPowers V l ps (if a = 0 then acc else Encl.add V acc (Encl.mul V p (Encl.exact (ofAzNat a))))

/-- `acc ∏_{j ≤ k < j+m} (z + k (i − 1 − k))` from the powers `[zᵐ, …, z]`. -/
def risingGroup (V : Nat) (i m j : Nat) (ps : List Encl) (acc : Encl) : Encl :=
  match ps with
  | [] => acc
  | p :: ps => Encl.mul V acc (evalPowers V (risingCoeffs i m j) ps p)

/-- `f` groups of `m` factors from the index `j` on, and a last one of `r`. -/
def risingGroups (V : Nat) (i m r : Nat) (ps : List Encl) : Nat → Nat → Encl → Encl
  | 0, j, acc => risingGroup V i r j (ps.drop (m - r)) acc
  | f + 1, j, acc => risingGroups V i m r ps f (j + m) (risingGroup V i m j ps acc)

/-- The number of factors `z + c` in a group. -/
def risingGroupSize (V i : Nat) : Nat := min (if V < 600 then 4 else if V < 3000 then 8 else 16) (2 ^ (i.log2 / 2))

/-- The rising product `x (x + 1) ⋯ (x + i − 1)` on enclosures.  Its factors are taken in pairs,
`(x + j) (x + i − 1 − j) = z + j (i − 1 − j)` with one `z = x (x + i − 1)`, and the pairs in groups of `m`: a group is a
polynomial in `z` with short integer coefficients, so that it costs one multiplication of two long numbers, and `m`
of a long number by a short one. -/
def risingEncl (V : Nat) (X : Encl) (i : Nat) : Encl :=
  if i = 0 then Encl.exact one
  else if i = 1 then X
  else
    let V := V + 1
    let m := risingGroupSize V i
    let Z := Encl.mul V X (Encl.add V X (Encl.nat (i - 1)))
    let P := risingGroups V i m (i / 2 % m) (powersDown V Z m) (i / 2 / m) 0 (Encl.exact one)
    if i % 2 = 1 then Encl.mul V P (Encl.add V X (Encl.nat (i / 2))) else P

/-- The enclosure of `a_k / y^(2k−1)` from the tangent number table `T` (`T_k` at index
`k − 1`) and an enclosure `p` of `y^(−(2k−1))`. -/
def stirlingTermEncl (V : Nat) (T : Array AzNat) (k : Nat) (p : Encl) : Encl :=
  Encl.mul V
    (Encl.div V (Encl.exact (ofAzNat (T.getD (k - 1) 0)))
      (Encl.exact (ofAzNat
        (AzNat.mulNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))) (2 * k - 1)))))
    p

/-- The precision of the term after one whose upper end is `t`, in a sum at precision `V`. -/
def seriesPrec (V : Nat) (t : AzBigExpFloat) : Nat :=
  if (expOf t).sign then V + 8 else max (V.log2 + 32) (V + 8 - (expOf t).abs.toNat)

/-- The loop of an alternating series on enclosures: the sum from the term `k` on, where `acc` encloses the
terms before `k`, `p` the power of the term `k`, `inv2` the quotient of two powers.  `term W k p` is the
term at precision `W`.  The terms decrease, and one that is `2^(−e)` needs `e` bits less than the sum for the
same absolute error: the term `k + 1` is made at the precision `seriesPrec` of the term `k`.  A term below
`tol`, or the last one, is not added: the remainder lies between `0` and it, with its sign `(−1)^(k+1)`. -/
def altSumLoop (V : Nat) (term : Nat → Nat → Encl → Encl) (inv2 : Encl) (tol : AzBigExpFloat) :
    Nat → Nat → Nat → Encl → Encl → Encl
  | 0, W, k, p, acc =>
    let τ := term W k p
    if k % 2 = 1 then (acc.1, (addPrecRound acc.2 τ.2 V .Ceiling).1)
    else ((subPrecRound acc.1 τ.2 V .Floor).1, acc.2)
  | fuel + 1, W, k, p, acc =>
    let τ := term W k p
    if le τ.2 tol then
      if k % 2 = 1 then (acc.1, (addPrecRound acc.2 τ.2 V .Ceiling).1)
      else ((subPrecRound acc.1 τ.2 V .Floor).1, acc.2)
    else
      let W' := seriesPrec V τ.2
      altSumLoop V term inv2 tol fuel W' (k + 1) (Encl.mul W' p (Encl.add W' inv2 (Encl.exact zero)))
        (if k % 2 = 1 then Encl.add V acc τ else Encl.sub V acc τ)

/-- `altSumLoop` on a table of terms. -/
def altTableLoop (V : Nat) (term : Nat → Encl) (tol : AzBigExpFloat) : Nat → Nat → Encl → Encl
  | 0, k, acc =>
    if k % 2 = 1 then (acc.1, (addPrecRound acc.2 (term k).2 V .Ceiling).1)
    else ((subPrecRound acc.1 (term k).2 V .Floor).1, acc.2)
  | fuel + 1, k, acc =>
    if le (term k).2 tol then
      if k % 2 = 1 then (acc.1, (addPrecRound acc.2 (term k).2 V .Ceiling).1)
      else ((subPrecRound acc.1 (term k).2 V .Floor).1, acc.2)
    else
      altTableLoop V term tol fuel (k + 1) (if k % 2 = 1 then Encl.add V acc (term k) else Encl.sub V acc (term k))

/-- The sum of Stirling's series from the term `k` on: `p` encloses `y^(−(2k−1))`, `acc` the
terms before `k`, `inv2` encloses `y^(−2)`. -/
def stirlingSumLoop (V : Nat) (T : Array AzNat) (inv2 : Encl) (tol : AzBigExpFloat) (fuel k : Nat) (p acc : Encl) : Encl :=
  altSumLoop V (fun W => stirlingTermEncl W T) inv2 tol fuel (V + 8) k p acc

/-- The enclosure of `μ(y) = ln Γ(y) − (y − ½) ln y + y − ½ ln (2π)` from an enclosure `Y` of
`y`, with `M ≥ 1` tangent numbers. -/
def stirlingMuEncl (V M : Nat) (Y : Encl) (tol : AzBigExpFloat) : Encl :=
  let T := AzNat.tangentNumbers M
  let inv := Encl.div V (Encl.exact one) Y
  stirlingSumLoop V T (Encl.mul V inv inv) tol (M - 1) 1 inv (Encl.exact zero)

/-- The enclosure of `ln Γ(y) − ½ ln (2π)` for `y ≥ 1` from an enclosure `Y` of `y`:
`(y − ½) ln y − y + μ(y)`. -/
def lnGammaStirlingEncl (V M : Nat) (Y : Encl) (tol : AzBigExpFloat) : Encl :=
  let lnY := lnOfEncl Y V
  let half := Encl.div V (Encl.exact one) (Encl.nat 2)
  let A := Encl.mul V (Encl.subNonneg V Y half) (clampNonneg lnY.1, lnY.2)
  Encl.add V (Encl.sub V A Y) (stirlingMuEncl V M Y tol)

/-- Half an enclosure (exact). -/
def Encl.half (a : Encl) : Encl := (a.1 <<< AzInt.ofInt (-1), a.2 <<< AzInt.ofInt (-1))

/-- The bracket of `ln Γ(x)` at Ziv level `w` from an enclosure `X` of `x > 0` (positive lower
end) with `x < 2^e`.  The constant and the rising product `P` share one logarithm:
`½ ln (2π) − ln P = ½ ln (2π / P²)`. -/
def lnGammaBracketEncl (X : Encl) (e : AzInt) (w : Nat) : Encl :=
  let L := gammaShiftExp 8192 w
  let V := w + 2 * L + 8 + 2 * w.log2
  let δ := lnGammaShift X.1 e L
  let E := max (L + 1) (if e.sign then e.abs.toNat else 0)
  let tol := powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)
  let twoPi := Encl.mul V (Encl.nat 2) (Encl.pi V)
  if δ = 0 then
    Encl.add V (lnGammaStirlingEncl V (lnGammaTerms w E) X tol) (Encl.half (lnOfEncl twoPi V))
  else
    let P := risingEncl V X δ
    Encl.add V (lnGammaStirlingEncl V (lnGammaTerms w E) (Encl.add V X (Encl.nat δ)) tol)
      (Encl.half (lnOfEncl (Encl.div V twoPi (Encl.mul V P P)) V))

/-- The bracket of `ln Γ(x)` at Ziv level `w` for a positive finite float `x < 2^e`. -/
def lnGammaBracket (x : AzBigExpFloat) (e : AzInt) (w : Nat) : Encl :=
  lnGammaBracketEncl (Encl.exact x) e w

/-- The enclosure of a rational `q` by its roundings down and up at `w + 32` bits. -/
def lnGammaRatEncl (q : AzRat) (w : Nat) : Encl :=
  ((ofAzRatRound q (w + 32) .Floor).1, (ofAzRatRound q (w + 32) .Ceiling).1)

/-- A bracket as a pair of `Roundable`s, the lower end lowered by `2^(−4w)` so that it is
strictly below the value. -/
def lnGammaApproxOf (b : Encl) (w : Nat) : Roundable × Roundable :=
  let lo := (subPrecRound b.1 (powerOf2 (-(AzNat.ofNat (4 * w)).toAzInt)) (2 * w + 64) .Floor).1
  (fun p mode => setPrecRound lo p mode, fun p mode => setPrecRound b.2 p mode)

/-- The bracket of `ln Γ(x)` as a pair of `Roundable`s, the lower end strictly below the
value. -/
def lnGammaApprox (x : AzBigExpFloat) (e : AzInt) (w : Nat) : Roundable × Roundable :=
  lnGammaApproxOf (lnGammaBracket x e w) w

/-- The bracket of `ln Γ(q)` at Ziv level `w` for a rational `q > 0`. -/
def lnGammaRatBracket (q : AzRat) (w : Nat) : Encl :=
  lnGammaBracketEncl (lnGammaRatEncl q w)
    ((lnGammaRatEncl q w).2.exponent?.getD (AzInt.ofInt 0)) w

/-- The bracket of `ln Γ(q)` as a pair of `Roundable`s, the lower end strictly below the
value. -/
def lnGammaRatApprox (q : AzRat) (w : Nat) : Roundable × Roundable :=
  lnGammaApproxOf (lnGammaRatBracket q w) w

end Azurite.AzBigExpFloat
