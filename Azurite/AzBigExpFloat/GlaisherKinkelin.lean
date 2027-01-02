/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaBracket
public import Azurite.AzBigExpFloat.PolygammaBracket
public import Azurite.AzBigExpFloat.LnEncl

@[expose] public section

/-!
## The Glaisher–Kinkelin constant

`glaisherKinkelinPrecRound p mode` is the Glaisher–Kinkelin constant

  `A = 1.28242 71291 00622 63687 …`,  `ln A = 1/12 − ζ′(−1)`

(DLMF 5.17.6–5.17.7, where it is Glaisher's constant), rounded to precision `p` in `mode`, with
the comparison against the exact value; `glaisherKinkelin p` rounds to nearest.

**Method**: the Euler–Maclaurin expansion behind the definition.  With

  `ln A = lim (∑_{k ≤ n} k ln k − (n²/2 + n/2 + 1/12) ln n + n²/4)`,

for every `n ≥ 1` and `j ≥ 1`

  `ln A = ∑_{k ≤ n} k ln k − (n²/2 + n/2 + 1/12) ln n + n²/4 + ∑_{k=1}^{j} t_k + θ`,
  `t_k = B_{2k+2} / (2k (2k + 1) (2k + 2) n^{2k})`,  `|θ| ≤ |t_j|`

(`DLMF.abs_glaisherC_sub_le`, from the expansion 5.17.5 of Barnes's `G` with its remainder as
an integral of a periodic Bernoulli function, and `|B̃_{2m}| ≤ |B_{2m}|`); and `θ` has the
sign of the next term (`DLMF.glaisherSeq_sub_eq`, `DLMF.dlmf_2_10_5_bound`).

* **`n = 2^m`**, so `ln n = m ln 2`.  Let `H = ∏_{k<n} k^k` and let `e` be the integer with
  `H / 2^e` in `[1, 2)`.  Then, with `S` the sum of the terms `|t_k|` with alternating signs,

    `A = (H / 2^e) exp v`,  `v = n²/4 − (6m (n² − n) + m − 12e)/12 · ln 2 − S`,

  and `v` is between `−1/2` and `1/4`.  So there are no logarithms, and **one** exponential, of a
  small number (`glaisherKinkelinParts`).
* **The product `H`** by pairs (`hyperTree`): with `B_a = L_{2a} L_{2a+1}`,

    `∏_a L_a^a = (∏_a B_a^a)² ∏_a L_{2a+1}`,

  which halves the list; `L_{2a+1}` are multiplied by a balanced tree.  These are `2n` products,
  nearly all of them short: natural numbers first, then floats, exactly up to `V` bits and rounded
  down above (`mulLow`).  The upper bound comes from the count of the roundings
  (`glaisherUpper`).
* **The terms** alternate in sign and envelop the remainder (DLMF 2.10.4–2.10.5), so they
  are summed on enclosures by the loop of Stirling's series (`altSumLoop`), straight from
  the tangent numbers — `|t_k| = T_{k+1} / ((4^{2k+2} − 2^{2k+2}) · 2k (2k + 1) n^{2k})` —
  one division and three multiplications a term, closed by the first term below `2^(−w−16)`
  or the last one.
* **The parameters**: `n` is the least power of `2` above `w`, or above `4w` from `w = 2048` on
  (`hyperLog`).  A larger `n` costs more in the product and needs fewer tangent numbers; at high
  precision the tangent numbers are the larger part.  The terms decrease like
  `(π e n / j)^(−2j)`, about `13.7` or `18.6` bits a term (`hyperTerms`).
* Ziv's loop has fuel: whether `A` is irrational is not known.

`ln A` itself, for the Barnes `G`-function, is `ln (H / 2^e) + v` (`glaisherKinkelinLnEnclWith`).

**Contract** (`Equiv/GlaisherKinkelin.lean`): `glaisherKinkelinPrecRoundFuel_zivSpec` — sound
at every fuel, complete in the limit of the fuel wherever `A` is no rounding boundary.
-/

namespace Azurite.AzBigExpFloat

/-- The number of terms of the expansion of `ln G` at Ziv level `w` (`BarnesGBracket.lean`). -/
def glaisherTerms (w : Nat) : Nat := w / 12 + 3

/-- The argument `n` of the expansion of `ln G` at Ziv level `w` (`BarnesGBracket.lean`). -/
def glaisherArg (w : Nat) : Nat := 8 * glaisherTerms w

/-- An upper bound of a positive number from a lower bound `f` that `K` roundings down made:
`⌈f · ⌈1 + 2K · 2^(−V)⌉⌉`.  (Each rounding loses a factor of at most `e^(3u)`, `u = 2^(−V)`,
and `e^(3Ku)… ≤ 1 + 2 · 3Ku`; `K` counts three units a rounding.) -/
def glaisherUpper (V : Nat) (f : AzBigExpFloat) (K : Nat) : AzBigExpFloat :=
  (mulPrecRound f
    (addPrecRound one (ofAzNat (AzNat.ofNat (2 * K)) <<< AzInt.ofInt (-(V : Int))) V
      .Ceiling).1 V .Ceiling).1

/-! ### The product `∏_{k<n} k^k` -/

/-- A lower bound of `x y`: exact when it has at most `V` bits, else rounded down to `V` bits. -/
def mulLow (V : Nat) (x y : AzBigExpFloat) : AzBigExpFloat :=
  if exactProductPrec x y ≤ V then exactMul x y else (mulPrecRound x y V .Floor).1

/-- `[l₀ l₁, l₂ l₃, …]`. -/
def pairProds {α : Type} (mul : α → α → α) : List α → List α
  | x :: y :: l => mul x y :: pairProds mul l
  | l => l

/-- `[l₁, l₃, …]`. -/
def oddEntries {α : Type} : List α → List α
  | _ :: y :: l => y :: oddEntries l
  | _ => []

/-- A lower bound of the product of `2^d` positive floats. -/
def prodTreeLow (V : Nat) : Nat → List AzBigExpFloat → AzBigExpFloat
  | 0, l => l.headD one
  | d + 1, l => prodTreeLow V d (pairProds (mulLow V) l)

/-- A lower bound of `∏_{a<2^d} l_a^a` for `2^d` positive floats. -/
def hyperTreeLow (V : Nat) : Nat → List AzBigExpFloat → AzBigExpFloat
  | 0, _ => one
  | d + 1, l =>
    let q := hyperTreeLow V d (pairProds (mulLow V) l)
    mulLow V (mulLow V q q) (prodTreeLow V d (oddEntries l))

/-- `prodTreeLow` for natural numbers, the first `t` levels in exact arithmetic. -/
def prodTreeNat (V : Nat) : Nat → Nat → List AzNat → AzBigExpFloat
  | 0, _, l => prodTreeLow V 0 (l.map ofAzNat)
  | d + 1, 0, l => prodTreeLow V (d + 1) (l.map ofAzNat)
  | d + 1, t + 1, l => prodTreeNat V d t (pairProds (· * ·) l)

/-- `hyperTreeLow` for natural numbers, the first `t` levels in exact arithmetic. -/
def hyperTreeNat (V : Nat) : Nat → Nat → List AzNat → AzBigExpFloat
  | 0, _, _ => one
  | d + 1, 0, l => hyperTreeLow V (d + 1) (l.map ofAzNat)
  | d + 1, t + 1, l =>
    let q := hyperTreeNat V d t (pairProds (· * ·) l)
    mulLow V (mulLow V q q) (prodTreeNat V d (t + 1) (oddEntries l))

/-- `[1, 1, 2, …, n − 1] ++ l`. -/
def hyperList : Nat → List AzNat → List AzNat
  | 0, l => l
  | k + 1, l => hyperList k (AzNat.ofNat (max k 1) :: l)

/-- A lower bound of `∏_{k<2^m} k^k`.  The arithmetic is exact in the levels whose numbers have
about `V` bits at most. -/
def hyperLow (V m : Nat) : AzBigExpFloat := hyperTreeNat V m (V / m).log2 (hyperList (2 ^ m) [])

/-! ### The bracket -/

/-- `m` at Ziv level `w`: the expansion is taken at `n = 2^m`. -/
def hyperLog (w : Nat) : Nat := w.log2 + (if w < 2048 then 1 else 3)

/-- The number of terms of the expansion at `n = 2^(hyperLog w)`. -/
def hyperTerms (w : Nat) : Nat := (if w < 2048 then w / 13 else w / 18) + 3

/-- The working precision at Ziv level `w`. -/
def hyperPrec (w : Nat) : Nat := w + 2 * hyperLog w + 64

/-- The enclosure of `τ_k = |t_k| = c_{k+1} / (2k (2k + 1) n^{2k})` from the tangent number
table `T`, an enclosure `p` of `n^(−2k−2)` and the enclosure `n2` of `n²`: the term
`c_{k+1} n^(−2k−2)` of the series of `ψ` (`psiTermEncl`) times `n² / (2k (2k + 1))`. -/
def glaisherTermEncl (V : Nat) (T : Array AzNat) (n2 : Encl) (k : Nat) (p : Encl) : Encl :=
  Encl.div V (Encl.mul V (psiTermEncl V T (k + 1) p) n2) (Encl.nat (2 * k * (2 * k + 1)))

/-- The sum `S` of the terms at `n = 2^m`, from the table `T` of tangent numbers. -/
def hyperSum (w : Nat) (T : Array AzNat) : Encl :=
  let n := 2 ^ hyperLog w
  let V := hyperPrec w
  altSumLoop V (fun W => glaisherTermEncl W T (Encl.nat (n * n))) (Encl.div V (Encl.exact one) (Encl.nat (n * n)))
    (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) (hyperTerms w - 1) (V + 8) 1
    (Encl.div V (Encl.exact one) (Encl.nat (n * n * (n * n)))) (Encl.exact zero)

/-- `a / 2^e`. -/
def Encl.shiftDown (a : Encl) (e : Nat) : Encl := (a.1 <<< AzInt.ofInt (-(e : Int)), a.2 <<< AzInt.ofInt (-(e : Int)))

/-- Enclosures of the two parts of `A = (H / 2^e) exp v` at Ziv level `w`, on a table `T` of at least
`hyperTerms w + 1` tangent numbers: `H = ∏_{k<n} k^k`, `n = 2^m`, `H / 2^e` in `[1, 2)`. -/
def glaisherKinkelinParts (w : Nat) (T : Array AzNat) : Encl × Encl :=
  let m := hyperLog w
  let n := 2 ^ m
  let V := hyperPrec w
  let lo := hyperLow V m
  let e := (expOf lo).abs.toNat - 1
  let L := Encl.div V (Encl.mul V (Encl.nat (6 * m * (n * n - n) + m - 12 * e)) (ln2Bracket V)) (Encl.nat 12)
  (Encl.shiftDown (lo, glaisherUpper V lo (6 * n * n)) e,
    Encl.sub V (Encl.sub V (Encl.nat (n * n / 4)) L) (hyperSum w T))

/-- An enclosure of `ln A` at Ziv level `w`, on a table `T` of at least `hyperTerms w + 1` tangent
numbers (the Barnes `G`-function shares its table). -/
def glaisherKinkelinLnEnclWith (w : Nat) (T : Array AzNat) : Encl :=
  let P := glaisherKinkelinParts w T
  Encl.add (hyperPrec w) (lnOfEncl P.1 (hyperPrec w)) P.2

/-- An enclosure of `ln A` at Ziv level `w`. -/
def glaisherKinkelinLnEncl (w : Nat) : Encl :=
  glaisherKinkelinLnEnclWith w (AzNat.tangentNumbers (hyperTerms w + 1))

/-- The sign (positive) and a positive enclosure of `A` at Ziv level `w`. -/
def glaisherKinkelinCore (w : Nat) : Option (Bool × Encl) :=
  let P := glaisherKinkelinParts w (AzNat.tangentNumbers (hyperTerms w + 1))
  (gammaExpEncl false P.2 w).map fun g => (false, Encl.mul (hyperPrec w) P.1 g)

/-- The bracket of `A` as a pair of `Roundable`s. -/
def glaisherKinkelinApprox (w : Nat) : Roundable × Roundable :=
  gammaApproxOf (glaisherKinkelinCore w) w

/-- The Glaisher–Kinkelin constant rounded to precision `p` with `mode`, and the comparison
with the exact value (`(nan, .eq)` for `p = 0`, or if the fuel runs out), with the fuel of
the Ziv loop explicit. -/
def glaisherKinkelinPrecRoundFuel (fuel p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (nan, .eq)
  else zivLoop glaisherKinkelinApprox p mode fuel (max 64 (p + 32))

/-- The Glaisher–Kinkelin constant rounded to precision `p` with `mode`, and the comparison
with the exact value: `glaisherKinkelinPrecRoundFuel` at the fuel `gammaFuel p`. -/
def glaisherKinkelinPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  glaisherKinkelinPrecRoundFuel (gammaFuel p) p mode

/-- The Glaisher–Kinkelin constant rounded to nearest at precision `p`. -/
def glaisherKinkelin (p : Nat) : AzBigExpFloat := (glaisherKinkelinPrecRound p .Nearest).1

end Azurite.AzBigExpFloat
