/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GlaisherKinkelin
public import Azurite.AzBigExpFloat.BetaBracket
public import Azurite.AzBigExpFloat.RoundToInteger

@[expose] public section

/-!
## The Barnes `G`-function: the bracket

`barnesGLnEnclOf A w` encloses `ln |G(x)|` at Ziv level `w`, with the sign of `G(x)`, for an
argument `x` that is not an integer `≤ 0`; `barnesGApproxOf A w` is the bracket of `G(x)` for
Ziv's loop.  The argument enters as a `BarnesIn` `A`: an enclosure at every precision, a shift,
the factors `|x + k|` with their signs, the numerator and the denominator of a short argument, and
the parts of the reflection of a large negative one.  `barnesIn x` is a float; a rational is in
`AzBigExpFloat/BarnesGRat.lean`.

* **The shift.**  `G(x + 1) = Γ(x) G(x)` gives
  `G(x) = G(y + 1) ∏_{j<N} (x + j)^(j+1) / Γ(y + 1)^N` for `y = x + N − 1`.  `N` (`barnesShift`) is
  taken with `y > n`, `n = bgArg A w ≥ 8 j`, `j = bgTerms A w` the number of terms: more
  for a short argument, whose product is cheap.
* **The expansion** (DLMF 5.17.5, with Stirling's series for `ln Γ`; `DLMF.log_barnesGR_shift`):

    `ln |G(x)| = (y²/2 − 1/12 − N (y + 1/2)) ln y + (x − 1) (½ ln 2π + μ(y)) + N y − 3y²/4
       − y ν(y) − ln A + ln P`,

  `P = ∏_{j<N} |x + j|^(j+1)`, `μ(y) = q₁ − q₂ + ⋯`, `ν(y) = q₂/2 − q₃/4 + ⋯`,
  `q_k = |B_{2k}| / (2k (2k − 1) y^{2k−1})` the terms of Stirling's series.  Both series envelop
  their sums at every real `y > 0`, and they share the list of the `q_k` (`barnesQList`).
* **The constant** `A = (H / 2^e) exp v` by `glaisherKinkelinParts` on the same table of tangent
  numbers: `ln P − ln A = ln (P / (H / 2^e)) − v` takes one logarithm.  So there are three
  logarithms, `ln y`, `ln 2π` and this one.
* **The product `P`.**  For a short argument `x = a/D` (`num`): the integers `|a + jD|` by pairs
  (`hyperTreeNat`, as for the constant), and a power of `D` (`barnesProdNum`).  Otherwise
  `barnesProdLo`: lower bounds of the suffix products `S ← S |x + j|`, `W ← W S` for
  `j = N − 1, …, 0`, every product rounded down.  The upper bounds come from the count of the
  roundings (`glaisherUpper`).
* **Reflection.**  For `x = u − m`, `0 < u < 1`, with an integer `m > w + 200` (`refl`):

    `|G(x)| = G(2 − x) G(u) / G(2 − u) · (sin(πu)/π)^m`,

  negative for `m ≡ 1, 2 (mod 4)` (`DLMF.barnesGR_reflect`, `DLMF.barnesGR_sign`): three evaluations
  at a cost that does not grow with `|x|`, in place of a product of `m` factors.
* **Precision.**  `V = w + 3 eb + 64`, `eb` the bits of `|x|` and of `N + n + 3`: the terms
  are of size `y² ln y`.

The proofs: `Equiv/BarnesGBracket.lean` (the enclosure, at every level) and
`Equiv/BarnesGWidth.lean` (the width tends to `0`).  The function is in `AzBigExpFloat/BarnesG.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The non-negative part of an integer, as a natural. -/
def azIntPos (e : AzInt) : Nat := if e.sign then e.abs.toNat else 0

/-- The shift `N` at `n` terms' argument: `x + N > n + 1`. -/
def barnesShift (x : AzBigExpFloat) (n : Nat) : Nat :=
  azIntPos ((AzNat.ofNat (n + 2)).toAzInt - truncToAzInt x)

/-- **A point of the bracket**: `X V` an enclosure of `x` of width at most `2^(−V)`, `shift n` a
shift `N` with `x + N > n + 1`, `frac V k` the sign of `x + k` (`true`: negative) with a lower bound
of `|x + k|` within the factor `e^(10u)`, `u = 2^(−V)` (`none` when the sign is not decided), `eb`,
the bits of `|x|`, and `num w`, the numerator and the denominator of `x` if they are short at
level `w`. -/
structure BarnesPt where
  X : Nat → Encl
  shift : Nat → Nat
  frac : Nat → Nat → Option (Bool × AzBigExpFloat)
  eb : Nat
  num : Nat → Option (AzInt × AzNat)

/-- The parts of the reflection of `x = u − m`: `m`, the points `2 − x`, `u`, `2 − u`, and
enclosures of `sin(πu)`. -/
structure BarnesRefl where
  m : AzNat
  p₁ : BarnesPt
  p₂ : BarnesPt
  p₃ : BarnesPt
  sin : Nat → Option Encl

/-- **The argument of the bracket**: a point, and its reflection at the levels at which it is
used. -/
structure BarnesIn extends BarnesPt where
  refl : Nat → Option BarnesRefl

/-- The sign of `x + k` and a lower bound of `|x + k|` for a float `x`: the exact sum when it
has at most `2V` bits, else the lower end of its enclosure at `V` bits. -/
def barnesFrac (V : Nat) (x : AzBigExpFloat) (k : Nat) : Option (Bool × AzBigExpFloat) :=
  let K := ofAzNat (AzNat.ofNat k)
  if exactSumPrec x K ≤ 2 * V then
    let d := exactAdd x K
    if lt zero d then some (false, d) else if lt d zero then some (true, -d) else none
  else (fracOfEncl (Encl.add V (Encl.exact x) (Encl.nat k))).map fun t => (t.1, t.2.1)

/-- The numerator and the denominator of a float, if they are short at level `w`. -/
def barnesNum (x : AzBigExpFloat) (w : Nat) : Option (AzInt × AzNat) :=
  if (expOf x).abs ≤ AzNat.ofNat (w / 8 + 64) then
    match x.toAzRat? with
    | some q => if q.num.size ≤ w / 8 + 64 ∧ q.den.size ≤ w / 8 + 64 then some (AzInt.mkNorm q.sign q.num, q.den) else none
    | none => none
  else none

/-- A float as a point of the bracket. -/
def barnesPt (x : AzBigExpFloat) : BarnesPt where
  X := fun _ => Encl.exact x
  shift := barnesShift x
  frac := fun V k => barnesFrac V x k
  eb := azIntPos (expOf x)
  num := barnesNum x

/-- The reflection of a negative float that is not an integer, when `m = ⌈−x⌉ > w + 200`. -/
def barnesReflect (x : AzBigExpFloat) (w : Nat) : Option BarnesRefl :=
  if lt x zero && !isInteger x then
    let m := (truncToAzInt x).abs + 1
    if AzNat.ofNat (w + 200) < m then
      let two := ofAzNat (AzNat.ofNat 2)
      let u := exactAdd x (ofAzNat m)
      some ⟨m, barnesPt (exactSub two x), barnesPt u, barnesPt (exactSub two u), fun W => (gammaSinEnclFast x W W).map (·.2)⟩
    else none
  else none

/-- A float as the argument of the bracket. -/
def barnesIn (x : AzBigExpFloat) : BarnesIn where
  toBarnesPt := barnesPt x
  refl := barnesReflect x

/-! ### The product -/

/-- From `(s, w, neg)` and `k`: the factors `|x + j|`, `j = k − 1, …, 0` (`F j`), taken into
lower bounds of the suffix products `S ← S |x + j|`, `W ← W S`, every product rounded down,
with the parity of the negative factors of `∏ (x + j)^(j + 1)`.  `none` when a sign is not
decided. -/
def barnesProdLo (V : Nat) (F : Nat → Option (Bool × AzBigExpFloat)) : Nat → AzBigExpFloat → AzBigExpFloat →
    Bool → Option (Bool × AzBigExpFloat)
  | 0, _, w, neg => some (neg, w)
  | k + 1, s, w, neg =>
    match F k with
    | none => none
    | some (σ, f) =>
      let s' := (mulPrecRound s f V .Floor).1
      barnesProdLo V F k s' (mulPrecRound w s' V .Floor).1 (neg != (σ && k % 2 == 0))

/-- `[1, |t − (k − 1)D|, …, |t − D|, |t|] ++ l`. -/
def barnesNumList (D : AzInt) : Nat → AzInt → List AzNat → List AzNat
  | 0, _, l => 1 :: l
  | k + 1, t, l => barnesNumList D k (t - D) (t.abs :: l)

/-- **The product for `x = a/D`**: an enclosure of `∏_{j<N} |x + j|^(j+1)`, as
`∏_{j<N} |a + jD|^(j+1) / D^(N(N+1)/2)`; the list is filled with ones up to a power of `2`. -/
def barnesProdNum (V : Nat) (a : AzInt) (D : AzNat) (N : Nat) : Encl :=
  let d := N.log2 + 1
  let l := barnesNumList D.toAzInt N (a + (AzNat.ofNat (N - 1)).toAzInt * D.toAzInt) (List.replicate (2 ^ d - (N + 1)) 1)
  let lo := hyperTreeNat V d (V / (max a.abs.size (D.size + d))).log2 l
  Encl.div V (lo, glaisherUpper V lo (6 * 2 ^ d * 2 ^ d)) (Encl.powBin V (Encl.exact (ofAzNat D)) (N * (N + 1) / 2))

/-- The sign of `G(a/D)`: negative when the number `⌈−a/D⌉` of the negative `a/D + j` is `1` or `2`
modulo `4`. -/
def barnesNumNeg (a : AzInt) (D : AzNat) : Bool :=
  if a.sign then false
  else
    let m := ((a.abs + D - 1) / D).toNat
    m % 4 == 1 || m % 4 == 2

/-- The sign of `G(x)` and an enclosure of `∏_{j<N} |x + j|^(j+1)`. -/
def barnesProd (A : BarnesPt) (w V N : Nat) : Option (Bool × Encl) :=
  match A.num w with
  | some (a, D) => some (barnesNumNeg a D, barnesProdNum V a D N)
  | none => (barnesProdLo V (A.frac V) N one one false).map fun r => (r.1, (r.2, glaisherUpper V r.2 (16 * N * N)))

/-! ### The logarithm -/

/-- `[a] [b]` for `b ≥ 0`, its lower end clamped at `0`. -/
def Encl.mulC (V : Nat) (a b : Encl) : Encl := Encl.mulPos V a (clampNonneg b.1, b.2)

/-- The terms `q_k, q_{k+1}, …` of Stirling's series, from an enclosure `p` of `y^(−(2k−1))`; the precision of a
term, `W` for the first one, comes from the term before it, as in `altSumLoop`. -/
def barnesQList (V : Nat) (T : Array AzNat) (inv2 : Encl) : Nat → Nat → Nat → Encl → List Encl
  | 0, _, _, _ => []
  | f + 1, W, k, p =>
    let τ := stirlingTermEncl W T k p
    let W' := seriesPrec V τ.2
    τ :: barnesQList V T inv2 f W' (k + 1) (Encl.mul W' p (Encl.add W' inv2 (Encl.exact zero)))

/-- The number of terms at level `w`. -/
def bgTerms (A : BarnesPt) (w : Nat) : Nat := if (A.num w).isSome then hyperTerms w else glaisherTerms w

/-- The argument `n` of the expansion at level `w`. -/
def bgArg (A : BarnesPt) (w : Nat) : Nat :=
  if (A.num w).isSome then max (8 * hyperTerms w) (2 ^ hyperLog w - 4) else glaisherArg w

/-- The shift at level `w`. -/
def bgN (A : BarnesPt) (w : Nat) : Nat := A.shift (bgArg A w)

/-- The bits of `|x|` and of `N + n + 3` at level `w`. -/
def bgE (A : BarnesPt) (w : Nat) : Nat := max A.eb ((bgN A w + bgArg A w + 3).log2 + 1)

/-- The working precision at level `w`. -/
def bgV (A : BarnesPt) (w : Nat) : Nat := w + 3 * bgE A w + 64

/-- `μ(y)` from the terms `q₁, …, q_{j+1}`. -/
def barnesMuSum (V w j : Nat) (Q : Array Encl) : Encl :=
  altTableLoop V (fun k => Q.getD (k - 1) (Encl.exact zero)) (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) j 1 (Encl.exact zero)

/-- `ν(y)` from the terms `q₂, …, q_{j+1}`. -/
def barnesNuSum (V w j : Nat) (Q : Array Encl) : Encl :=
  altTableLoop V (fun k => Encl.div V (Q.getD k (Encl.exact zero)) (Encl.nat (2 * k)))
    (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) (j - 1) 1 (Encl.exact zero)

/-- An enclosure of `ln |G(x)| + ln A − ln H` from an enclosure `P` of the product and an
enclosure `H`, on a table `T` of at least `bgTerms A w + 1` tangent numbers. -/
def barnesPtLn (A : BarnesPt) (w : Nat) (T : Array AzNat) (P H : Encl) : Encl :=
  let j := bgTerms A w
  let N := bgN A w
  let V := bgV A w
  let X := A.X V
  let y := Encl.sub V (Encl.add V X (Encl.nat N)) (Encl.exact one)
  let inv := Encl.div V (Encl.exact one) y
  let Q := (barnesQList V T (Encl.mul V inv inv) (j + 1) (V + 8) 1 inv).toArray
  let wt := w + bgE A w
  let y2 := Encl.mul V y y
  let half := Encl.div V (Encl.exact one) (Encl.nat 2)
  let c := Encl.sub V (Encl.sub V (Encl.half y2) (Encl.div V (Encl.exact one) (Encl.nat 12)))
    (Encl.mulC V (Encl.add V y half) (Encl.nat N))
  let s₁ := Encl.mulC V c (lnOfEncl y V)
  let s₂ := Encl.mulC V (Encl.sub V X (Encl.exact one))
    (Encl.add V (Encl.half (lnOfEncl (Encl.mul V (Encl.nat 2) (Encl.pi V)) V)) (barnesMuSum V wt j Q))
  let s₃ := Encl.sub V (Encl.mulC V y (Encl.nat N)) (Encl.sub V y2 (Encl.half (Encl.half y2)))
  let s₄ := Encl.mulC V (barnesNuSum V wt j Q) y
  Encl.add V (Encl.sub V (Encl.add V (Encl.add V s₁ s₂) s₃) s₄) (lnOfEncl (Encl.div V P H) V)

/-- `barnesPtLn` with its product: the sign of `G(x)` and an enclosure of
`ln |G(x)| + ln A − ln H`. -/
def barnesPtEncl (A : BarnesPt) (w : Nat) (T : Array AzNat) (H : Encl) : Option (Bool × Encl) :=
  (barnesProd A w (bgV A w) (bgN A w)).map fun r => (r.1, barnesPtLn A w T r.2 H)

/-- `ln |G(x)|` and the sign of `G(x)` by the reflection formula. -/
def barnesReflEncl (r : BarnesRefl) (w : Nat) : Option (Bool × Encl) :=
  let W := w + 2 * r.m.size + 64
  let T := AzNat.tangentNumbers (max (hyperTerms w) (max (bgTerms r.p₁ w) (max (bgTerms r.p₂ w) (bgTerms r.p₃ w))) + 1)
  let K := glaisherKinkelinParts w T
  match r.sin W, barnesPtEncl r.p₁ w T K.1, barnesPtEncl r.p₂ w T (Encl.exact one), barnesPtEncl r.p₃ w T (Encl.exact one) with
  | some S, some L₁, some L₂, some L₃ =>
    let s := Encl.mulPos W (lnOfEncl (Encl.div W S (Encl.pi W)) W) (Encl.exact (ofAzNat r.m))
    let i := (r.m % AzNat.ofNat 4).toNat
    some (i == 1 || i == 2, Encl.sub W (Encl.add W (Encl.sub W (Encl.add W L₁.2 L₂.2) L₃.2) s) K.2)
  | _, _, _, _ => none

/-- `ln |G(x)|` and the sign of `G(x)` from the shifted argument. -/
def barnesDirEncl (A : BarnesPt) (w : Nat) : Option (Bool × Encl) :=
  let T := AzNat.tangentNumbers (bgTerms A w + 1)
  let K := glaisherKinkelinParts w T
  (barnesPtEncl A w T K.1).map fun r => (r.1, Encl.sub (bgV A w) r.2 K.2)

/-- `(neg, L)`: the sign of `G(x)` and an enclosure of `ln |G(x)|` at level `w`, for an
argument `x` that is not an integer `≤ 0`. -/
def barnesGLnEnclOf (A : BarnesIn) (w : Nat) : Option (Bool × Encl) :=
  match A.refl w with
  | some r => barnesReflEncl r w
  | none => barnesDirEncl A.toBarnesPt w

/-- The sign of `G(x)` and a positive enclosure of `|G(x)|` at Ziv level `w`. -/
def barnesGCoreOf (A : BarnesIn) (w : Nat) : Option (Bool × Encl) :=
  (barnesGLnEnclOf A w).bind fun r => (gammaExpEncl false r.2 w).map fun g => (r.1, g)

/-- The bracket of `G(x)` as a pair of `Roundable`s. -/
def barnesGApproxOf (A : BarnesIn) (w : Nat) : Roundable × Roundable :=
  gammaApproxOf (barnesGCoreOf A w) w

/-- `barnesGLnEnclOf` for a float. -/
def barnesGLnEncl (x : AzBigExpFloat) (w : Nat) : Option (Bool × Encl) :=
  barnesGLnEnclOf (barnesIn x) w

/-- The sign of `G(x)` and a positive enclosure of `|G(x)|` at Ziv level `w`, for a float. -/
def barnesGCore (x : AzBigExpFloat) (w : Nat) : Option (Bool × Encl) := barnesGCoreOf (barnesIn x) w

/-- The bracket of `G(x)` for a float, as a pair of `Roundable`s. -/
def barnesGApprox (x : AzBigExpFloat) (w : Nat) : Roundable × Roundable :=
  barnesGApproxOf (barnesIn x) w

end Azurite.AzBigExpFloat
