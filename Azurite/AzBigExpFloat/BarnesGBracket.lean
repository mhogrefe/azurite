/-
Copyright © 2026 Mikhail Hogrefe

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
## The bracket of the Barnes `G`-function

`barnesGCore x w` is the sign of `G(x)` and a positive enclosure of `|G(x)|` at Ziv level `w`,
for a finite float `x` that is no zero of `G`; `none` when the level gives nothing.  The bracket
is written for an argument given by a `BarnesIn` (`barnesGCoreOf`: its enclosures, its shift,
the factors `|x + k|`), so that a rational argument (`AzBigExpFloat/BarnesGRat.lean`) uses it too.
It is the exponential of `barnesGLnEncl`, an enclosure of `ln |G(x)|`:

* **The shift.**  `G(x + 1) = Γ(x) G(x)` gives
  `G(x) = G(Y) ∏_{j<N} (x + j)^(j+1) / Γ(Y)^N` for `Y = x + N`.  `N` (`barnesShift`) is taken
  with `Y > n + 1`, `n = glaisherArg w = 8 j`, `j = glaisherTerms w` — the argument and the
  number of terms of the Glaisher–Kinkelin constant.
* **The expansion** (DLMF 5.17.5) at `y = Y − 1`:
  `ln G(y + 1) = y²/4 + y ln Γ(y + 1) − (y (y + 1)/2 + 1/12) ln y − ln A − μ(y)`, with
  `μ(y) = τ₁ − τ₂ + ⋯`, `τ_k = |B_{2k+2}| / (2k (2k + 1) (2k + 2) y^{2k})` — the terms of the
  constant (`glaisherTermEncl`), summed by `altSumLoop`; they envelop the remainder at every
  real `y > 0` (`Theory/Transcendental/BarnesG.lean`).  So

    `ln |G(x)| = y²/4 + (x − 1) ln Γ(Y) − (y (y + 1)/2 + 1/12) ln y − ln A − μ(y) + ln P`,

  `P = ∏_{j<N} |x + j|^(j+1)`.
* **The pieces.**  `ln Γ(Y)` by Stirling's series (`stirlingEnclWith`) and `½ ln (2π)`; `ln A`
  by `glaisherKinkelinLnEnclWith`; the three series share one table of tangent numbers.  `P`
  by `barnesProdLo`: lower bounds of the suffix products `S ← S |x + j|`, `W ← W S` for
  `j = N − 1, …, 0`, every product rounded down — `|x + j|` is formed exactly when it has at
  most `2V` bits (`barnesFrac`), so that `S |x + j|` is a short multiplication and `W S` the one
  full multiplication of a step — with the parity of the negative factors, which is the sign of
  `G(x)`; the upper bound of `P` comes from the count of the roundings (`glaisherUpper`, as for
  the products of the constant).
* **Precision.**  `V = w + 3 eb + 64`, `eb` the bits of `|x|` and of `N + n + 3`: the terms
  are of size `Y² ln Y`.

The proofs: `Equiv/BarnesGBracket.lean` (the enclosure, at every level) and
`Equiv/BarnesGWidth.lean` (the width tends to `0`).  The function is in `AzBigExpFloat/BarnesG.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The non-negative part of an integer, as a natural. -/
def azIntPos (e : AzInt) : Nat := if e.sign then e.abs.toNat else 0

/-- The shift `N` at `n` terms' argument: `x + N > n + 1`. -/
def barnesShift (x : AzBigExpFloat) (n : Nat) : Nat :=
  azIntPos ((AzNat.ofNat (n + 2)).toAzInt - truncToAzInt x)

/-- **The argument of the bracket**, as it enters: `X V` an enclosure of `x` of width at most
`2^(−V)`, `shift n` a shift `N` with `x + N > n + 1`, `frac V k` the sign of `x + k` (`true`:
negative) with a lower bound of `|x + k|` within the factor `e^(10u)`, `u = 2^(−V)` (`none`
when the sign is not decided), and `eb`, the bits of `|x|`. -/
structure BarnesIn where
  X : Nat → Encl
  shift : Nat → Nat
  frac : Nat → Nat → Option (Bool × AzBigExpFloat)
  eb : Nat

/-- The sign of `x + k` and a lower bound of `|x + k|` for a float `x`: the exact sum when it
has at most `2V` bits, else the lower end of its enclosure at `V` bits. -/
def barnesFrac (V : Nat) (x : AzBigExpFloat) (k : Nat) : Option (Bool × AzBigExpFloat) :=
  let K := ofAzNat (AzNat.ofNat k)
  if exactSumPrec x K ≤ 2 * V then
    let d := exactAdd x K
    if lt zero d then some (false, d) else if lt d zero then some (true, -d) else none
  else (fracOfEncl (Encl.add V (Encl.exact x) (Encl.nat k))).map fun t => (t.1, t.2.1)

/-- A float as the argument of the bracket. -/
def barnesIn (x : AzBigExpFloat) : BarnesIn where
  X := fun _ => Encl.exact x
  shift := barnesShift x
  frac := fun V k => barnesFrac V x k
  eb := azIntPos (expOf x)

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

/-- `(neg, L)`: the sign of `G(x)` and an enclosure of `ln |G(x)|` at level `w`, for an
argument `x` that is not an integer `≤ 0`. -/
def barnesGLnEnclOf (A : BarnesIn) (w : Nat) : Option (Bool × Encl) :=
  let j := glaisherTerms w
  let n := glaisherArg w
  let N := A.shift n
  let eb := max A.eb ((N + n + 3).log2 + 1)
  let V := w + 3 * eb + 64
  let X := A.X V
  let Y := Encl.add V X (Encl.nat N)
  let y := Encl.sub V Y (Encl.exact one)
  match barnesProdLo V (A.frac V) N one one false with
  | none => none
  | some (neg, wlo) =>
    let lnP := lnOfEncl (wlo, glaisherUpper V wlo (16 * N * N)) V
    let lny := lnOfEncl y V
    let T := AzNat.tangentNumbers (j + 1)
    let tol := powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)
    let St := stirlingEnclWith V (j + 1) T Y tol
    let ln2pi := lnOfEncl (Encl.mul V (Encl.nat 2) (Encl.pi V)) V
    let lnGam := Encl.add V St (Encl.half ln2pi)
    let y2 := Encl.mul V y y
    let inv2 := Encl.div V (Encl.exact one) y2
    let S := altSumLoop V (glaisherTermEncl V T y2) inv2 tol (j - 1) 1 (Encl.mul V inv2 inv2)
      (Encl.exact zero)
    let lnA := glaisherKinkelinLnEnclWith w T
    let c := Encl.add V (Encl.half (Encl.mul V y Y)) (Encl.div V (Encl.exact one) (Encl.nat 12))
    let t2 := Encl.mulPos V (Encl.sub V X (Encl.exact one)) (clampNonneg lnGam.1, lnGam.2)
    let t3 := Encl.mulPos V c (clampNonneg lny.1, lny.2)
    some (neg, Encl.add V (Encl.sub V (Encl.sub V (Encl.sub V
      (Encl.add V (Encl.half (Encl.half y2)) t2) t3) lnA) S) lnP)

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
