/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Multivariate polynomial gcd over `AzInt` (`ℤ[x_0, …, x_{n-1}]`), via full
  descent to the nested univariate tower.

  ## Architecture

  `AzMvPolynomial n AzInt ord` is converted **once** to the nested tower

    `NestedPoly n = AzPolynomial (AzPolynomial (… AzInt))`   (`n` levels),

  where the recursive `NormalizedGcd` machinery
  (`Azurite/AzPolynomial/GcdTower.lean`) and the tower `ExactDiv` instances
  apply level-by-level; the normalized gcd is computed there and converted
  back. Each descent step peels off the **first** variable: `x_0` becomes
  the *outer* univariate indeterminate and `x_{k+1} ↦ x_k` in the
  coefficients — exactly the orientation of `AzMvPolynomial.finSuccEquiv`
  and of Mathlib's `MvPolynomial.finSuccEquiv`, so the Phase-3 correctness
  proof can transport along the existing
  `Equiv/FinSuccEquiv`/`MvPolynomial.finSuccEquiv` bridges. Reading the
  tower inside-out, `NestedPoly n = ℤ[x_{n-1}][x_{n-2}]…[x_0]`. The `n = 0`
  collapse is the constant-extraction of `finZeroAlgEquiv` (forward:
  `eval₂ (RingHom.id) Fin.elim0`; back: `C`).

  Because typeclass resolution cannot recurse over a `ℕ` index by itself,
  the tower carrier is packaged as a bundled structure `GcdRing` (carrier +
  `CommRing`/`DecidableEq`/`IsDomain`/`ExactDiv`/`NormalizedGcd`), built by
  recursion (`intTower`), with the fields registered as instances.

  ## Canonical form

  `AzMvPolynomial.gcd P Q` returns the gcd normalized per the convention of
  `Azurite/Algorithm/NormalizedGcd.lean`: content = normalized gcd of
  contents, and the leading coefficient of the nested representation —
  i.e. the iterated leading coefficient with respect to `x_0`, then `x_1`,
  … — is positive. In particular `gcd P 0` is the normalized `P` and
  `gcd 0 0 = 0`.
-/
module

public import Azurite.AzMvPolynomial.Derivative
public import Azurite.AzPolynomial.FastMul
public import Azurite.AzMvPolynomial.Equiv.ExactDivCR
public import Azurite.AzMvPolynomial.FinSuccEquiv
public import Azurite.AzMvPolynomial.OfAzPolynomial
public import Azurite.AzMvPolynomial.ParsableCoeff.AzInt
public import Azurite.AzPolynomial.GcdTower

@[expose] public section

namespace Azurite

/-- A carrier bundled with every instance the nested-tower gcd needs. The
    fields are registered as instances, so `NestedPoly n` below picks them
    up by projection. -/
structure GcdRing where
  /-- The carrier type of this tower level. -/
  carrier : Type
  [commRing : CommRing carrier]
  [decEq : DecidableEq carrier]
  [isDomain : IsDomain carrier]
  [exactDiv : Azurite.ExactDiv carrier]
  [normalizedGcd : NormalizedGcd carrier]
  [mulConfig : Azurite.AzPolynomial.AzPolynomialMulConfig carrier]

attribute [instance] GcdRing.commRing GcdRing.decEq GcdRing.isDomain
  GcdRing.exactDiv GcdRing.normalizedGcd GcdRing.mulConfig

/-- One tower step: adjoin one (outer) polynomial variable. All five
    instance fields are inherited from the coefficient level by the
    `AzPolynomial` instance chain. -/
@[reducible] def GcdRing.step (S : GcdRing) : GcdRing :=
  { carrier := AzPolynomial S.carrier
    commRing := inferInstance
    decEq := inferInstance
    isDomain := inferInstance
    exactDiv := inferInstance
    normalizedGcd := inferInstance
    mulConfig := inferInstance }

/-- The `AzInt`-based nested polynomial tower: `ℤ`, `ℤ[x]`, `ℤ[x][T]`, … -/
@[reducible] def intTower : ℕ → GcdRing
  | 0 =>
    { carrier := AzInt
      commRing := inferInstance
      decEq := inferInstance
      isDomain := inferInstance
      exactDiv := inferInstance
      normalizedGcd := inferInstance
      mulConfig := inferInstance }
  | n + 1 => (intTower n).step

/-- The `n`-level nested tower carrier,
    `AzPolynomial (AzPolynomial (… AzInt))` — inside-out,
    `ℤ[x_{n-1}][x_{n-2}]…[x_0]` (variable `x_0` outermost). -/
abbrev NestedPoly (n : ℕ) : Type := (intTower n).carrier

/-- Definitional repackaging: view an `(n+1)`-level nested polynomial as a
    univariate polynomial over the `n`-level carrier. `NestedPoly (n+1)`
    *is* `AzPolynomial (NestedPoly n)` definitionally, but instance search
    does not unfold the tower, so statements mixing the two spellings (e.g.
    products of a `C`-embedded scalar with a nested polynomial) need this
    seam made explicit. -/
def nestedDown {n : ℕ} (q : NestedPoly (n + 1)) :
    AzPolynomial (NestedPoly n) := q

namespace AzMvPolynomial

variable {ord : MonomialOrder}

/-- Descend a flat `n`-variable polynomial over `AzInt` to the nested tower
    `NestedPoly n`, peeling the first variable at each step
    (`finSuccEquiv` orientation: `x_0` outermost). -/
def toNested : (n : ℕ) → AzMvPolynomial n AzInt ord → NestedPoly n
  | 0, p => p.eval₂ (RingHom.id AzInt) Fin.elim0
  | n + 1, p =>
    (AzPolynomial.normalize ((finSuccEquiv p).coeffs.map (toNested n)) :
      AzPolynomial (NestedPoly n))

/-- Ascend from the nested tower back to the flat `n`-variable polynomial
    (inverse orientation of `toNested`: the outer indeterminate becomes
    `x_0`, coefficient variables shift up by one). -/
def ofNested : (n : ℕ) → NestedPoly n → AzMvPolynomial n AzInt ord
  | 0, a => AzMvPolynomial.C a
  | n + 1, q =>
    finSuccEquivSymm
      (AzPolynomial.normalize
        ((q : AzPolynomial (NestedPoly n)).coeffs.map (ofNested n)))

/-- **Multivariate normalized gcd over `AzInt`**: descend both inputs to
    the nested univariate tower once, take the recursive normalized gcd
    there (`NormalizedGcd (NestedPoly n)`, i.e. `ngcdPoly` at every level
    over the `AzInt` base), and ascend back. Canonical form: see the module
    docstring. -/
def gcd {n : ℕ} (P Q : AzMvPolynomial n AzInt ord) :
    AzMvPolynomial n AzInt ord :=
  ofNested n (NormalizedGcd.ngcd (toNested n P) (toNested n Q))

/-- **The normalized representative** of the associate class of `P`
(canonical form: iterated leading coefficient positive — see the module
docstring). `gcd P 0 = normalized P` and `gcd P P = normalized P`
(`Equiv/Gcd`). -/
def normalized {n : ℕ} (P : AzMvPolynomial n AzInt ord) :
    AzMvPolynomial n AzInt ord :=
  ofNested n (NormalizedGcd.norm (toNested n P))

/-- **Content with respect to the first variable** `x_0`: the normalized
gcd (in `ℤ[x_1, …, x_n]`, i.e. as an `n`-variable polynomial with the
variables *shifted down by one*) of the coefficients of `P` viewed as a
univariate polynomial in `x_0` — the `finSuccEquiv` orientation, matching
`toNested`. The content of `0` is `0`; the content is always normalized. -/
def content {n : ℕ} (P : AzMvPolynomial (n + 1) AzInt ord) :
    AzMvPolynomial n AzInt ord :=
  ofNested n (Azurite.AzPolynomial.contentGen (nestedDown (toNested (n + 1) P)))

/-- **Primitive part with respect to the first variable** `x_0`: `P`
divided (exactly) by its content — the *sign-keeping* convention of
Mathlib's `Polynomial.primPart` and BPR's `pp(P)`, so that
`C(content P) · primitivePart P = P` holds exactly (`Equiv/Gcd`,
`toNested_content_mul_primitivePart`). Unlike Mathlib (where
`primPart 0 = 1`), `primitivePart 0 = 0`. -/
def primitivePart {n : ℕ} (P : AzMvPolynomial (n + 1) AzInt ord) :
    AzMvPolynomial (n + 1) AzInt ord :=
  let X := nestedDown (toNested (n + 1) P)
  ofNested (n + 1)
    (Azurite.AzPolynomial.divByRingElt
      (Azurite.AzPolynomial.contentGen X) X)

/-- **Primitivity test** (with respect to the first variable): whether the
content is `1`. Since the content is normalized, this is equivalent to the
content being a unit — i.e. `Polynomial.IsPrimitive` of the represented
nested polynomial (`Equiv/Gcd`, `isPrimitive_iff`). -/
def isPrimitive {n : ℕ} (P : AzMvPolynomial (n + 1) AzInt ord) : Bool :=
  content P == 1

/-- **Coprimality test** over the fraction field `ℚ(x_0, …, x_{n-1})`
(i.e. after clearing the integer content): the normalized gcd is a
*nonzero constant*, so `P` and `Q` share no common factor of positive
total degree. This is the faithful multivariate analogue of the univariate
`AzPolynomial.coprime` — lifting a univariate polynomial does not affect it
(`Equiv/Gcd`, `coprime_toAzMvPolynomial`) — and, like the univariate
test, it is exactly what squarefreeness requires. In particular
`coprime (2x) (2) = true` and `coprime (2x) (2y) = true`: the shared
content `2` is a unit over `ℚ`. (Whether the contents themselves are
coprime is the separate concern of `content` / `isPrimitive`.) The nonzero
guard makes `coprime 0 0 = false`. Decides that `gcd P Q` becomes a **unit**
over `ℚ[x⃗]` (`Equiv/Gcd`, `coprime_iff`) — the content-cleared /
fraction-field coprimality (equivalent to `IsRelPrime` of the `ℚ[x⃗]`
images, whose easy direction is `coprime_of_isRelPrime`). -/
def coprime {n : ℕ} (P Q : AzMvPolynomial n AzInt ord) : Bool :=
  let g := gcd P Q
  g != 0 && g.totalDegree == 0

/-- **Gcd and gcd-free part** (the univariate `GcdImpl.gcdGcdFreePart`
convention): the pair `(g, P / g)` where `g = gcd P Q` is the normalized
gcd and the second component is the exact quotient of `P` by `g` — the
*canonical* gcd-free part, the single cofactor of `P` by the gcd (`0` when
`g = 0`, i.e. when `P = Q = 0`). Satisfies
`g · (P/g)-image = P-image` unconditionally (`Equiv/Gcd`,
`gcdGcdFreePart_spec`). -/
def gcdGcdFreePart {n : ℕ} (P Q : AzMvPolynomial n AzInt ord) :
    AzMvPolynomial n AzInt ord × AzMvPolynomial n AzInt ord :=
  let g := gcd P Q
  (g, if g = 0 then 0 else Azurite.ExactDiv.exactDiv P g)

/-- **The gradient gcd**: the normalized gcd of `P` together with *all* its
partial derivatives `∂P/∂x_j` (`j : Fin n`) — computed by folding
`AzMvPolynomial.gcd` over `P` and the whole gradient. The full gradient is
essential: a single partial misses squares in the other variables (e.g.
`∂(x₁²)/∂x₀ = 0`). Named so the squarefreeness spec can refer to it. For
`n = 0` the gradient is empty, so the fold returns `P` itself (un-normalized:
`gcd`-normalization is only applied at the fold steps, of which there are
none). -/
def squarefreeGradientGcd {n : ℕ} (P : AzMvPolynomial n AzInt ord) :
    AzMvPolynomial n AzInt ord :=
  (List.finRange n).foldl
    (fun acc j => AzMvPolynomial.gcd acc (AzMvPolynomial.pderivGeneral j P)) P

/-- **Squarefreeness test** (fraction-field / characteristic-`0` notion,
consistent with `coprime`): `P` is squarefree iff the gcd of `P` with its
whole gradient is a **nonzero constant**, i.e. `P` shares no factor of
positive total degree with any partial derivative. For `n = 1` this is
`gcd(P, ∂₀P)` nonzero-constant (the univariate `AzPolynomial.isSquarefree`);
for `n = 0` it is `P ≠ 0 ∧ totalDegree = 0`. Like `coprime`, the integer
content is ignored (it is a unit over `ℚ`): `4·x` is squarefree. The zero
polynomial is not squarefree. -/
def isSquarefree {n : ℕ} (P : AzMvPolynomial n AzInt ord) : Bool :=
  let g := squarefreeGradientGcd P
  g != 0 && (g.totalDegree == 0)

end AzMvPolynomial

end Azurite
