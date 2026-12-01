/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Resultant
public import Azurite.AzPolynomial.Translate
public import Azurite.AzPolynomial.NegateRoots
public import Azurite.AzPolynomial.ScaleRoots
public import Azurite.AzPolynomial.InvertRoots
public import Azurite.AzPolynomial.Equiv.ExactDiv
public import Azurite.AzPolynomial.Equiv.Algebra
public import Azurite.AzPolynomial.Equiv.Monomial
public import Azurite.AzPolynomial.Parse

@[expose] public section

/-!
# Composed Sum and Composed Product

The binary root operations: for `P, Q ∈ R[x]` with roots `α` (of `P`) and `β`
(of `Q`), `composedSum P Q` has roots `α + β` and `composedProduct P Q` has
roots `α · β` (over each pair, with multiplicity; for the product, roots of `Q`
at `0` are dropped). These are the classical *composed sum* and *composed
product*, computed as univariate resultants over the polynomial coefficient
ring `AzPolynomial R` itself:

* `composedSum P Q = Res_y(P(y), Q(x − y))`,
* `composedProduct P Q = Res_y(P(y), y^m · Q(x / y))` where `m = deg Q`.

The companion operations `composedDifference` (roots `α − β`) and
`composedQuotient` (roots `α / β`, encoded fraction-free as `α = x · β`) are
*fusions* of the obvious compositions, each one coefficient pass cheaper:

* `composedDifference P Q = Res_y(P(y), Q(y − x))` — equals
  `composedSum P (negateRoots Q)`, but the negation cancels into the
  translation, so no `negateRoots` pass is needed;
* `composedQuotient P Q = Res_y(P(y), x^m · Q(y / x))` — equals
  `composedProduct P (invertRoots Q)` where defined, but the two coefficient
  reversals cancel, so neither `invertRoots` pass is performed (and no
  normalization strip occurs: the leading `y`-coefficient is `b_m`).
  When `P(0) = 0` and `Q(0) = 0` (the indeterminate `0 / 0`), the result is
  the zero polynomial.

All four bivariate arguments are built from the unary root-manipulation
toolkit over the coefficient ring `R[x]`: writing `P ↦ P(y)` for the
coefficient embedding `map CRingHom`,

* `Q(x − y)` is `(negateRoots (Q(y))).translate X` — negate the roots of
  `Q(y)`, then shift them by the constant-in-`y` element `x`;
* `Q(y − x)` is `(Q(y)).translate X` — just the shift;
* `y^m · Q(x / y)` is `scaleRoots (invertRoots (Q(y))) X 1` — invert the roots
  of `Q(y)`, then scale them by `x`;
* `x^m · Q(y / x)` is `scaleRoots (Q(y)) X 1` — just the scaling.

The resultant runs fraction-free over `R[x]` via the signed subresultant
algorithm, using the `ExactDiv (AzPolynomial R)` instance (which requires `R`
to be an integral domain with exact division — concretely `AzInt`).

**Application:** if `P, Q ∈ ℤ[x]` are defining polynomials of algebraic numbers
`α` and `β`, then `composedSum P Q` and `composedProduct P Q` are defining
polynomials of `α + β` and `α · β`; combined with `negateRoots` and
`invertRoots` this yields `α − β` and `α / β` as well.

## Main definitions

- `AzPolynomial.CRingHom` — `C` bundled as a ring hom `R →+* AzPolynomial R`
- `AzPolynomial.composedSum p q` — roots `α + β`
- `AzPolynomial.composedProduct p q` — roots `α · β`
- `AzPolynomial.composedDifference p q` — roots `α − β`
- `AzPolynomial.composedQuotient p q` — roots `α / β`
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R]
  [Azurite.AzPolynomial.AzPolynomialMulConfig R]

/-- The constant-polynomial embedding `C`, bundled as a ring homomorphism
`R →+* AzPolynomial R`. Used to view `P ∈ R[x]` as a polynomial in a new
variable `y` with coefficients in `R[x]`, via `map CRingHom`. -/
def CRingHom : R →+* AzPolynomial R where
  toFun := C
  map_one' := toPoly_inj.mp (by rw [toPoly_C, toPoly_one, Polynomial.C_1])
  map_mul' a b := toPoly_inj.mp (by
    rw [toPoly_C, toPoly_mul, toPoly_C, toPoly_C, Polynomial.C_mul])
  map_zero' := toPoly_inj.mp (by rw [toPoly_C, toPoly_zero, Polynomial.C_0])
  map_add' a b := toPoly_inj.mp (by
    rw [toPoly_C, toPoly_add, toPoly_C, toPoly_C, Polynomial.C_add])

@[simp] theorem CRingHom_apply (c : R) : CRingHom c = C c := rfl

variable [IsDomain R] [Azurite.ExactDiv R]

/-- **Composed sum.** The roots of `composedSum P Q` are the pairwise sums
`α + β` of the roots of `P` and `Q` (with multiplicity), computed as the
resultant `Res_y(P(y), Q(x − y))` over the coefficient ring `R[x]`. -/
def composedSum (P Q : AzPolynomial R) : AzPolynomial R :=
  resultant (P.map CRingHom) ((negateRoots (Q.map CRingHom)).translate X)

/-- **Composed product.** The roots of `composedProduct P Q` are the pairwise
products `α · β` of the roots of `P` and the *nonzero* roots of `Q` (with
multiplicity; roots of `Q` at `0` are dropped by the inversion), computed as
the resultant `Res_y(P(y), y^m · Q(x/y))` over the coefficient ring `R[x]`. -/
def composedProduct (P Q : AzPolynomial R) : AzPolynomial R :=
  resultant (P.map CRingHom) (scaleRoots (invertRoots (Q.map CRingHom)) X 1)

/-- **Composed difference.** The roots of `composedDifference P Q` are the
pairwise differences `α − β` (with multiplicity), computed as the resultant
`Res_y(P(y), Q(y − x))`. Fused form of `composedSum P (negateRoots Q)`: the
negation cancels into the translation, saving a coefficient pass. -/
def composedDifference (P Q : AzPolynomial R) : AzPolynomial R :=
  resultant (P.map CRingHom) ((Q.map CRingHom).translate X)

/-- **Composed quotient.** The roots of `composedQuotient P Q` are the pairwise
quotients `α / β` for nonzero roots `β` of `Q` (with multiplicity; encoded
fraction-free: `z` is a root iff `α = z · β` for some root pair), computed as
the resultant `Res_y(P(y), x^m · Q(y/x))`. Fused form of
`composedProduct P (invertRoots Q)`: the two coefficient reversals cancel, so
no inversion pass is performed. If both `P` and `Q` have `0` as a root (the
indeterminate `0 / 0`), the result is the zero polynomial. -/
def composedQuotient (P Q : AzPolynomial R) : AzPolynomial R :=
  resultant (P.map CRingHom) (scaleRoots (Q.map CRingHom) X 1)

/-- **Coefficient elimination.** Given defining polynomials `Ps = [P₀, …, Pₙ]`
(little-endian, like a coefficient array: `Pᵢ` has the coefficient `cᵢ` among
its roots), returns a polynomial over `R` whose roots form a **superset** of
the roots of `F = ∑ cᵢ xⁱ` — for *every* choice of roots `cᵢ`, so the output
covers all conjugate variants of `F` at once. This reduces root-finding for
polynomials with algebraic coefficients to root-finding over `R` (plus root
selection).

Computed as an iterated resultant cascade in Horner order, with a bivariate
accumulator `A ∈ R[x][y]` whose `y`-roots track the possible Horner values
`cₖ + x(cₖ₊₁ + x(⋯ cₙ))`: each step scales the accumulated roots by `x`
(`scaleRoots A X 1`) and composed-sums with the next coefficient's defining
polynomial — `composedSum` instantiated at the coefficient ring
`AzPolynomial R` itself, running fraction-free through the nested `ExactDiv`
instance. A root `z` of `F` makes the Horner value `0`, so the answer is the
constant `y`-coefficient of the final accumulator.

Degenerate cases are honest: an empty list means `F = 0` (every `z` is a
root), and a `P₀` vanishing at `0` allows `c₀ = 0`; when every `z` must be
covered the output is the zero polynomial. -/
def eliminateCoeffs (Ps : List (AzPolynomial R)) : AzPolynomial R :=
  match Ps.reverse with
  | [] => 0
  | Pn :: rest =>
    (rest.foldl (fun A Pk => composedSum (Pk.map CRingHom) (scaleRoots A X 1))
      (Pn.map CRingHom)).coeff 0

end Azurite.AzPolynomial
