/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.CauchyIndex

@[expose] public section

/-!
# Computable real-root count on `AzPolynomial`

Computable functions counting the (distinct) real roots of a polynomial,
derived from **BPR Theorem 2.50 (Sturm)**:

`Var(SRemS(P, P'); a, b) = #{distinct roots of P in (a, b)}`.

We expose:
* `numRootsOn P a b` for the open-interval count, with `a, b : ExtendedPoint K`.
* `numRoots P` for the full real line, equal to `numRootsOn P .negInf .posInf`.

Internally these reduce to `cauchyIndexOnSRem P.derivative P` (BPR Theorem 2.58
gives `Var(SRemS(P, P'); a, b) = Ind(P'/P; a, b)`, and Sturm identifies
this Cauchy index with the root count).
-/

namespace Azurite.AzPolynomial

open Azurite.BPR (ExtendedPoint)

/-- **Computable real-root count on an open interval.** `numRootsOn P a b`
    computes `#{distinct real roots of P in (a, b)} : ℤ` via Sturm's
    theorem (BPR Theorem 2.50). -/
def numRootsOn {K : Type _} [Field K] [LinearOrder K] [DecidableEq K]
    [PolynomialDerivative K]
    (P : AzPolynomial K) (a b : ExtendedPoint K) : ℤ :=
  cauchyIndexOnSRem P.derivative P a b

/-- **Computable real-root count on the full real line.**
    `numRoots P = numRootsOn P −∞ +∞`. -/
def numRoots {K : Type _} [Field K] [LinearOrder K] [DecidableEq K]
    [PolynomialDerivative K] (P : AzPolynomial K) : ℤ :=
  numRootsOn P .negInf .posInf

/-- Real-root count for `AzPolynomial AzInt` with `AzRat`-endpoints, computed by
    lifting to `AzPolynomial AzRat` via `mapAzIntToAzRat`. -/
def numRootsOnInt (P : AzPolynomial AzInt) (a b : ExtendedPoint AzRat) : ℤ :=
  numRootsOn (mapAzIntToAzRat P) a b

/-- Real-root count for `AzPolynomial AzInt` on the full line, computed via
    `mapAzIntToAzRat`. -/
def numRootsInt (P : AzPolynomial AzInt) : ℤ :=
  numRoots (mapAzIntToAzRat P)

/-! ## Worked examples -/

end Azurite.AzPolynomial
