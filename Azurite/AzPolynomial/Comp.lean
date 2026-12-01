/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.FastMul
public import Azurite.AzPolynomial.Mul
public import Azurite.AzPolynomial.Add
public import Azurite.AzPolynomial.Monomial
public import Azurite.AzPolynomial.Parse

@[expose] public section

/-!
# Polynomial Composition

Computes `p(q)` for univariate polynomials using Horner's method. This matches
`Polynomial.comp` from Mathlib: given `p = a₀ + a₁x + ⋯ + aₙxⁿ`, it returns
`a₀ + q·(a₁ + q·(a₂ + ⋯ + q·aₙ))`.

Horner's method performs `n` multiplications by `q` and `n` additions, where `n`
is the degree of `p`. Each multiplication has cost proportional to the product of
the degrees, so the total cost is O(deg(p) · deg(q) · deg(p)) in the worst case.

## Main Definition

- `AzPolynomial.comp p q`: computes the polynomial composition `p(q)`.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [DecidableEq R] [AzPolynomialMulConfig R]

/-- Computes the composition `p(q)` using Horner's method.
    Given `p = a₀ + a₁x + a₂x² + ⋯ + aₙxⁿ`, returns
    `a₀ + q·(a₁ + q·(a₂ + ⋯ + q·aₙ))`.

    Matches `Polynomial.comp` from Mathlib. -/
def comp (p q : AzPolynomial R) : AzPolynomial R :=
  p.coeffs.foldr (init := (0 : AzPolynomial R)) fun a acc => C a + acc * q

end Azurite.AzPolynomial
