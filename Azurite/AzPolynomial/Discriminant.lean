/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMatrix.DetDispatch
public import Azurite.AzPolynomial.NewtonMatrix
public import Azurite.AzInt.ExactDiv

@[expose] public section

/-!
# Discriminant of a monic polynomial (computable)

For a monic polynomial `P : AzPolynomial R` of degree `p`, the
discriminant is the determinant of the `p × p` Hankel matrix of Newton
sums `Newt_0(P)` (BPR §4.1). Using the Vandermonde identity
`V Vᵀ = Newt_0(P)`, we get
`det(V Vᵀ) = det(V)² = ∏_{i<j} (αᵢ − αⱼ)² = disc(P)`.

This is the computable analog of the noncomputable
`Azurite.BPR.Chapter4.disc` over `[Field K]`.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R] [AzMatrix.HasDet R]

/-- **Computable discriminant of a monic polynomial.** For a monic
    polynomial `P` of degree `p`, returns
    `det(P.newtMatMonic p) = det(Newt_0(P)) = ∏_{i<j} (αᵢ − αⱼ)²`,
    where the `αᵢ` are the roots of `P` in an algebraic closure.

    For degree `0` (constant polynomial `1`) the empty Hankel matrix has
    determinant `1`. The function is only mathematically meaningful when
    `P` is monic; for non-monic inputs, `newtonSumMonic` does not
    compute the true Newton sums. -/
def discriminantMonic (P : AzPolynomial R) : R :=
  (P.newtMatMonic P.natDegree).det

end Azurite.AzPolynomial
