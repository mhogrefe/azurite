/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.Parse
public import Azurite.AzMvPolynomial.Derivative

@[expose] public section

/-!
# Partial derivatives of multivariate rational functions

The partial derivative `∂/∂xⱼ` of an `AzMvRationalFunction`, via the quotient
rule through a single normalization: the integer-polynomial combination
`(∂ⱼN)·D − N·(∂ⱼD)` over `D²`, with the constant rational factor multiplying
through unchanged (it is constant in every variable, so its derivative
contributes nothing). Junk-free: the denominator is always nonzero.

This is the multivariate, per-variable generalization of the univariate
`derivative`; `AzMvPolynomial.pderivGeneral j` supplies the polynomial partial
derivative. It needs only `ofNumDen` and polynomial arithmetic (no field), so
it precedes `Instances`.
-/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- **Partial derivative** `∂r/∂xⱼ` — the quotient rule through one
normalization. -/
def pderiv (r : AzMvRationalFunction n ord) (j : Fin n) : AzMvRationalFunction n ord :=
  let T := AzMvPolynomial.pderivGeneral j r.num * r.den
    - r.num * AzMvPolynomial.pderivGeneral j r.den
  ofNumDen
    ((⟨r.factor.sign, r.factor.num, r.factor.zero_sign⟩ : AzInt) • T)
    ((⟨true, r.factor.den, fun _ => rfl⟩ : AzInt) • (r.den * r.den))

end Azurite.AzMvRationalFunction
