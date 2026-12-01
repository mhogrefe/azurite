/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.Instances

@[expose] public section

/-!
# Composition of multivariate rational functions

Substitute a **tuple** `s : Fin n → AzMvRationalFunction m ord'` of rational
functions into an `n`-variable rational function `r : AzMvRationalFunction n ord`,
producing an `AzMvRationalFunction m ord'`. This is the multivariate
generalization of the univariate `comp`.

It is built directly from the field arithmetic: a composition kernel `evalMv`
evaluates an integer polynomial at the tuple `s`, valued in the *field*
`AzMvRationalFunction m ord'` (each monomial `∏ᵢ (s i)^{eᵢ}` via
`MonicMonomial.eval`, each integer coefficient via `ofAzInt`); then
`comp r s = factor · (evalMv num s / evalMv den s)`.

No pole guard is needed: field division by `0` is `0`, so `comp` collapses to
`0` exactly when the denominator vanishes at `s` — the same junk convention as
the univariate `comp`. (This file necessarily sits after `Instances`: the
`MonicMonomial.eval` product needs the `CommMonoid` from the `Field` instance,
and `Arithmetic`/`Equiv.Arithmetic` precede `Instances` in the import graph.)
-/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

variable {n m : ℕ} {ord ord' : MonomialOrder}

/-- **Composition kernel**: evaluate an integer polynomial `p` at the tuple `s`,
valued in the field `AzMvRationalFunction m ord'`. Each term contributes
`(coeff : AzMvRationalFunction) · ∏ᵢ (s i)^{exponentᵢ}`. -/
def evalMv (p : AzMvPolynomial n AzInt ord) (s : Fin n → AzMvRationalFunction m ord') :
    AzMvRationalFunction m ord' :=
  p.terms.foldl (fun acc t => acc + ofAzInt t.coeff.val * t.monic.eval s) 0

/-- **Composition** `r ∘ s`: substitute the tuple `s` for the variables of `r`.
Evaluate the numerator and denominator parts at `s` and divide, scaling by the
rational factor. `0` (junk) when the denominator part vanishes at `s`. -/
def comp (r : AzMvRationalFunction n ord) (s : Fin n → AzMvRationalFunction m ord') :
    AzMvRationalFunction m ord' :=
  ofAzRat r.factor * (evalMv r.num s / evalMv r.den s)

end Azurite.AzMvRationalFunction
