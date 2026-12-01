/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.Parse
public import Azurite.AzMvPolynomial.Eval
public import Azurite.AzMvPolynomial.Cast

@[expose] public section

/-!
# Evaluation at a point

`AzMvPolynomial.evalAzRat`: evaluate an integer multivariate polynomial at a
rational point `x : Fin n → AzRat` — cast the `AzInt` coefficients to `AzRat`
(`mapAzIntToAzRat`) and run the direct sum-of-monomials `AzMvPolynomial.eval`.

`AzMvRationalFunction.evalAzRat` / `evalAzInt`: evaluate a rational function at
a rational / integer tuple, returning `none` at a pole (where the denominator
part vanishes) and the exact rational value `factor · num(x)/den(x)` otherwise.
The integer-point evaluator uses the all-integer `AzMvPolynomial.eval` on the
two parts with a single rational normalization.
-/

namespace Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- Evaluate an integer multivariate polynomial at a rational point: cast the
`AzInt` coefficients to `AzRat` and evaluate. -/
def evalAzRat (p : AzMvPolynomial n AzInt ord) (x : Fin n → AzRat) : AzRat :=
  (p.mapAzIntToAzRat).eval x

end Azurite.AzMvPolynomial

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- Evaluate at a rational tuple; `none` at a pole. -/
def evalAzRat (r : AzMvRationalFunction n ord) (x : Fin n → AzRat) : Option AzRat :=
  let d := AzMvPolynomial.evalAzRat r.den x
  if d = 0 then none
  else some (r.factor * (AzMvPolynomial.evalAzRat r.num x / d))

/-- Evaluate at an integer tuple; `none` at a pole. All-integer evaluation on
the two parts, one rational normalization. -/
def evalAzInt (r : AzMvRationalFunction n ord) (z : Fin n → AzInt) : Option AzRat :=
  let d := AzMvPolynomial.eval r.den z
  if d = 0 then none
  else some (r.factor * AzRat.ofAzInts (AzMvPolynomial.eval r.num z) d)

end Azurite.AzMvRationalFunction
