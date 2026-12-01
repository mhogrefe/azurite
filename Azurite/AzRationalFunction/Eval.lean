/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRationalFunction.Parse
public import Azurite.AzPolynomial.Eval
public import Azurite.AzInt.Pow

@[expose] public section

/-!
# Evaluation at a point

`AzPolynomial.evalAzRat`: evaluate an integer polynomial at a rational
point `a/b` through the house `evalSpecial` (homogenized Horner,
`evalSpecial p a b = bⁿ · p(a/b)`) — all-integer arithmetic with a single
rational normalization at the end (no per-step gcd reductions).

`AzRationalFunction.evalAzRat` / `evalAzInt`: evaluate a rational function,
returning `none` at a pole (where the denominator part vanishes) and the
exact rational value otherwise.
-/

namespace Azurite.AzPolynomial

/-- Evaluate an integer polynomial at a rational point `x = ±a/b`:
`p(a/b) = evalSpecial p a b / b^n` — the house homogenized Horner
(`evalSpecial p a b = bⁿ · p(a/b)`, all-integer), with a single rational
normalization at the end. -/
def evalAzRat (p : AzPolynomial AzInt) (x : AzRat) : AzRat :=
  let a : AzInt := ⟨x.sign, x.num, x.zero_sign⟩
  let b : AzInt := ⟨true, x.den, fun _ => rfl⟩
  AzRat.ofAzInts (p.evalSpecial a b) (b.pow (p.coeffs.size - 1))

end Azurite.AzPolynomial

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

/-- Evaluate at a rational point; `none` at a pole. -/
def evalAzRat (r : AzRationalFunction) (x : AzRat) : Option AzRat :=
  let d := AzPolynomial.evalAzRat r.den x
  if d = 0 then none
  else some (r.factor * (AzPolynomial.evalAzRat r.num x / d))

/-- Evaluate at an integer point; `none` at a pole. All-integer Horner on
the two parts, one rational normalization. -/
def evalAzInt (r : AzRationalFunction) (z : AzInt) : Option AzRat :=
  let d := AzPolynomial.eval r.den z
  if d = 0 then none
  else some (r.factor * AzRat.ofAzInts (AzPolynomial.eval r.num z) d)

end Azurite.AzRationalFunction
