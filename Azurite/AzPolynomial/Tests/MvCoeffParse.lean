/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.MvCoeffParse

/-! Tests of `Azurite.AzPolynomial.MvCoeffParse`. -/

namespace Azurite

open AzPolynomial AzMvPolynomial

section Tests

open AzPolynomial

private instance : Fact (4 ≤ 26) := ⟨by omega⟩

private abbrev MvInt4 := AzMvPolynomial 4 AzInt .Degrevlex

/-- Helper: parse a multivariate string into `MvInt4` using `AbcVar 4` (`a,b,c,d`). -/
private def mv (s : String) : MvInt4 :=
  (AzMvPolynomial.parseWith (n := 4) (R := AzInt) (ord := .Degrevlex)
    (AbcVar 4) s.toList).getD 0

-- Zero polynomial
#guard (0 : AzPolynomial MvInt4).toStrMvCoeffWith (AbcVar 4) == "0"

-- The example from the task description:
-- `(3*a+b) * x^2 + (-c) * x + (a+d)`
private def p_example : AzPolynomial MvInt4 :=
  monomial 2 (mv "3*a+b") + monomial 1 (mv "-c") + AzPolynomial.C (mv "a+d")

#guard p_example.toStrMvCoeffWith (AbcVar 4) == "(3*a+b)*x^2+(-c)*x+(a+d)"

-- Coefficient `1` with power is omitted: `x^2 + (a)*x + (b+c)`
private def p_one_coeff : AzPolynomial MvInt4 :=
  monomial 2 (mv "1") + monomial 1 (mv "a") + AzPolynomial.C (mv "b+c")

#guard p_one_coeff.toStrMvCoeffWith (AbcVar 4) == "x^2+(a)*x+(b+c)"

-- A single `x` term
private def p_x : AzPolynomial MvInt4 := monomial 1 (mv "1")
#guard p_x.toStrMvCoeffWith (AbcVar 4) == "x"

-- A pure constant 1 (edge case): rendered as `(1)` so the representation is nonempty
private def p_const_one : AzPolynomial MvInt4 := C (mv "1")
#guard p_const_one.toStrMvCoeffWith (AbcVar 4) == "(1)"

-- Parse round-trip on the flagship example
#guard (AzPolynomial.parseStrMvCoeffWith (AbcVar 4) (n := 4) (R := AzInt) (ord := .Degrevlex)
    "(3*a+b)*x^2+(-c)*x+(a+d)").map
      (·.toStrMvCoeffWith (AbcVar 4)) == some "(3*a+b)*x^2+(-c)*x+(a+d)"

-- Parse round-trip on the `coeff=1` omission example
#guard (AzPolynomial.parseStrMvCoeffWith (AbcVar 4) (n := 4) (R := AzInt) (ord := .Degrevlex)
    "x^2+(a)*x+(b+c)").map
      (·.toStrMvCoeffWith (AbcVar 4)) == some "x^2+(a)*x+(b+c)"

-- Zero polynomial round-trip
#guard (AzPolynomial.parseStrMvCoeffWith (AbcVar 4) (n := 4) (R := AzInt) (ord := .Degrevlex)
    "0").map (·.toStrMvCoeffWith (AbcVar 4)) == some "0"

end Tests

end Azurite
