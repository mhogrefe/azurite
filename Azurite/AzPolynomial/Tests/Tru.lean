/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Tru

/-! Tests of `Azurite.AzPolynomial.Tru`. -/

namespace Azurite.AzPolynomial

open AzMvPolynomial

section Tests

open AzMvPolynomial

-- Trivial: zero → empty
#guard tru (0 : AzPolynomial (AzMvPolynomial 0 AzInt .Degrevlex)) == []

-- Constant polynomial (degree 0) → singleton
#guard (tru (AzPolynomial.C (AzMvPolynomial.C (1 : AzInt) :
    AzMvPolynomial 0 AzInt .Degrevlex))).length == 1

-- Nontrivial: `(a)*x^2 + (b)*x + (1)` has non-constant leading coefficients
-- at each level, so tru recurses down to the constant term.
private abbrev MvInt3 := AzMvPolynomial 3 AzInt .Degrevlex
private instance : Fact (3 ≤ 26) := ⟨by omega⟩
private def p (s : String) : AzPolynomial MvInt3 :=
  (AzPolynomial.parseStrMvCoeffWith (AbcVar 3) (n := 3) (R := AzInt)
    (ord := .Degrevlex) s).getD 0
private def s (q : AzPolynomial MvInt3) : String :=
  q.toStrMvCoeffWith (AbcVar 3)

#guard (tru (p "(a)*x^2+(b)*x+(1)")).map s ==
  ["(a)*x^2+(b)*x+(1)", "(b)*x+(1)", "(1)"]

-- Constant leading coefficient stops recursion early:
-- `x^2 + (a)*x + (1)` has leading coeff `1` (constant), so tru = [p].
#guard (tru (p "x^2+(a)*x+(1)")).map s == ["x^2+(a)*x+(1)"]

end Tests

end Azurite.AzPolynomial
