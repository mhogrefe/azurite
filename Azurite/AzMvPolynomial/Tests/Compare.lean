/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.Compare

/-! Tests of `Azurite.AzMvPolynomial.Compare`. -/

namespace Azurite.AzMvPolynomial

section Tests

private instance fact1Le26 : Fact (1 ≤ 26) := ⟨by omega⟩
private instance fact2Le26 : Fact (2 ≤ 26) := ⟨by omega⟩
private instance fact3Le26 : Fact (3 ≤ 26) := ⟨by omega⟩

private def p2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 2) s).getD 0
private def p3 (s : String) : AzMvPolynomial 3 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 3) s).getD 0

-- total degree dominates, regardless of signs and monomial order
#guard p2 "x" < p2 "-5*x^2"
#guard p2 "x*y" < p2 "x^3"
#guard p2 "0" < p2 "x"
-- the zero polynomial is the least element, even below negative constants
#guard p2 "0" < p2 "-5"
-- equal total degree: the larger monic decides (by the `ord` monomial order)
#guard p2 "y^2" < p2 "x^2"
#guard p2 "x*y" < p2 "x^2"
-- equal leading monomial: compare its coefficient …
#guard p2 "2*x^2+100*y^2" < p2 "3*x^2-100*y^2"
-- … then scan down to the next monomial (implicit zero for the missing term)
#guard p2 "x^2+5*y^2" < p2 "x^2+6*y^2"
#guard p2 "x^2" < p2 "x^2+y^2"
#guard p2 "x^2-y^2" < p2 "x^2"
#guard AzMvPolynomial.compare (p2 "x^2+x*y+1") (p2 "x^2+x*y+1") == .eq
-- three variables
#guard p3 "x*y*z" < p3 "x^3"
#guard p3 "z" < p3 "y"
#guard p3 "y" < p3 "x"
-- sorting a list gives the canonical order
#guard ([p2 "x^2", p2 "0", p2 "-x^3", p2 "x^2-y^2", p2 "5"].mergeSort (· ≤ ·)).map
    (fun p => p.toStrWith (XyzVar 2))
    == ["0", "5", "x^2-y^2", "x^2", "-x^3"]

end Tests

end Azurite.AzMvPolynomial
