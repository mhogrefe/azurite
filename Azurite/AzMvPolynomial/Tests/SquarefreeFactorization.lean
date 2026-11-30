/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.SquarefreeFactorization

/-! Tests of `Azurite.AzMvPolynomial.SquarefreeFactorization`. -/

namespace Azurite.AzMvPolynomial

open Azurite Azurite.AzPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩
private instance : Fact (3 ≤ 26) := ⟨by omega⟩

private def p2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (parseStrWith (XyzVar 2) s).getD 0
private def p3 (s : String) : AzMvPolynomial 3 AzInt .Degrevlex :=
  (parseStrWith (XyzVar 3) s).getD 0
private def s2 (l : List (AzMvPolynomial 2 AzInt .Degrevlex × ℕ)) : List (String × ℕ) :=
  l.map (fun ge => (ge.1.toStrWith (XyzVar 2), ge.2))
private def s3 (l : List (AzMvPolynomial 3 AzInt .Degrevlex × ℕ)) : List (String × ℕ) :=
  l.map (fun ge => (ge.1.toStrWith (XyzVar 3), ge.2))

-- `(x+y)²·(x−y)`: two square-free classes, sorted `x−y < x+y`
#guard s2 (mvSquarefreeFactorization (p2 "x^3+x^2*y-x*y^2-y^3")) == [("x-y", 1), ("x+y", 2)]
-- pure monomial `x²·y³`: distinct multiplicities on two variables
#guard s2 (mvSquarefreeFactorization (p2 "x^2*y^3")) == [("y", 3), ("x", 2)]
-- `(x²−y²)²`: a single square-free polynomial at multiplicity 2 (NOT split)
#guard s2 (mvSquarefreeFactorization (p2 "x^4-2*x^2*y^2+y^4")) == [("x^2-y^2", 2)]
-- pure content: `y²·(x+1)` — the `y²` factor lives entirely in the content,
-- exercising the recursion + embedding
#guard s2 (mvSquarefreeFactorization (p2 "x*y^2+y^2")) == [("y", 2), ("x+1", 1)]
-- a square-free input: a single class at multiplicity 1
#guard s2 (mvSquarefreeFactorization (p2 "x^2+y^2+1")) == [("x^2+y^2+1", 1)]
-- three variables: `x²·y·z³`
#guard s3 (mvSquarefreeFactorization (p3 "x^2*y*z^3")) == [("z", 3), ("y", 1), ("x", 2)]
-- three variables, square-free
#guard s3 (mvSquarefreeFactorization (p3 "x^2+y^2+z^2")) == [("x^2+y^2+z^2", 1)]

end Tests

end Azurite.AzMvPolynomial
