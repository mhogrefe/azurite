/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.DistinctDegreeFactorization

/-! Tests of `Azurite.AzPolynomial.DistinctDegreeFactorization`. -/

section Tests

open Azurite Azurite.AzPolynomial

private instance : Fact (Nat.Prime (AzNat.ofNat 3).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def q3 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  (parseAzPolynomial s).get!

-- the book's example: parts of degree 1 and 2
#guard ((distinctDegreeFactorization (AzNat.ofNat 3)
    (q3 "x^2+x" * q3 "x^4+x^3+x+2")).map toChars) == ["x^2+x", "x^4+x^3+x+2"]

-- a gap: f = x·(x³+2x+1), no quadratic part (early abort at i = 1)
#guard ((distinctDegreeFactorization (AzNat.ofNat 3)
    (q3 "x" * q3 "x^3+2*x+1")).map toChars) == ["x", "1", "x^3+2*x+1"]

-- an irreducible input is its own single (last) part (early abort at i = 1)
#guard ((distinctDegreeFactorization (AzNat.ofNat 3)
    (q3 "x^2+1")).map toChars) == ["1", "x^2+1"]

-- a large irreducible tail: f = x(x+1)(x⁴+x+2), with the quartic
-- irreducible (no roots, and not among the products of the three monic
-- irreducible quadratics over F_3): after the degree-2 round leaves the
-- quartic (4 < 2·2 fails at i = 1), the abort fires at i = 2 (4 < 2·3),
-- skipping the degree-3 and degree-4 rounds
#guard ((distinctDegreeFactorization (AzNat.ofNat 3)
    (q3 "x^2+x" * q3 "x^4+x+2")).map toChars) == ["x^2+x", "1", "1", "x^4+x+2"]

-- f = 1: the empty decomposition
#guard ((distinctDegreeFactorization (AzNat.ofNat 3) (q3 "1")).map toChars)
  == ([] : List String)

/-! #### GG Example 14.5

`f = x⁸+x⁷−x⁶+x⁵−x³−x²−x ∈ F_3[x]` (squarefree, `−1 ≡ 2`): the book's run
of Algorithm 14.3 gives `(g₁, g₂, g₃) = (x, x⁴+x³+x−1, x³−x+1)` — the
linear factor, the two irreducible quadratics, and an irreducible cubic.
The third round early-aborts at `i = 2` (`deg f₂ = 3 < 2·3`), with an empty
gap.  The parts multiply back to `f`. -/

private def f145 : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  q3 "x^8+x^7+2*x^6+x^5+2*x^3+2*x^2+2*x"

#guard ((distinctDegreeFactorization (AzNat.ofNat 3) f145).map toChars)
  == ["x", "x^4+x^3+x+2", "x^3+2*x+1"]

#guard toChars ((distinctDegreeFactorization (AzNat.ofNat 3) f145).foldl (· * ·) 1)
  == toChars f145

end Tests
