/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.SignedSubresultant

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R]
  [Azurite.AzPolynomial.AzPolynomialMulConfig R] [Azurite.ExactDiv R]

private def pp (str : String) : AzPolynomial AzInt := (parseAzPolynomial (R := AzInt) str).get!

-- `P = X² + 1`, `Q = X`: non-defective, degrees `2, 1, 0`.
--   sResP = [-1, X, X²+1],  s = [-1, 1, a₂=1].
#guard ((signedSubresultant (pp "x^2+1") (pp "x")).1).map toChars == #["-1", "x", "x^2+1"]
#guard (signedSubresultant (pp "x^2+1") (pp "x")).2 == #[(-1 : AzInt), 1, 1]

-- `P = X² `, `Q = X + 1`:  sResP_0 = -(0 + 1) = -1.
#guard ((signedSubresultant (pp "x^2") (pp "x+1")).1).map toChars == #["-1", "x+1", "x^2"]
#guard (signedSubresultant (pp "x^2") (pp "x+1")).2 == #[(-1 : AzInt), 1, 1]

-- `P = X³ + X + 1`, `Q = X² + 1`: defective (degree drop `2 → 0`, gap at degree 1).
--   sResP = [-1, -1, X²+1, X³+X+1],  s = [-1, 0, 1, a₃=1].
#guard ((signedSubresultant (pp "x^3+x+1") (pp "x^2+1")).1).map toChars
        == #["-1", "-1", "x^2+1", "x^3+x+1"]
#guard (signedSubresultant (pp "x^3+x+1") (pp "x^2+1")).2 == #[(-1 : AzInt), 0, 1, 1]

-- `P = X⁴ + 1`, `Q = X³`: defective with a degree-2 gap (degrees `3 → 0`), so the inner
--   recurrence runs twice with alternating signs.
--   sResP = [1, 0, -1, X³, X⁴+1],  s = [1, 0, 0, 1, a₄=1].
#guard ((signedSubresultant (pp "x^4+1") (pp "x^3")).1).map toChars
        == #["1", "0", "-1", "x^3", "x^4+1"]
#guard (signedSubresultant (pp "x^4+1") (pp "x^3")).2 == #[(1 : AzInt), 0, 0, 1, 1]

/-! ### Tests for `extendedSignedSubresultant` (Algorithm 8.22) -/

-- The `sResP`/`sRes` components coincide with `signedSubresultant`.
#guard ((extendedSignedSubresultant (pp "x^3+x+1") (pp "x^2+1")).1).map toChars
        == ((signedSubresultant (pp "x^3+x+1") (pp "x^2+1")).1).map toChars
#guard (extendedSignedSubresultant (pp "x^3+x+1") (pp "x^2+1")).2.1
        == (signedSubresultant (pp "x^3+x+1") (pp "x^2+1")).2

/-- Check the Bézout relation `sResU_ℓ · P + sResV_ℓ · Q = sResP_ℓ` at every output index. -/
private def bezoutOK (P Q : AzPolynomial AzInt) : Bool :=
  let r := extendedSignedSubresultant P Q
  ((r.2.2.1.zip r.2.2.2).zip r.1).all (fun t => toChars (t.1.1 * P + t.1.2 * Q) == toChars t.2)

#guard bezoutOK (pp "x^2+1") (pp "x")
#guard bezoutOK (pp "x^2") (pp "x+1")
#guard bezoutOK (pp "x^3+x+1") (pp "x^2+1")
#guard bezoutOK (pp "x^4+1") (pp "x^3")
#guard bezoutOK (pp "2*x^3+x+3") (pp "5*x^2+x+1")

end Azurite.AzPolynomial
