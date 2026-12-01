/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolyMod.Cyclotomic

namespace Azurite

namespace AzPolynomial

variable (R : Type _) [Semiring R] [DecidableEq R] [Nontrivial R]

end AzPolynomial

namespace AzPolyMod

open _root_.Azurite.AzPolynomial

variable {R : Type _} [CommRing R] [DecidableEq R] [Nontrivial R]
  [Azurite.AzPolynomial.AzPolynomialMulConfig R]

section CycT

variable (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)]

variable {n p k}

end CycT

section Guards

private abbrev n101 : AzNat := AzNat.ofNat 101

-- `ζ^(p^k) = 1` and `Φ_{p^k}(ζ) = 0` (the defining relation) for the table sizes
#guard (zetaT n101 3 2) ^ 9 = 1
#guard (zetaT n101 2 4) ^ 16 = 1
#guard (zetaT n101 11 1) ^ 11 = 1
#guard (zetaT n101 3 2) ^ 6 + (zetaT n101 3 2) ^ 3 + 1 = 0
#guard (zetaT n101 2 4) ^ 8 + 1 = 0
-- (6.2): `ζ^7` for `p^k = 9` lives in the second (corrected) case, `h = 1 + 6`
#guard findHT ((zetaT n101 3 2) ^ 7) = some 7
#guard findHT ((zetaT n101 3 2) ^ 4) = some 4
#guard findHT ((zetaT n101 3 2) ^ 4 + 1) = none
#guard findHT ((zetaT n101 2 4) ^ 13) = some 13
-- (6.1): `σ_x⁻¹ ∘ σ_x = id` on a generic element, `x` coprime to `p`
#guard let a : CycT n101 3 2 := (zetaT n101 3 2) ^ 5 + 3 * (zetaT n101 3 2) ^ 2 + 7
       sigmaInvT 2 (sigmaT 2 a) = a ∧ sigmaT 2 (sigmaInvT 2 a) = a
#guard let a : CycT n101 2 4 := 5 * (zetaT n101 2 4) ^ 7 + (zetaT n101 2 4) ^ 3 + 2
       sigmaInvT 3 (sigmaT 3 a) = a ∧ sigmaT 5 (sigmaInvT 5 a) = a
-- `σ_x(ζ) = ζ^x`, `σ_x⁻¹(ζ^x) = ζ`
#guard sigmaT 4 (zetaT n101 3 2) = (zetaT n101 3 2) ^ 4
#guard sigmaInvT 4 ((zetaT n101 3 2) ^ 4) = zetaT n101 3 2
-- `λ(ζ^2 + 3ζ + 5) = β^2 + 3β + 5` at `β = 10`
#guard lambdaT (10 : AzZMod n101) ((zetaT n101 3 2) ^ 2 + 3 * zetaT n101 3 2 + 5)
  = (10 : AzZMod n101) ^ 2 + 3 * 10 + 5

end Guards

end AzPolyMod

end Azurite
