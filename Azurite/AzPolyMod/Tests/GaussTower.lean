/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolyMod.GaussTower

/-! Tests of `Azurite.AzPolyMod.GaussTower`. -/

open _root_.Azurite.AzPolynomial

section Tests

open Azurite Azurite.AzPolyMod

private instance : Fact (1 < (AzNat.ofNat 7).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩
private instance : Fact (1 < 2) := ⟨by omega⟩

/-! The classical quadratic Gauss sum in the tower mod `7`:
`G(2,3) = ζ_3 − ζ_3²` (primitive root `g = 2` mod `3`), so
`G(2,3)² = −3` — the `(−1|3)·3` of quadratic reciprocity. -/

private def G23 : GaussTowerPQ (AzNat.ofNat 7) 2 3 :=
  gaussSumT (AzNat.ofNat 7) 2 3 2

-- `G = ζ_q − ζ_q²` (the `ζ_p = ζ_2 = −1` coefficient shows as `-1`)
#guard G23 = zetaQT (AzNat.ofNat 7) 2 3
  - ofPoly (AzPolynomial.monomial 2 1)
-- `G² = −3`
#guard G23 ^ 2
  = constT (AzNat.ofNat 7) 2 3 (ofCoeff (-3 : AzZMod (AzNat.ofNat 7)))
-- the exponent search: `G²` is NOT a `ζ_2`-power mod 7 (it is `−3 ≡ 4`),
-- while `G⁶ = (−3)³ = −27 ≡ 1 = ζ_2⁰` is found at `l = 0`
#guard findZetaExponent (AzNat.ofNat 7) 2 3 (G23 ^ 2) = none
#guard findZetaExponent (AzNat.ofNat 7) 2 3 (G23 ^ 6) = some 0
-- `G⁴ = 9 ≡ 2` is not a `ζ_2`-power; `G³ = −3G` is not constant
#guard findZetaExponent (AzNat.ofNat 7) 2 3 (G23 ^ 4) = none
-- the step-5-style content gcd: `c(G) = 1` (coefficients `±1`), and
-- `gcd(7, c(G − G)) = gcd(7, 0) = 7`
#guard towerContentGcd (AzNat.ofNat 7) 2 3 G23 = AzNat.ofNat 1
#guard towerContentGcd (AzNat.ofNat 7) 2 3 (G23 - G23) = AzNat.ofNat 7
-- step 5 passes for `H = G` (no `ζ_2`-power is congruent to `G` mod 7)
#guard step5Check (AzNat.ofNat 7) 2 3 G23 = true

end Tests
