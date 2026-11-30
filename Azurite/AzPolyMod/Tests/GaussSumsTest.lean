/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolyMod.GaussSumsTest

/-! Tests of `Azurite.AzPolyMod.GaussSumsTest`. -/

open _root_.Azurite.AzPolynomial

section Tests

open Azurite Azurite.AzPolyMod

/-! `n = 7` certified prime through the full Gauss sums checker:
`I = 2`, `F = 2·3 = 6` (both `q − 1 ∣ 2`), `F² = 36 > 7`,
`7^1 − 1 = 2^1·3` so `w(2) = 1`, `u(2) = 3`; the pair `(2,3)` has
`G(2,3)^(2·3) = (−3)³ = 1 = ζ₂⁰` so `l(2,3) = 0`; step 5 at
`q₀(2) = 3` with `H = G³`; step 6: `l(q) = 0`, `l = 1` (`≡ g_q⁰`
mod each `q`), and the scan `1^1 mod 6 = 1` is clean. -/

private def cert7 : GaussSumsCert :=
  { Ips := [2], Fps := [2, 3]
    w := fun _ => 1, u := fun _ => 3
    lTab := fun _ _ => 0, lq := fun _ => 0, l := 1
    q₀ := fun _ => 3, g := fun q => if q = 3 then 2 else 1 }

#guard gaussSumsTest (AzNat.ofNat 7) cert7 = true
-- the same certificate rejects composites outright (`gcd(12, 9) = 3`)
#guard gaussSumsTest (AzNat.ofNat 9) cert7 = false

-- the verdict form: `7` certified prime, `9` PROVEN composite
-- (step-2 gcd `gcd(6, 9) = 3`), and on `25` (coprime to `6` but not
-- congruence-certified) the checker makes no claim
#guard gaussSumsTestO (AzNat.ofNat 7) cert7 = some true
#guard gaussSumsTestO (AzNat.ofNat 9) cert7 = some false
#guard gaussSumsTestO (AzNat.ofNat 25) cert7 = none

end Tests
