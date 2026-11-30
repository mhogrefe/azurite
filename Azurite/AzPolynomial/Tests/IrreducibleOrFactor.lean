/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.IrreducibleOrFactor

/-! Tests of `Azurite.AzPolynomial.IrreducibleOrFactor`. -/

section Tests

open Azurite Azurite.AzPolynomial

private instance : Fact (1 < (AzNat.ofNat 5).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private instance : Fact (1 < (AzNat.ofNat 7).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private def s5 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 5)) :=
  (parseAzPolynomial s).get!

private def s7 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 7)) :=
  (parseAzPolynomial s).get!

-- `x² + 1` is irreducible mod 7 (−1 is not a square) …
#guard irreducibleOrFactor (AzNat.ofNat 7) (s7 "x^2+1") == .inr true
-- … but splits mod 5: `x² + 1 = (x + 2)(x + 3)`
#guard irreducibleOrFactor (AzNat.ofNat 5) (s5 "x^2+1") == .inr false
-- `x² + x + 1`: the discriminant `−3 ≡ 2` is not a square mod 5
#guard irreducibleOrFactor (AzNat.ofNat 5) (s5 "x^2+x+1") == .inr true
-- a cubic with no roots mod 5 — one sweep index (`⌊3/2⌋ = 1`) suffices
#guard irreducibleOrFactor (AzNat.ofNat 5) (s5 "x^3+x+1") == .inr true
-- a quartic with only quadratic factors: caught at `i = 2`, not `i = 1`
--   `(x² + 1)(x² + x + 2)` has no roots mod 7
#guard irreducibleOrFactor (AzNat.ofNat 7)
  (s7 "x^2+1" * s7 "x^2+x+2") == .inr false
-- linear polynomials are irreducible (empty sweep)
#guard irreducibleOrFactor (AzNat.ofNat 7) (s7 "x+3") == .inr true
-- monic constants are units, not irreducible
#guard irreducibleOrFactor (AzNat.ofNat 7) (s7 "1") == .inr false

end Tests
