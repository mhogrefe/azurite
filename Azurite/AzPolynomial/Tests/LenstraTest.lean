/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.LenstraTest

/-! Tests of `Azurite.AzPolynomial.LenstraTest`. -/

section Tests

open Azurite Azurite.AzPolynomial

private instance : Fact (1 < (AzNat.ofNat 3).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private instance : Fact (1 < (AzNat.ofNat 5).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private instance : Fact (1 < (AzNat.ofNat 15).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private instance : Fact (1 < (AzNat.ofNat 341).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private def t3 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  (parseAzPolynomial s).get!

private def t5 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 5)) :=
  (parseAzPolynomial s).get!

private def t15 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 15)) :=
  (parseAzPolynomial s).get!

private def t341 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 341)) :=
  (parseAzPolynomial s).get!

-- `3` proven prime in the degenerate band `I = 1` (`F = 2`, `f = x`, `g = 2`)
#guard lenstraTest (AzNat.ofNat 3) 1 (AzNat.ofNat 2) [AzNat.ofNat 2]
  (t3 "x") (t3 "2") == some true

-- `3` proven prime through a REAL quadratic extension: `GF(9)`,
-- `F = 8 = 3² − 1`, `f = x² + 1`, `g = x + 1` a primitive element
#guard lenstraTest (AzNat.ofNat 3) 2 (AzNat.ofNat 8)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 2]
  (t3 "x^2+1") (t3 "x+1") == some true

-- `15` proven composite by the Fermat check (`2^14 ≡ 4 (mod 15)`)
#guard lenstraTest (AzNat.ofNat 15) 1 (AzNat.ofNat 14)
  [AzNat.ofNat 2, AzNat.ofNat 7] (t15 "x") (t15 "2") == some false

-- `341 = 11·31` is a base-2 Fermat pseudoprime: the Fermat check
-- passes, but `g = 2` fails the primitivity check — inconclusive
#guard lenstraTest (AzNat.ofNat 341) 1 (AzNat.ofNat 340)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 5, AzNat.ofNat 17]
  (t341 "x") (t341 "2") == none

-- a reducible `f` is rejected as a witness (inconclusive, resample)
#guard lenstraTest (AzNat.ofNat 5) 2 (AzNat.ofNat 24)
  [AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 2, AzNat.ofNat 3]
  (t5 "x^2+1") (t5 "x+1") == none

-- invalid certificate data (`F ∤ n^I − 1`) is rejected
#guard lenstraTest (AzNat.ofNat 5) 1 (AzNat.ofNat 3) [AzNat.ofNat 3]
  (t5 "x") (t5 "2") == none

end Tests
