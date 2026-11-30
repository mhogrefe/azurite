/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.GcdOrFactor

/-! Tests of `Azurite.AzPolynomial.GcdOrFactor`. -/

section Tests

open Azurite Azurite.AzPolynomial

/-- Render a verdict for the guards: `"factor d"` or the gcd string. -/
private def showVerdict {m : AzNat} [NeZero m.toNat] [Fact (1 < m.toNat)]
    (r : AzNat ⊕ AzPolynomial (AzZMod m)) : String :=
  match r with
  | .inl d => "factor " ++ toString d
  | .inr h => toChars h

private instance : Fact (1 < (AzNat.ofNat 6).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private instance : Fact (1 < (AzNat.ofNat 5).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private instance : Fact (1 < (AzNat.ofNat 91).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def r6 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 6)) :=
  (parseAzPolynomial s).get!

private def r5 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 5)) :=
  (parseAzPolynomial s).get!

private def r91 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 91)) :=
  (parseAzPolynomial s).get!

-- shared factor: gcd(x + 1, x² + 3x + 2) = x + 1 over Z_6
#guard showVerdict (gcdOrFactor (AzNat.ofNat 6) (r6 "x+1") (r6 "x^2+3*x+2"))
  == "x+1"

-- a non-invertible leading coefficient reports the factor gcd(2, 6) = 2
#guard showVerdict (gcdOrFactor (AzNat.ofNat 6) (r6 "2*x+1") (r6 "x^2"))
  == "factor 2"

-- coprime pair over the field Z_5: the generator is the unit 1
#guard showVerdict (gcdOrFactor (AzNat.ofNat 5) (r5 "x+1") (r5 "x+2"))
  == "1"

-- non-monic f is normalized on the way: 2x + 2 = 2(x + 1) over Z_5
#guard showVerdict (gcdOrFactor (AzNat.ofNat 5) (r5 "2*x+2") (r5 "x^2+3*x+2"))
  == "x+1"

-- Z_91 = Z_7·Z_13: leading coefficient 7 betrays the factor 7
#guard showVerdict (gcdOrFactor (AzNat.ofNat 91) (r91 "7*x+1") (r91 "x^2"))
  == "factor 7"

-- f = 0 returns g unchanged
#guard showVerdict (gcdOrFactor (AzNat.ofNat 6) (r6 "0") (r6 "x^3+x"))
  == "x^3+x"

end Tests
