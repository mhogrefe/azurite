/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.EqualDegreeSplitting

/-! Tests of `Azurite.AzPolynomial.EqualDegreeSplitting`. -/

open Azurite.ExhaustiveGenerator

section Tests

open Azurite Azurite.AzPolynomial

private instance : Fact (Nat.Prime (AzNat.ofNat 3).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; decide⟩

private def p3 (s : String) : AzPolynomial (AzZMod (AzNat.ofNat 3)) :=
  (parseAzPolynomial s).get!

private def fEDS : AzPolynomial (AzZMod (AzNat.ofNat 3)) := p3 "x^4+x^3+x+2"

-- the exponent: (3² − 1)/2 = 4
#guard (czExponent (AzNat.ofNat 3) 2).toNat == 4

-- the power path, extracting each factor
#guard ((equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "x")).map toChars)
  == some "x^2+1"
#guard ((equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "x+2")).map toChars)
  == some "x^2+x+2"

-- an unlucky candidate: same sign in both residue fields
#guard (equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "x+1")) == none

-- the `g₁` short-circuit: `a` shares the factor `x²+1` with `f`
#guard ((equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "x^3+x")).map toChars)
  == some "x^2+1"

-- constants fail by rule (including 0)
#guard (equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "2")) == none
#guard (equalDegreeSplittingStep (AzNat.ofNat 3) 2 fEDS (p3 "0")) == none

-- d = 1: splitting x(x+1) (exponent (3−1)/2 = 1)
#guard ((equalDegreeSplittingStep (AzNat.ofNat 3) 1 (p3 "x^2+x")
    (p3 "x+2")).map toChars) == some "x+1"

-- the driver on the hybrid stream (seed 0): first candidate already splits,
-- the second fails, the third finds the other factor
#guard ((equalDegreeSplitting (AzNat.ofNat 3) 2 fEDS (0 : UInt64) 0).map toChars)
  == some "x^2+1"
#guard (equalDegreeSplitting (AzNat.ofNat 3) 2 fEDS (0 : UInt64) 1) == none
#guard ((equalDegreeSplitting (AzNat.ofNat 3) 2 fEDS (0 : UInt64) 2).map toChars)
  == some "x^2+x+2"

end Tests
