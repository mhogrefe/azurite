/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomialQ.Parse
public import Azurite.AzPolynomialQ.Equiv.Basic
public import Azurite.AzPolynomialQ.Equiv.ToString
public import Azurite.AzPolynomial.ParseToString

@[expose] public section

/-!
# AzPolynomialQ ↔ AzPolynomial ℚ parse equivalence

This module proves that `parseAzPolynomialQ` agrees with
`AzPolynomial.parseAzPolynomial (R := AzRat)`, and that the
toString → parse roundtrip recovers the original `AzPolynomialQ`.
-/

namespace Azurite

open _root_.Azurite.AzPolynomial

namespace AzPolynomialQ

/-- **Main roundtrip theorem**: converting an `AzPolynomialQ` to its string
    representation and parsing it back recovers the original polynomial. -/
theorem parseAzPolynomialQ_toChars (p : AzPolynomialQ) :
    parseAzPolynomialQ (toString p) = some p := by
  show (AzPolynomial.parseAzPolynomial (R := AzRat) (toChars p)).map ofAzRatPolynomial = some p
  rw [toChars_eq, parseAzPolynomial_toChars, Option.map_some, ofAzRatPolynomial_toAzRatPolynomial]

end AzPolynomialQ

end Azurite
