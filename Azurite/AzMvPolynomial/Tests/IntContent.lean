/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.IntContent

/-! Tests of `Azurite.AzMvPolynomial.IntContent`. -/

namespace Azurite.AzMvPolynomial

section Tests

private instance : Fact (2 ≤ 26) := ⟨by omega⟩

private def p2 (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (XyzVar 2) s).getD 0

-- leadingCoeff: the ord-largest monomial's coefficient
#guard leadingCoeff (p2 "3*x^2*y-2*x+5") == (3 : AzInt)
#guard leadingCoeff (p2 "-6*x-4*y") == (-6 : AzInt)
#guard leadingCoeff (p2 "0") == (0 : AzInt)

-- intContent: gcd of coefficient magnitudes
#guard intContent (p2 "6*x+4*y") == (AzNat.parse "2").get!
#guard intContent (p2 "3*x+5") == (AzNat.parse "1").get!
#guard intContent (p2 "-2*x-2") == (AzNat.parse "2").get!
#guard intContent (p2 "0") == (AzNat.parse "0").get!

-- signedIntContent: content with the sign of the leading coefficient
#guard signedIntContent (p2 "6*x+4*y") == (2 : AzInt)
#guard signedIntContent (p2 "-2*x-2") == (-2 : AzInt)

-- primPos: primitive, positive leading coefficient
#guard (primPos (p2 "6*x+4*y")).toStrWith (XyzVar 2) == "3*x+2*y"
#guard (primPos (p2 "-2*x-2")).toStrWith (XyzVar 2) == "x+1"
#guard (primPos (p2 "0")).toStrWith (XyzVar 2) == "0"

end Tests

end Azurite.AzMvPolynomial
