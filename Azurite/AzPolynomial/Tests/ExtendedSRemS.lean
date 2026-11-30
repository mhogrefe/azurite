/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.ExtendedSRemS

/-! Tests of `Azurite.AzPolynomial.ExtendedSRemS`. -/

namespace Azurite.AzPolynomial

section Tests

private def exP : AzPolynomial AzRat := (parseAzPolynomial (R := AzRat) "x^2-1").get!
private def exQ : AzPolynomial AzRat := (parseAzPolynomial (R := AzRat) "x").get!

-- Cofactor values.
#guard toChars (sRemU exP exQ 2) == "-1"
#guard toChars (sRemV exP exQ 2) == "x"
#guard toChars (sRemU exP exQ 3) == "-x"
#guard toChars (sRemV exP exQ 3) == "x^2-1"

-- Bézout identity `sRemUᵢ · P + sRemVᵢ · Q = sRemSᵢ` (BPR Lemma 1.11).
#guard toChars (sRemU exP exQ 0 * exP + sRemV exP exQ 0 * exQ) == toChars (sRemS exP exQ 0)
#guard toChars (sRemU exP exQ 1 * exP + sRemV exP exQ 1 * exQ) == toChars (sRemS exP exQ 1)
#guard toChars (sRemU exP exQ 2 * exP + sRemV exP exQ 2 * exQ) == toChars (sRemS exP exQ 2)
#guard toChars (sRemU exP exQ 3 * exP + sRemV exP exQ 3 * exQ) == toChars (sRemS exP exQ 3)

-- The fast single-pass `extendedSRemS` agrees with the spec lists (cf.
-- `extendedSRemS_eq_spec`); here `SRemS = [x²−1, x, 1, 0]`, `SRemU = [1, 0, −1, −x]`,
-- `SRemV = [0, 1, x, x²−1]`.
#guard (sRemSList exP exQ 4).map toChars == ["x^2-1", "x", "1", "0"]
#guard extendedSRemS exP exQ 4
  == (sRemSList exP exQ 4, sRemUList exP exQ 4, sRemVList exP exQ 4)
#guard ((extendedSRemS exP exQ 4).2.1).map toChars == ["1", "0", "-1", "-x"]

end Tests

end Azurite.AzPolynomial
