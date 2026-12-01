/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.MonicMonomial

namespace Azurite

namespace MonicMonomial

variable {n : ℕ} {ord : MonomialOrder}

section Display

variable (F : Type _) [LinearOrder F] [pv : ParsableVar F n]

end Display

end MonicMonomial

section MonicMonomialGuards

private def mmN (v : Vector ℕ 3) : MonicMonomial 3 := ⟨v⟩

-- `toChars` with default (`IndexedVar`) display
#guard (mmN (Vector.mk #[1, 0, 0] rfl)).toChars == "x₀".toList
#guard (mmN (Vector.mk #[2, 0, 0] rfl)).toChars == "x₀^2".toList
#guard (mmN (Vector.mk #[1, 1, 0] rfl)).toChars == "x₀*x₁".toList
#guard (mmN (Vector.mk #[0, 0, 0] rfl)).toChars == "".toList

#guard (mmN (Vector.mk #[1, 0, 0] rfl)).toCharsWith (AbcVar 3) == "a".toList
#guard (mmN (Vector.mk #[2, 0, 3] rfl)).toCharsWith (AbcVar 3) == "a^2*c^3".toList

-- `parseWith` round-trip
#guard MonicMonomial.parseWith (n := 3) (ord := .Degrevlex) (AbcVar 3) "a".toList
    == some (mmN (Vector.mk #[1, 0, 0] rfl))
#guard MonicMonomial.parseWith (n := 3) (ord := .Degrevlex) (AbcVar 3) "c*a".toList
    == some (mmN (Vector.mk #[1, 0, 1] rfl))

-- default `parse` uses `IndexedVar`
#guard MonicMonomial.parse (n := 3) (ord := .Degrevlex) "x₀*x₂^3".toList
    == some (mmN (Vector.mk #[1, 0, 3] rfl))

end MonicMonomialGuards

end Azurite
