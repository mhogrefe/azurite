/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzVector.GramSchmidt

namespace Azurite

variable {R : Type*} [Field R] {n : Nat}

/-! ### Sanity checks (over `AzRat`), via `parseStr`/`toString` -/

-- Parsing round-trips through `toString`.
#guard (AzVector.parseStr (R := AzRat) (n := 2) "(1, 1)").map toString = some "(1, 1)"

-- Gram–Schmidt of `(1, 1)` and `(2, 0)` yields the orthogonal `(1, 1)`, `(1, -1)`.
#guard
  (do
    let v₀ ← AzVector.parseStr (R := AzRat) (n := 2) "(1, 1)"
    let v₁ ← AzVector.parseStr (R := AzRat) (n := 2) "(2, 0)"
    pure ((AzVector.gramSchmidt [v₀, v₁]).map toString)) = some ["(1, 1)", "(1, -1)"]

-- A 3-vector example exercising the rational arithmetic.
#guard
  (do
    let v₀ ← AzVector.parseStr (R := AzRat) (n := 3) "(1, 1, 0)"
    let v₁ ← AzVector.parseStr (R := AzRat) (n := 3) "(1, 0, 1)"
    let v₂ ← AzVector.parseStr (R := AzRat) (n := 3) "(0, 1, 1)"
    pure ((AzVector.gramSchmidt [v₀, v₁, v₂]).map toString)) =
      some ["(1, 1, 0)", "(1/2, -1/2, 1)", "(-2/3, 2/3, 2/3)"]

end Azurite
