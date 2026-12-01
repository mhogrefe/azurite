/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.ParsableElement

namespace Azurite

open AzPolynomial Monomial MonicMonomial AzMvPolynomial

/-! ### Demonstration: `AzMatrix` over `AzMvPolynomial`

    Two `2 × 2` matrices with `AzMvPolynomial 8 AzInt` entries are parsed from
    strings, multiplied, and the product is serialized back to a string.
    This exercises the full `ParsableElement` chain: both `parseStr` and
    `toString` on `AzMatrix` delegate to the `AzMvPolynomial` instance for
    individual entries. -/
section MatrixDemo

private abbrev MvInt8 := AzMvPolynomial 8 AzInt .Degrevlex

private def demoA : AzMatrix MvInt8 2 2 :=
  (AzMatrix.parseStr "[x₀, x₁; x₂, x₃]").getD (AzMatrix.ofFn (fun _ _ => 0))

private def demoB : AzMatrix MvInt8 2 2 :=
  (AzMatrix.parseStr "[x₄, x₅; x₆, x₇]").getD (AzMatrix.ofFn (fun _ _ => 0))

#guard toString (demoA * demoB) =
  "[x₀*x₄+x₁*x₆, x₀*x₅+x₁*x₇; x₂*x₄+x₃*x₆, x₂*x₅+x₃*x₇]"

end MatrixDemo

end Azurite
