/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic

@[expose] public section

/-!
# Type predicates

Every natural number is an integer, a real number and a Gaussian integer (Malachite's
`is_integer`, `is_real` and `is_gaussian_integer` for `Natural`), so the three tests are
`true`.  `AzRat`, `AzGaussianInt` and the float types have their own, nontrivial versions.
-/

namespace Azurite.AzNat

/-- Whether `n` is an integer: always. -/
def isInteger (_ : AzNat) : Bool := true

/-- Whether `n` is a real number: always. -/
def isReal (_ : AzNat) : Bool := true

/-- Whether `n` is a Gaussian integer: always. -/
def isGaussianInteger (_ : AzNat) : Bool := true

end Azurite.AzNat
