/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

@[expose] public section

/-!
# Squared absolute value

`AbsSquared α β` provides `absSquared : α → β`, the square `|x|²` of the absolute value, valued in
`β` (an `outParam`), so that the square of an integer can be a natural number and the squared
modulus of a complex number a real one.  Instances: `AzNat` (`absSquared n = n²`, by
`AzNat.square`) and `AzInt` (`absSquared z = |z|²` as an `AzNat`, squaring the magnitude).
-/

namespace Azurite

/-- The square of the absolute value, `|x|²`, valued in `β`. -/
class AbsSquared (α : Type u) (β : outParam (Type v)) where
  /-- `|x|²`. -/
  absSquared : α → β

end Azurite
