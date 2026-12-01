/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

@[expose] public section

/-!
# Named types

`Named α` attaches a name to the type `α`, the counterpart of Malachite's `Named` trait (whose
constant `NAME` is `"Natural"` for `Natural`).  Every `Az*` type is named after itself:
`Named.nameOf AzNat = "AzNat"`.  A type constructor gets the constructor's name whatever its
arguments, `Named.nameOf (AzPolynomial AzInt) = "AzPolynomial"`.
-/

namespace Azurite

/-- A type with a fixed name (Malachite's `Named` trait). -/
class Named (α : Type u) where
  /-- The name of the type. -/
  name : String

/-- The name of the type `α`, with `α` given explicitly: `Named.nameOf AzNat = "AzNat"`. -/
abbrev Named.nameOf (α : Type u) [Named α] : String := Named.name (α := α)

end Azurite
