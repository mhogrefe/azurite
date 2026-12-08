/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.MathString
public import Azurite.AzNat.ToStringBase

@[expose] public section

/-!
# LaTeX and Typst strings of `AzNat`

A natural number is written the same way in both markups: its decimal digits.
-/

namespace Azurite.AzNat

instance : ToLatexString AzNat := ⟨AzNat.toString⟩

instance : ToTypstString AzNat := ⟨AzNat.toString⟩

end Azurite.AzNat
