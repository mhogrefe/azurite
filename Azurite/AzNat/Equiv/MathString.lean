/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.MathString
public import Azurite.AzNat.Equiv.ToStringBase

@[expose] public section

/-!
# Equivalence: LaTeX and Typst strings of `AzNat`

Both are the decimal representation of the value (`toLatexString_eq`, `toTypstString_eq`,
stated against `Nat.repr`).
-/

namespace Azurite.AzNat

theorem toLatexString_eq (n : AzNat) : toLatexString n = Nat.repr n.toNat :=
  toString_eq n

theorem toTypstString_eq (n : AzNat) : toTypstString n = Nat.repr n.toNat :=
  toString_eq n

end Azurite.AzNat
