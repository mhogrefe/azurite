/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRationalFunction.Parse
public import Azurite.AzPolynomial.Compare

@[expose] public section

/-!
# A total order on `AzRationalFunction`

Compare by the **display fraction** — the reconstituted reduced integer
pair `(displayNum, displayDen)` — lexicographically in the canonical
`AzPolynomial` order (degree, then top-down lexicographic), denominator
first. The display pair determines the value
(`ofNumDen_displayNum_displayDen`), so this is a total order; and since a
polynomial `p` displays as `(p, 1)`, the canonical map `ofPolynomial` is
strictly order-preserving: polynomials sort first (denominator `1`) and
among themselves exactly in the `AzPolynomial` order.

`LT`/`LE`/`Ord` instances (with decidability) live here; the `LinearOrder`
instance with its laws and the order-embedding theorems are in
`Azurite.AzRationalFunction.Equiv.Compare`.
-/

namespace Azurite.AzRationalFunction

open Azurite.AzPolynomial

/-- Degree-then-lex comparison of the display fractions, denominator
first. -/
def compare (r s : AzRationalFunction) : Ordering :=
  match AzPolynomial.compare (displayDen r) (displayDen s) with
  | .eq => AzPolynomial.compare (displayNum r) (displayNum s)
  | o => o

instance : Ord AzRationalFunction := ⟨compare⟩

instance : LT AzRationalFunction := ⟨fun r s => compare r s = .lt⟩

instance : LE AzRationalFunction := ⟨fun r s => compare r s ≠ .gt⟩

instance : DecidableLT AzRationalFunction := fun _ _ => inferInstanceAs (Decidable (_ = _))

instance : DecidableLE AzRationalFunction := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

end Azurite.AzRationalFunction
