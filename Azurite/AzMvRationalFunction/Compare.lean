/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvRationalFunction.Parse
public import Azurite.AzMvPolynomial.Compare

@[expose] public section

/-!
# A total order on `AzMvRationalFunction`

Compare by the **display fraction** — the reconstituted reduced integer
pair `(displayNum, displayDen)` — lexicographically in the canonical
`AzMvPolynomial` order (total degree, then top-down lexicographic by the
monomial order), denominator first. The display pair determines the value
(`ofNumDen_displayNum_displayDen`), so this is a total order; and since a
polynomial `p` displays as `(p, 1)`, the canonical map `ofMvPolynomial` is
strictly order-preserving: polynomials sort first (denominator `1`) and
among themselves exactly in the `AzMvPolynomial` order.

`LT`/`LE`/`Ord` instances (with decidability) live here; the `LinearOrder`
instance with its laws and the order-embedding theorems are in
`Azurite.AzMvRationalFunction.Equiv.Compare`.
-/

namespace Azurite.AzMvRationalFunction

open Azurite.AzMvPolynomial

variable {n : ℕ} {ord : MonomialOrder}

/-- Total-degree-then-lex comparison of the display fractions, denominator
first. -/
def compare (r s : AzMvRationalFunction n ord) : Ordering :=
  match AzMvPolynomial.compare (displayDen r) (displayDen s) with
  | .eq => AzMvPolynomial.compare (displayNum r) (displayNum s)
  | o => o

instance : Ord (AzMvRationalFunction n ord) := ⟨compare⟩

instance : LT (AzMvRationalFunction n ord) := ⟨fun r s => compare r s = .lt⟩

instance : LE (AzMvRationalFunction n ord) := ⟨fun r s => compare r s ≠ .gt⟩

instance : DecidableLT (AzMvRationalFunction n ord) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

instance : DecidableLE (AzMvRationalFunction n ord) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

end Azurite.AzMvRationalFunction
