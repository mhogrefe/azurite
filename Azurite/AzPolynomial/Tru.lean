/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Truncate
public import Azurite.AzMvPolynomial.Equiv.Algebra
public import Azurite.AzPolynomial.MvCoeffParse

@[expose] public section

/-!
# Set of truncations `tru(p)` for `AzPolynomial`

Computable version of BPR's recursive *set of truncations* `Tru(Q)` for
a polynomial `Q ∈ D[Y_1, …, Y_k][X]`, represented as
`AzPolynomial (AzMvPolynomial k D ord)`.

The result is a `List` (naturally ordered by decreasing degree) rather
than a `Set`, making it fully computable.  The equivalence to the
noncomputable `Azurite.BPR.Tru` is proved in `Equiv/Tru.lean`.
-/

namespace Azurite.AzPolynomial

open AzMvPolynomial

variable {k : ℕ} {D : Type _} [CommRing D] [IsDomain D] [DecidableEq D]
         {ord : MonomialOrder}

/-- Computable **set of truncations** of
`p ∈ D[Y_1, …, Y_k][X]`, matching BPR's `Tru(Q)`:

* `p = 0` → `[]`
* `lcof(p)` is constant in `D`, or `deg(p) = 0` → `[p]`
* otherwise → `p :: tru (truncate (natDegree p − 1) p)` -/
def tru (p : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) :=
  if p == 0 then []
  else if p.leadingCoeff.isConstant || p.natDegree == 0 then [p]
  else p :: tru (truncate (p.natDegree - 1) p)
termination_by p.natDegree
decreasing_by
  have hQpos : 0 < p.natDegree := by
    simp only [Bool.or_eq_true, beq_iff_eq] at *
    omega
  have h := natDegree_truncate_le (p.natDegree - 1) p
  omega

/-! ### Tests -/

end Azurite.AzPolynomial
