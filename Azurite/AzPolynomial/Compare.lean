/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Parse
public import Azurite.AzInt.ParsableElement
public import Azurite.AzRat.Instances
public import Azurite.AzRat.ParsableElement
public import Azurite.AzInt.Equiv.Compare

@[expose] public section

/-!
# A total order on `AzPolynomial` (ordered coefficients)

Polynomials are ordered **by degree first, then lexicographically with the
higher-degree coefficients most significant** — a canonical total order for
sorting lists of polynomials. Concretely, since the coefficient arrays are
normalized (no trailing zeros), this is: compare array sizes, then scan the
coefficients downward from the top.

The zero polynomial (empty array) is the least element; any polynomial of
lower degree precedes any of higher degree regardless of coefficient signs.

`LT`/`LE`/`Ord` instances (with decidability) live here; the `LinearOrder`
instance with its laws is in `Azurite.AzPolynomial.Equiv.Compare`.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R] [LinearOrder R]

/-- Top-down lexicographic scan: compare coefficients at indices
`k-1, k-2, …, 0`, most significant first. -/
def compareTopDown (a b : Array R) : ℕ → Ordering
  | 0 => .eq
  | k + 1 =>
    match compare (a.getD k 0) (b.getD k 0) with
    | .eq => compareTopDown a b k
    | o => o

/-- **Degree-then-lexicographic comparison**: by size of the (normalized)
coefficient array, then top-down through the coefficients. -/
def compare (p q : AzPolynomial R) : Ordering :=
  if p.coeffs.size < q.coeffs.size then .lt
  else if q.coeffs.size < p.coeffs.size then .gt
  else compareTopDown p.coeffs q.coeffs p.coeffs.size

instance : Ord (AzPolynomial R) := ⟨compare⟩

instance : LT (AzPolynomial R) := ⟨fun p q => compare p q = .lt⟩

instance : LE (AzPolynomial R) := ⟨fun p q => compare p q ≠ .gt⟩

instance : DecidableLT (AzPolynomial R) := fun _ _ => inferInstanceAs (Decidable (_ = _))

instance : DecidableLE (AzPolynomial R) := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

end Azurite.AzPolynomial
