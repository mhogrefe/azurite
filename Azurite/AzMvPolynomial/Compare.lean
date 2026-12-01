/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMvPolynomial.Basic
public import Azurite.AzMvPolynomial.Parse
public import Azurite.AzMvPolynomial.ToString
public import Azurite.AzInt.Equiv.Compare
public import Azurite.AzRat.Instances

@[expose] public section

/-!
# A total order on `AzMvPolynomial` (ordered coefficients)

Multivariate polynomials are ordered **by total degree first, then
lexicographically by the monomial order with the higher monomials most
significant** — the direct analogue of the univariate degree-then-top-down
order, and a canonical total order for sorting lists of polynomials.

Concretely, since each term array is normalized (sorted strictly descending
by monic part, no zero coefficients, no duplicates), the comparison is:

* compare the *degree keys* — `0` for the zero polynomial (making it the
  least element, exactly as the univariate order's zero-size does), and
  `totalDegree + 1` otherwise, so total degree dominates;
* on a tie, scan the two descending term lists together, comparing
  coefficients **at the larger monic where they differ, an absent term
  contributing `0`** (`compareTerms`).

The zero-least convention makes the canonical map from `AzPolynomial`
order-preserving (`Azurite.AzMvPolynomial.Equiv.Compare`), matching the
univariate order where `0` precedes even the negative constants.

`LT`/`LE`/`Ord` (with decidability) live here; the `LinearOrder` instance
with its laws, and the order-preservation of the univariate embedding, are
in `Azurite.AzMvPolynomial.Equiv.Compare`.

(Inside this namespace `compare` on coefficients / monics / naturals must be
written `Ord.compare` — `AzMvPolynomial.compare` shadows the export.)
-/

namespace Azurite.AzMvPolynomial

variable {R : Type _} [Semiring R] [LinearOrder R] {n : ℕ} {ord : MonomialOrder}

/-- Scan two descending, normalized term lists together, comparing
"lexicographically with implicit zeros": at the largest monic where the two
differ, compare the coefficients (an absent term contributing `0`; a present
coefficient is never `0`, so those comparisons are always decisive). -/
def compareTerms : List (Monomial n R ord) → List (Monomial n R ord) → Ordering
  | [], [] => .eq
  | [], (y :: _) => Ord.compare (0 : R) y.coeff.val
  | (x :: _), [] => Ord.compare x.coeff.val (0 : R)
  | (x :: xs), (y :: ys) =>
    match Ord.compare x.monic y.monic with
    | .gt => Ord.compare x.coeff.val (0 : R)
    | .lt => Ord.compare (0 : R) y.coeff.val
    | .eq =>
      match Ord.compare x.coeff.val y.coeff.val with
      | .eq => compareTerms xs ys
      | o => o

/-- The degree key: `0` for the zero polynomial (least element), otherwise
`totalDegree + 1`, so total degree dominates the comparison. -/
def degreeKey (p : AzMvPolynomial n R ord) : ℕ :=
  if p.terms.isEmpty then 0 else p.totalDegree + 1

/-- **Total-degree-then-lexicographic comparison**: by degree key, then the
top-down monomial scan of the descending term lists. -/
def compare (p q : AzMvPolynomial n R ord) : Ordering :=
  match Ord.compare (degreeKey p) (degreeKey q) with
  | .eq => compareTerms p.terms.toList q.terms.toList
  | o => o

instance : Ord (AzMvPolynomial n R ord) := ⟨compare⟩

instance : LT (AzMvPolynomial n R ord) := ⟨fun p q => compare p q = .lt⟩

instance : LE (AzMvPolynomial n R ord) := ⟨fun p q => compare p q ≠ .gt⟩

instance : DecidableLT (AzMvPolynomial n R ord) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

instance : DecidableLE (AzMvPolynomial n R ord) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

end Azurite.AzMvPolynomial
