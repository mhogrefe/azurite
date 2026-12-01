/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Parse
public import Azurite.AzInt.Instances
public import Azurite.AzInt.ParsableElement
public import Azurite.AzInt.Equiv.Compare
public import Azurite.AzRat.Instances
public import Azurite.AzRat.ParsableElement
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section

/-!
# Norm Square, Length, and Measure

Computable counterparts of BPR §10.1's norm, length, and measure of a
polynomial (`Azurite.BPR.polyNorm`/`polyLength`/`polyMeasure`), for
polynomials with coefficients in an ordered ring (where `|aᵢ|² = aᵢ²`):

* `normSq p = ∑ᵢ aᵢ²` — the **square** of the norm `∥P∥ = √(∑ᵢ |aᵢ|²)`; the
  norm itself is irrational in general, but its square is exactly computable;
* `length p = ∑ᵢ |aᵢ|` — the length `Len(P)`;
* `measure p roots = |aₚ| · ∏ᵢ max(1, |zᵢ|)` — the measure `Mea(P)`,
  relative to a **given** root list, the parameterization of BPR's display
  (10.1) itself: the roots of `P` are algebraic and cannot be produced
  exactly from the coefficients, so the caller supplies them (with
  multiplicity) and the measure is exact in terms of them.

All three are single `O(n)` folds over the coefficient array (resp. the root
list).
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [Semiring R]

/-- **Square of the norm**: `∥P∥² = ∑ᵢ aᵢ²`. -/
def normSq (p : AzPolynomial R) : R :=
  p.coeffs.foldl (fun acc a => acc + a * a) 0

variable {S : Type _} [Ring S] [LinearOrder S]

/-- **Length**: `Len(P) = ∑ᵢ |aᵢ|`. -/
def length (p : AzPolynomial S) : S :=
  p.coeffs.foldl (fun acc a => acc + |a|) 0

/-- **Measure** relative to a given root list:
`Mea(P) = |aₚ| · ∏ᵢ max(1, |zᵢ|)` where the `zᵢ` are supplied by the caller
(with multiplicity), per BPR display (10.1). -/
def measure (p : AzPolynomial S) (roots : List S) : S :=
  roots.foldl (fun acc z => acc * max 1 |z|) |p.leadingCoeff|

end Azurite.AzPolynomial
