/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Conversion from `AzMvPolynomial` to `AzPolynomial` (univariate).
-/
module

public import Azurite.AzMvPolynomial.Basic
public import Azurite.AzMvPolynomial.Vars
public import Azurite.AzPolynomial.Basic

@[expose] public section

namespace Azurite
open AzMvPolynomial MonomialOrder

variable {R : Type _} [Semiring R] [DecidableEq R] {ord : MonomialOrder}

/-! ### MonicMonomial.degree -/

/-- The degree of a monic monomial in a single-variable setting (`n = 1`). -/
def MonicMonomial.degree (m : MonicMonomial 1 ord) : ℕ :=
  m.exponent ⟨0, by omega⟩

/-! ### Coefficient array construction -/

/-- Build a dense coefficient array from the terms (single variable case). -/
def buildCoeffsFromTerms (terms : Array (Monomial 1 R ord)) (size : ℕ) : Array R :=
  terms.foldl (fun (acc : Array R) m =>
    let deg := m.monic.degree
    if h : deg < acc.size then acc.set deg m.coeff.val
    else acc) (Array.replicate size (0 : R))

/-- Convert an `AzMvPolynomial 1 R ord` to an `AzPolynomial R`. -/
def AzMvPolynomial.toAzPolynomial
    (p : AzMvPolynomial 1 R ord) : AzPolynomial R :=
  if h : p.terms.size = 0 then AzPolynomial.zero
  else
    let leadTerm := p.terms[0]'(by omega)
    let maxDeg := leadTerm.monic.degree
    let coeffs := buildCoeffsFromTerms p.terms (maxDeg + 1)
    AzPolynomial.normalize coeffs

/-! ### Variant: arbitrary `n`, given a designated variable index `i : Fin n` -/

variable {n : ℕ}

/-- Build a dense coefficient array using the exponent at index `i`. -/
def buildCoeffsFromTermsAt (i : Fin n) (terms : Array (Monomial n R ord))
    (size : ℕ) : Array R :=
  terms.foldl (fun (acc : Array R) m =>
    let deg := m.monic.exponent i
    if h : deg < acc.size then acc.set deg m.coeff.val
    else acc) (Array.replicate size (0 : R))

/-- Convert to univariate given a proof that the polynomial uses at most
    variable index `i`. -/
def AzMvPolynomial.toAzPolynomialAt
    (p : AzMvPolynomial n R ord) {i : Fin n} (_hv : p.vars ⊆ {i}) : AzPolynomial R :=
  if h : p.terms.size = 0 then AzPolynomial.zero
  else
    let leadTerm := p.terms[0]'(by omega)
    let maxDeg := leadTerm.monic.exponent i
    let coeffs := buildCoeffsFromTermsAt i p.terms (maxDeg + 1)
    AzPolynomial.normalize coeffs

end Azurite
