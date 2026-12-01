/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Computable version of BPR's `leafFormula` (Lemma 1.19).

  Operates on `AzPolynomial (AzMvPolynomial k D ord)` and produces
  `Formula (Fin k) (AzFieldAtom k D ord)`, using smart constructors
  (`azSmartAnd`) to absorb trivial atoms during construction.
-/
module

public import Azurite.AzFormula.DegFormula
public import Azurite.AzFormula.ToString
public import Azurite.AzPolynomial.PRem
public import Azurite.AzPolynomial.TRems
public import Azurite.AzPolynomial.MvCoeffParse
public import Azurite.AzInt.Instances
public import Azurite.AzInt.ParsableElement
public import Azurite.AzMvPolynomial.ParsableCoeff.AzInt

@[expose] public section

namespace Azurite

open AzMvPolynomial BPR

variable {k : ℕ} {D : Type _} [CommRing D] [IsDomain D] [DecidableEq D]
         {ord : MonomialOrder}

/-- Auxiliary for `azLeafFormula`: conjoins degree formulas along the
interior of a path in `TRems(P, Q)`. Mirrors BPR's `leafFormulaAux`
but uses `pRem` (computable) and `azSmartAnd` (trivial-atom absorbing). -/
def azLeafFormulaAux
    (parent cur : AzPolynomial (AzMvPolynomial k D ord)) :
    List (AzPolynomial (AzMvPolynomial k D ord)) →
    Formula (Fin k) (AzFieldAtom k D ord)
  | [] => azDegFormula (-(AzPolynomial.pRem parent cur)) ⊥
  | next :: rest =>
    if next == 0 then
      azDegFormula (-(AzPolynomial.pRem parent cur)) ⊥
    else
      azSmartAnd
        (azDegFormula (-(AzPolynomial.pRem parent cur)) (↑next.natDegree))
        (azLeafFormulaAux cur next rest)

/-- BPR's leaf formula `C_L` for a root-to-leaf path in `TRems(P, Q)`.
Computable version using smart constructors to absorb trivial atoms.

`path` is the list of node polynomials on the path **after the root**
(starting from a child of `P`). When the first element is `0`, the
formula is just `azDegFormula Q ⊥` (i.e. `Q_y = 0`). -/
def azLeafFormula
    (P Q : AzPolynomial (AzMvPolynomial k D ord))
    (path : List (AzPolynomial (AzMvPolynomial k D ord))) :
    Formula (Fin k) (AzFieldAtom k D ord) :=
  match path with
  | [] => azDegFormula Q ⊥
  | q :: rest =>
    if q == 0 then azDegFormula Q ⊥
    else azSmartAnd (azDegFormula Q (↑q.natDegree)) (azLeafFormulaAux P q rest)

/-! ### Tests -/

end Azurite
