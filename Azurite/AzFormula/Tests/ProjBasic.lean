/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFormula.ProjBasic

/-! Tests of `Azurite.AzFormula.ProjBasic`. -/

namespace Azurite

open AzMvPolynomial BPR

section Tests

open AzMvPolynomial

-- Projection of the empty system: `Ps = [], Qs = []` ⇒ the basic set
-- is all of `C^{k+1}`, and its projection over any variable is `C^k`,
-- which is logically true. With smart constructors absorbing `1 = 0` as
-- trivially false, the formula comes out as `¬(0 ≠ 0)` — still a
-- logical tautology in the ambient field atoms.
#guard toString
    (azProjBasic (k := 2) (D := AzInt) (ord := .Degrevlex) [] []) ==
  "¬(0 ≠ 0)"

-- `Qs ≠ []` with `Ps = []`: same structural result as the empty system,
-- because posgcd on an empty `Ps` still gives `[(0, true)]` and the
-- outer posgcd only changes via `extra` which is `1^d`-capped on `Qs.prod`.
#guard toString
    (azProjBasic (k := 2) (D := AzInt) (ord := .Degrevlex) [] [X 0]) ==
  "¬(0 ≠ 0)"

-- DNF extraction: single atom ⇒ 1 clause with one equality.
#guard
  let clauses := azToConjDisjForms (D := AzInt) (ord := .Degrevlex) (n := 3)
    (azEqZero (X 0))
  clauses.length == 1 ∧ clauses == [([X (0 : Fin 3)], [])]

-- DNF extraction: disjunction ⇒ 2 clauses.
#guard
  let clauses := azToConjDisjForms (D := AzInt) (ord := .Degrevlex) (n := 3)
    (Formula.or (azEqZero (X 0)) (azEqZero (X 1)))
  clauses.length == 2

-- DNF extraction: conjunction ⇒ 1 clause with both atoms.
#guard
  let clauses := azToConjDisjForms (D := AzInt) (ord := .Degrevlex) (n := 3)
    (Formula.and (azEqZero (X 0)) (azNeZero (X 1)))
  clauses == [([X (0 : Fin 3)], [X (1 : Fin 3)])]

-- DNF extraction: distribute `and` over `or` ⇒ 2 clauses.
#guard
  let clauses := azToConjDisjForms (D := AzInt) (ord := .Degrevlex) (n := 3)
    (Formula.and (azEqZero (X 0))
      (Formula.or (azNeZero (X 1)) (azEqZero (X 2))))
  clauses.length == 2

-- DNF extraction: negation absorbs into atom flip via toNNF.
#guard
  let clauses := azToConjDisjForms (D := AzInt) (ord := .Degrevlex) (n := 3)
    (Formula.not (azEqZero (X 0)))
  clauses == [([], [X (0 : Fin 3)])]

-- `azProjectQF` normalizes its output with `toNNF` and `azSimplify`,
-- so `¬(P = 0)` atoms are pushed into `P ≠ 0` atoms. The result
-- should contain no residual `¬` characters.
#guard
  let s := toString (azProjectQF (k := 2) (D := AzInt) (ord := .Degrevlex)
    (azEqZero (n := 3) (X 0)) trivial)
  !s.contains '¬'

#guard
  let s := toString (azProjectQF (k := 2) (D := AzInt) (ord := .Degrevlex)
    (Formula.not (azEqZero (n := 3) (X 0))) trivial)
  !s.contains '¬'

-- `azProjectQFAt i` projects variable `i` by renaming it to `0` first.
-- Projecting variable `1` of `X₁ = 0` agrees (after renaming) with
-- projecting variable `0` of `X₀ = 0`.
#guard toString (azProjectQFAt (k := 2) (D := AzInt) (ord := .Degrevlex)
    (1 : Fin 3) (azEqZero (n := 3) (X 1)) trivial) ==
  toString (azProjectQF (k := 2) (D := AzInt) (ord := .Degrevlex)
    (azEqZero (n := 3) (X 0)) trivial)

-- Projecting `d` from the system `d^4 + a*d^2 + b*d + c = 0 ∧
-- 4*d^3 + 2*a*d + b = 0` (the polynomial and its derivative).
-- Variables named via `AbcVar 4`: a, b, c, d ↔ X 0, X 1, X 2, X 3.
-- The projected formula is displayed with `AbcVar 3` naming (a, b, c),
-- since `d` has been eliminated.
local instance : Fact (4 ≤ 26) := ⟨by omega⟩
local instance : Fact (3 ≤ 26) := ⟨by omega⟩

private def parseAbc4 (s : String) : AzMvPolynomial 4 AzInt .Degrevlex :=
  (AzMvPolynomial.parseStrWith (AbcVar 4) (n := 4) (R := AzInt)
    (ord := .Degrevlex) s).getD 0

#guard (BPR.Formula.toStrWith (AbcVar 3) <|
  azProjectQFAt (k := 3) (D := AzInt) (ord := .Degrevlex) (3 : Fin 4)
    (Formula.and
      (azEqZero (parseAbc4 "d^4+a*d^2+b*d+c"))
      (azEqZero (parseAbc4 "4*d^3+2*a*d+b")))
    ⟨trivial, trivial⟩)
=
  "((-8*c ≠ 0 ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 ≠ 0)) ∧ (-65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 ≠ 0 ∧ ((-65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 ≠ 0 ∨ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 ≠ 0) ∧ (-65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0 ∨ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0)))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 ≠ 0)) ∧ (-65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0)) " ++
  "∨ (((-8*c ≠ 0 ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0)) ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ (-64*a*c^2-768*a*b = 0 ∨ -128*c^3-576*a^2+512*b*c ≠ 0))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0)) ∧ ((-64*a*c^2-768*a*b ≠ 0 ∧ -128*c^3-576*a^2+512*b*c = 0) ∧ ((-64*a*c^2-768*a*b ≠ 0 ∨ (-64*a*c^2-768*a*b ≠ 0 ∨ -128*c^3-576*a^2+512*b*c ≠ 0)) ∧ (-64*a*c^2-768*a*b = 0 ∨ (-64*a*c^2-768*a*b = 0 ∨ -128*c^3-576*a^2+512*b*c ≠ 0))))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-128*c^3-576*a^2+512*b*c ≠ 0 ∧ -65536*a^2*c^5+262144*b*c^6-442368*a^4*c^2+2359296*a^2*b*c^3-2097152*b^2*c^4+4194304*b^3*c^2 = 0)) ∧ ((-64*a*c^2-768*a*b = 0 ∧ -128*c^3-576*a^2+512*b*c = 0) ∧ (-64*a*c^2-768*a*b = 0 ∨ -128*c^3-576*a^2+512*b*c ≠ 0))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b ≠ 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ (-64*a*c^2-768*a*b ≠ 0 ∧ ((-64*a*c^2-768*a*b ≠ 0 ∨ -64*a*c^2-768*a*b ≠ 0) ∧ (-64*a*c^2-768*a*b = 0 ∨ -64*a*c^2-768*a*b = 0)))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b ≠ 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ (-64*a*c^2-768*a*b = 0 ∧ -64*a*c^2-768*a*b = 0)) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b = 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ (-8*c ≠ 0 ∧ (-16*b = 0 ∨ (-12*a ≠ 0 ∨ -8*c ≠ 0)))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b = 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ ((-12*a ≠ 0 ∧ -8*c = 0) ∧ (-16*b = 0 ∨ (-12*a ≠ 0 ∨ -8*c ≠ 0)))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b = 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ ((-16*b ≠ 0 ∧ (-12*a = 0 ∧ -8*c = 0)) ∧ ((-16*b ≠ 0 ∨ (-16*b ≠ 0 ∨ (-12*a ≠ 0 ∨ -8*c ≠ 0))) ∧ (-16*b = 0 ∨ (-16*b = 0 ∨ (-12*a ≠ 0 ∨ -8*c ≠ 0)))))) " ++
  "∨ (((-8*c ≠ 0 ∧ (-64*a*c^2-768*a*b = 0 ∧ -128*c^3-576*a^2+512*b*c = 0)) ∧ ((-16*b = 0 ∧ (-12*a = 0 ∧ -8*c = 0)) ∧ (-16*b = 0 ∨ (-12*a ≠ 0 ∨ -8*c ≠ 0)))) " ++
  "∨ ((((-12*a ≠ 0 ∧ -8*c = 0) ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 ≠ 0) ∧ (-20736*a^5+55296*a^3*b*c+196608*a*b^3 ≠ 0 ∧ ((-20736*a^5+55296*a^3*b*c+196608*a*b^3 ≠ 0 ∨ -20736*a^5+55296*a^3*b*c+196608*a*b^3 ≠ 0) ∧ (-20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0 ∨ -20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0)))) " ++
  "∨ ((((-12*a ≠ 0 ∧ -8*c = 0) ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 ≠ 0) ∧ (-20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0 ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0)) " ++
  "∨ ((((-12*a ≠ 0 ∧ -8*c = 0) ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0) ∧ (-12*a ≠ 0 ∧ (-16*b = 0 ∨ -12*a ≠ 0))) " ++
  "∨ ((((-12*a ≠ 0 ∧ -8*c = 0) ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0) ∧ ((-16*b ≠ 0 ∧ -12*a = 0) ∧ ((-16*b ≠ 0 ∨ (-16*b ≠ 0 ∨ -12*a ≠ 0)) ∧ (-16*b = 0 ∨ (-16*b = 0 ∨ -12*a ≠ 0))))) " ++
  "∨ ((((-12*a ≠ 0 ∧ -8*c = 0) ∧ -20736*a^5+55296*a^3*b*c+196608*a*b^3 = 0) ∧ ((-16*b = 0 ∧ -12*a = 0) ∧ (-16*b = 0 ∨ -12*a ≠ 0))) " ++
  "∨ (((-16*b ≠ 0 ∧ (-12*a = 0 ∧ -8*c = 0)) ∧ (-16*b ≠ 0 ∧ ((-16*b ≠ 0 ∨ -16*b ≠ 0) ∧ (-16*b = 0 ∨ -16*b = 0)))) " ++
  "∨ (((-16*b ≠ 0 ∧ (-12*a = 0 ∧ -8*c = 0)) ∧ (-16*b = 0 ∧ -16*b = 0)) " ++
  "∨ (-16*b = 0 ∧ (-12*a = 0 ∧ -8*c = 0)))))))))))))))))))"

-- Exercise 1.9(a): conditions on (a, b, c) for P = a*X^2+b*X+c and its
-- derivative P' = 2*a*X+b to have a common root.
#guard (BPR.Formula.toStrWith (AbcVar 3) <|
  azProjectQFAt (k := 3) (D := AzInt) (ord := .Degrevlex) (3 : Fin 4)
    (Formula.and
      (azEqZero (parseAbc4 "a*d^2+b*d+c"))
      (azEqZero (parseAbc4 "2*a*d+b")))
    ⟨trivial, trivial⟩)
=
  "((2*c ≠ 0 ∧ a^2*c-4*b*c^2 ≠ 0) ∧ (a^2*c-4*b*c^2 ≠ 0 ∧ ((a^2*c-4*b*c^2 ≠ 0 ∨ a^2*c-4*b*c^2 ≠ 0) ∧ (a^2*c-4*b*c^2 = 0 ∨ a^2*c-4*b*c^2 = 0)))) " ++
  "∨ (((2*c ≠ 0 ∧ a^2*c-4*b*c^2 ≠ 0) ∧ (a^2*c-4*b*c^2 = 0 ∧ a^2*c-4*b*c^2 = 0)) " ++
  "∨ (((2*c ≠ 0 ∧ a^2*c-4*b*c^2 = 0) ∧ (2*c ≠ 0 ∧ (a = 0 ∨ 2*c ≠ 0))) " ++
  "∨ (((2*c ≠ 0 ∧ a^2*c-4*b*c^2 = 0) ∧ ((a ≠ 0 ∧ 2*c = 0) ∧ ((a ≠ 0 ∨ (a ≠ 0 ∨ 2*c ≠ 0)) ∧ (a = 0 ∨ (a = 0 ∨ 2*c ≠ 0))))) " ++
  "∨ (((2*c ≠ 0 ∧ a^2*c-4*b*c^2 = 0) ∧ ((a = 0 ∧ 2*c = 0) ∧ (a = 0 ∨ 2*c ≠ 0))) " ++
  "∨ (((a ≠ 0 ∧ 2*c = 0) ∧ (a ≠ 0 ∧ ((a ≠ 0 ∨ a ≠ 0) ∧ (a = 0 ∨ a = 0)))) " ++
  "∨ (((a ≠ 0 ∧ 2*c = 0) ∧ (a = 0 ∧ a = 0)) " ++
  "∨ (((a = 0 ∧ 2*c = 0) ∧ (c ≠ 0 ∧ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0)))) " ++
  "∨ (((a = 0 ∧ 2*c = 0) ∧ ((a ≠ 0 ∧ c = 0) ∧ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0)))) " ++
  "∨ (((a = 0 ∧ 2*c = 0) ∧ ((b ≠ 0 ∧ (a = 0 ∧ c = 0)) ∧ ((b ≠ 0 ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (b = 0 ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0)))))) " ++
  "∨ ((a = 0 ∧ 2*c = 0) ∧ ((b = 0 ∧ (a = 0 ∧ c = 0)) ∧ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0)))))))))))))"

-- Exercise 1.9(b): conditions on (a, b, c) for P = a*X^2+b*X+c to have
-- a root which is not a root of P' = 2*a*X+b.
#guard (BPR.Formula.toStrWith (AbcVar 3) <|
  azProjectQFAt (k := 3) (D := AzInt) (ord := .Degrevlex) (3 : Fin 4)
    (Formula.and
      (azEqZero (parseAbc4 "a*d^2+b*d+c"))
      (azNeZero (parseAbc4 "2*a*d+b")))
    ⟨trivial, trivial⟩)
=
  "((c ≠ 0 ∧ (-2*a^2*c^3+8*b*c^4 ≠ 0 ∧ a^6*c^5-12*a^4*b*c^6+48*a^2*b^2*c^7-64*b^3*c^8 ≠ 0)) ∧ ((a^6*c^5-12*a^4*b*c^6+48*a^2*b^2*c^7-64*b^3*c^8 ≠ 0 ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (a^6*c^5-12*a^4*b*c^6+48*a^2*b^2*c^7-64*b^3*c^8 = 0 ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))))) " ++
  "∨ (((c ≠ 0 ∧ (-2*a^2*c^3+8*b*c^4 ≠ 0 ∧ a^6*c^5-12*a^4*b*c^6+48*a^2*b^2*c^7-64*b^3*c^8 = 0)) ∧ (((-a^3*c^2+4*a*b*c^3 ≠ 0 ∨ -2*a^2*c^3+8*b*c^4 ≠ 0) ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((-a^3*c^2+4*a*b*c^3 = 0 ∨ -2*a^2*c^3+8*b*c^4 ≠ 0) ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (-2*a^2*c^3+8*b*c^4 = 0 ∨ (a = 0 ∨ c ≠ 0))))) " ++
  "∨ (((c ≠ 0 ∧ (-a^3*c^2+4*a*b*c^3 ≠ 0 ∧ -2*a^2*c^3+8*b*c^4 = 0)) ∧ ((-a^3*c^2+4*a*b*c^3 ≠ 0 ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (-a^3*c^2+4*a*b*c^3 = 0 ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))))) " ++
  "∨ (((c ≠ 0 ∧ (-a^3*c^2+4*a*b*c^3 = 0 ∧ -2*a^2*c^3+8*b*c^4 = 0)) ∧ (((b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0)) ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((b = 0 ∨ (a ≠ 0 ∨ c ≠ 0)) ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((a = 0 ∨ c ≠ 0) ∨ (a = 0 ∨ c ≠ 0)) ∧ (c = 0 ∨ c = 0))))) " ++
  "∨ ((((a ≠ 0 ∧ c = 0) ∧ -a^7+6*a^5*b*c-12*a^3*b^2*c^2+8*a*b^3*c^3 ≠ 0) ∧ ((-a^7+6*a^5*b*c-12*a^3*b^2*c^2+8*a*b^3*c^3 ≠ 0 ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (-a^7+6*a^5*b*c-12*a^3*b^2*c^2+8*a*b^3*c^3 = 0 ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))))) " ++
  "∨ ((((a ≠ 0 ∧ c = 0) ∧ -a^7+6*a^5*b*c-12*a^3*b^2*c^2+8*a*b^3*c^3 = 0) ∧ (((b ≠ 0 ∨ a ≠ 0) ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((b = 0 ∨ a ≠ 0) ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (a = 0 ∨ (a = 0 ∨ c ≠ 0))))) " ++
  "∨ (((b ≠ 0 ∧ (a = 0 ∧ c = 0)) ∧ ((b ≠ 0 ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (b = 0 ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))))) " ++
  "∨ ((b = 0 ∧ (a = 0 ∧ c = 0)) ∧ (((a^3 ≠ 0 ∨ (6*a^2*c ≠ 0 ∨ (12*a*c^2 ≠ 0 ∨ 8*c^3 ≠ 0))) ∨ (b ≠ 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((a^3 = 0 ∨ (6*a^2*c ≠ 0 ∨ (12*a*c^2 ≠ 0 ∨ 8*c^3 ≠ 0))) ∨ (b = 0 ∨ (a ≠ 0 ∨ c ≠ 0))) ∧ (((6*a^2*c = 0 ∨ (12*a*c^2 ≠ 0 ∨ 8*c^3 ≠ 0)) ∨ (a = 0 ∨ c ≠ 0)) ∧ ((12*a*c^2 = 0 ∨ 8*c^3 ≠ 0) ∨ c = 0)))))))))))"

end Tests

end Azurite
