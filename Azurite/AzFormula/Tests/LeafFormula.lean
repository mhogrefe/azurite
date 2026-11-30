/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFormula.LeafFormula

/-! Tests of `Azurite.AzFormula.LeafFormula`. -/

namespace Azurite

open AzMvPolynomial BPR

section Tests

private abbrev MvInt3 := AzMvPolynomial 3 AzInt .Degrevlex
private instance : Fact (3 ≤ 26) := ⟨by omega⟩
private def p (s : String) : AzPolynomial MvInt3 :=
  (AzPolynomial.parseStrMvCoeffWith (AbcVar 3) (n := 3) (R := AzInt)
    (ord := .Degrevlex) s).getD 0
private def s (q : AzPolynomial MvInt3) : String :=
  q.toStrMvCoeffWith (AbcVar 3)

-- Helper: leaf paths of a rose tree
private def rtLeafPaths {α : Type*} : AzPolynomial.RoseTree α → List (List α)
  | .node _ [] => [[]]
  | .node _ cs => cs.flatMap fun c =>
      (rtLeafPaths c).map (c.root :: ·)

-- Path [0]: Q_y = 0
#guard toString (azLeafFormula (p "x+(a)") (p "x+(b)") [p "0"]) ==
  toString (azDegFormula (p "x+(b)") (⊥ : WithBot ℕ))

-- Path []: same as [0]
#guard toString (azLeafFormula (p "x+(a)") (p "x+(b)") []) ==
  toString (azDegFormula (p "x+(b)") (⊥ : WithBot ℕ))

-- Q = (1) (constant), path = [(1)]:
-- degFormula((1), 0): coeff 0 = 1 is a nonzero constant, so azNeZero 1
-- is trivially true and azSmartAnd absorbs → azTrueFormula.
-- pRem(x+(a), (1)) = 0, so azLeafFormulaAux gives degFormula(0, ⊥) = azTrueFormula.
-- azSmartAnd (true) (true) → azTrueFormula.
#guard toString (azLeafFormula (p "x+(a)") (p "(1)") [p "(1)"]) == "0 = 0"

-- BPR Example 1.17: P = x^4+(a)*x^2+(b)*x+(c), Q = (4)*x^3+(2*a)*x+(b)
private def ex117P := p "x^4+(a)*x^2+(b)*x+(c)"
private def ex117Q := p "(4)*x^3+(2*a)*x+(b)"
private def ex117tree := AzPolynomial.tremsTree ex117P ex117Q

-- Extract leaf paths (rtLeafPaths gives paths starting from root's children)
private def ex117paths : List (List (AzPolynomial MvInt3)) :=
  rtLeafPaths ex117tree

-- 9 leaf paths (matching the nine 0-sentinel leaves from TRems tests)
#guard ex117paths.length == 9

-- Path [Q, t3, 0]: through (-16c)
#guard s (ex117paths.getD 6 [] |>.getD 0 0) == "(4)*x^3+(2*a)*x+(b)"
#guard s (ex117paths.getD 6 [] |>.getD 1 0) == "(-16*c)"

-- All nine leaf formulas are well-formed
#guard (ex117paths.map (azLeafFormula ex117P ex117Q)).length == 9

-- Simplified by construction
#guard (ex117paths.map (azLeafFormula ex117P ex117Q)).all isAzSimplified

end Tests

end Azurite
