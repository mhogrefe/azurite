/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFormula.DegFormula

namespace Azurite

open AzMvPolynomial BPR

private abbrev MvInt3 := AzMvPolynomial 3 AzInt .Degrevlex
private instance : Fact (3 ≤ 26) := ⟨by omega⟩
private def p (s : String) : AzPolynomial MvInt3 :=
  (AzPolynomial.parseStrMvCoeffWith (AbcVar 3) (n := 3) (R := AzInt)
    (ord := .Degrevlex) s).getD 0

#guard toString (azDegEqFormula (p "(3*a+b)*x^2+(-c)*x+(a+b)") (p "(-a*b)*x^2+(a^2-b^2)*x+(a*b)")) == "((x₀+x₁ = 0 ∧ (-x₂ = 0 ∧ 3*x₀+x₁ = 0)) ∧ (x₀*x₁ = 0 ∧ (x₀^2-x₁^2 = 0 ∧ -x₀*x₁ = 0))) ∨ (((x₀+x₁ ≠ 0 ∧ (-x₂ = 0 ∧ 3*x₀+x₁ = 0)) ∧ (x₀*x₁ ≠ 0 ∧ (x₀^2-x₁^2 = 0 ∧ -x₀*x₁ = 0))) ∨ (((-x₂ ≠ 0 ∧ 3*x₀+x₁ = 0) ∧ (x₀^2-x₁^2 ≠ 0 ∧ -x₀*x₁ = 0)) ∨ (3*x₀+x₁ ≠ 0 ∧ -x₀*x₁ ≠ 0)))"

-- Simplified by construction — no post-processing needed
#guard isAzSimplified (azDegEqFormula (p "(3*a+b)*x^2+(-c)*x+(a+b)") (p "(-a*b)*x^2+(a^2-b^2)*x+(a*b)"))

-- `azDegNeqFormula` is just the negation of `azDegEqFormula`.
#guard toString (azDegNeqFormula (p "(3*a+b)*x^2+(-c)*x+(a+b)") (p "(-a*b)*x^2+(a^2-b^2)*x+(a*b)")) == "¬(" ++ toString (azDegEqFormula (p "(3*a+b)*x^2+(-c)*x+(a+b)") (p "(-a*b)*x^2+(a^2-b^2)*x+(a*b)")) ++ ")"

end Azurite
