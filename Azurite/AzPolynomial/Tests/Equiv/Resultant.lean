/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.Equiv.Resultant

namespace Azurite.AzPolynomial

open Azurite.BPR.Chapter4 Polynomial _root_.AzPolynomial

/-! ### Computational example (BPR Exercise 8.2)

The resultant of two general quadratics `a₂x² + a₁x + a₀` and `b₂x² + b₁x + b₀`, computed as
values of `AzPolynomial (AzMvPolynomial 6 AzInt)` (univariate in `x`, with coefficients in the
ring `AzInt[a₂,a₁,a₀,b₂,b₁,b₀]`).  This exercises the equal-degree branch: forming
`Q₁ = a₂·Q − b₂·P` (degree 1) and dividing the degree-`1` signed-subresultant computation by `a₂`.
The output is the classical `(a₀b₂−a₂b₀)² − (a₀b₁−a₁b₀)(a₁b₂−a₂b₁)`. -/
section Example

private abbrev MvR6 := AzMvPolynomial 6 AzInt .Degrevlex

/-- The six coefficient names, parsed/printed via `ListVar`. -/
private def quadVars : List String := ["a₂", "a₁", "a₀", "b₂", "b₁", "b₀"]

private instance : Fact quadVars.Nodup := ⟨by decide⟩
-- `decide` cannot evaluate the characters of a non-ASCII string literal; `simp` can.
private instance : Fact (ListVar.ListVarParsable quadVars) :=
  ⟨by simp [ListVar.ListVarParsable, quadVars, isPolySyntaxChar, ToString.toString]⟩

/-- Parse a string as an `AzPolynomial MvR6` (outer variable `x`, inner variables `quadVars`). -/
private def parseQuad (s : String) : AzPolynomial MvR6 :=
  (parseStrMvCoeffWith (ListVar quadVars) (n := 6) (R := AzInt) (ord := .Degrevlex) s).getD 0

-- `Res(a₂x²+a₁x+a₀, b₂x²+b₁x+b₀) = (a₀b₂−a₂b₀)² − (a₀b₁−a₁b₀)(a₁b₂−a₂b₁)`.
#guard (resultant (parseQuad "(a₂)*x^2+(a₁)*x+(a₀)") (parseQuad "(b₂)*x^2+(b₁)*x+(b₀)")).toStrWith
      (ListVar quadVars)
    == "a₀^2*b₂^2-a₁*a₀*b₂*b₁+a₂*a₀*b₁^2+a₁^2*b₂*b₀-2*a₂*a₀*b₂*b₀-a₂*a₁*b₁*b₀+a₂^2*b₀^2"

end Example

end Azurite.AzPolynomial
