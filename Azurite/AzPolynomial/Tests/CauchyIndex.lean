/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.CauchyIndex

namespace Azurite.AzPolynomial

open Azurite.BPR (ExtendedPoint)

/-- `P = X² − 1` has roots at `±1`, so `Ind(P'/P; −∞, +∞) = 2`. -/
private def Q_ex : AzPolynomial AzRat := (parseAzPolynomial "x^2-1").get!
private def Q'_ex : AzPolynomial AzRat := (parseAzPolynomial "2*x").get!

#guard cauchyIndexOnSRem Q'_ex Q_ex .negInf .posInf = 2

/-- Integer-coefficient example: `P = X² − 1`, `P' = 2X`. -/
private def Q_int : AzPolynomial AzInt := (parseAzPolynomial "x^2-1").get!
private def Q'_int : AzPolynomial AzInt := (parseAzPolynomial "2*x").get!

#guard cauchyIndexOnIntSRem Q'_int Q_int .negInf .posInf = 2

-- Trivial: `Q = 0` gives Ind = 0.
#guard cauchyIndexOnSRem (0 : AzPolynomial AzRat) Q_ex .negInf .posInf = 0

private def Q_taQ_ex : AzPolynomial AzRat := (parseAzPolynomial "x").get!

#guard tarskiQueryOnSRem Q_taQ_ex Q_ex .negInf .posInf = 0
#guard tarskiQueryOnSRem Q_taQ_ex Q_ex (.finite 0) .posInf = 1
#guard tarskiQueryOnSRem Q_taQ_ex Q_ex .negInf (.finite 0) = -1

-- Trivial: `Q = 1` gives `TaQ = #roots in interval`.
#guard tarskiQueryOnSRem (1 : AzPolynomial AzRat) Q_ex .negInf .posInf = 2

-- Integer-coefficient example (`Q = X`).
#guard tarskiQueryOnIntSRem ((parseAzPolynomial "x").get! : AzPolynomial AzInt) Q_int
  .negInf .posInf = 0

private def ppI (str : String) : AzPolynomial AzInt := (parseAzPolynomial (R := AzInt) str).get!

-- `P = X² − 1` (roots `±1`), `Q = P' = 2X` ⇒ `Ind(P'/P) = #real roots = 2`.
#guard cauchyIndex (ppI "2*x") (ppI "x^2-1") = 2
-- `P = X³ − X` (roots `0, ±1`), `Q = P' = 3X² − 1` ⇒ `3`.
#guard cauchyIndex (ppI "3*x^2-1") (ppI "x^3-x") = 3
-- Defective: `P = X⁴ − 1` (real roots `±1`), `Q = P' = 4X³` ⇒ `2`.
#guard cauchyIndex (ppI "4*x^3") (ppI "x^4-1") = 2
-- `Ind(X/(X² − 1)) = 2` (both poles jump `−∞ → +∞`).
#guard cauchyIndex (ppI "x") (ppI "x^2-1") = 2
-- `deg Q > deg P` triggers the `pRem` normalization.
#guard cauchyIndex (ppI "x^3") (ppI "x^2-1") = 2
-- `deg Q = deg P` also triggers `pRem`.
#guard cauchyIndex (ppI "x^2+x") (ppI "x^2-1") = 1
-- `P ∣ Q` ⇒ `pRem = 0` ⇒ `Ind = 0`.
#guard cauchyIndex (ppI "2*x^2-2") (ppI "x^2-1") = 0

-- Agreement with the signed-remainder whole-line Cauchy index on each input.
#guard cauchyIndex (ppI "2*x") (ppI "x^2-1")
        = cauchyIndexOnIntSRem (ppI "2*x") (ppI "x^2-1") .negInf .posInf
#guard cauchyIndex (ppI "5*x^4-1") (ppI "x^5-x")
        = cauchyIndexOnIntSRem (ppI "5*x^4-1") (ppI "x^5-x") .negInf .posInf
#guard cauchyIndex (ppI "x^3") (ppI "x^2-1")
        = cauchyIndexOnIntSRem (ppI "x^3") (ppI "x^2-1") .negInf .posInf

/-! ### Worked examples (signed subresultant Tarski query)

Over `AzInt` directly, cross-checked against the signed-remainder whole-line
Tarski query `tarskiQueryOnIntSRem _ _ (-∞) (+∞)`. `P = X² − 1` has roots `±1`. -/

-- `q = 0`: `TaQ(1, P) = #real roots = 2`; `TaQ(−3, P) = −2`.
#guard tarskiQuery (ppI "1") (ppI "x^2-1") = 2
#guard tarskiQuery (ppI "-3") (ppI "x^2-1") = -2
-- `q = 1`: `TaQ(X, P) = sign(1) + sign(−1) = 0`.
#guard tarskiQuery (ppI "x") (ppI "x^2-1") = 0
-- `q > 1`: `TaQ(X², P) = sign(1) + sign(1) = 2`.
#guard tarskiQuery (ppI "x^2") (ppI "x^2-1") = 2

-- Agreement with the signed-remainder whole-line Tarski query.
#guard tarskiQuery (ppI "x+2") (ppI "x^2-1")
        = tarskiQueryOnIntSRem (ppI "x+2") (ppI "x^2-1") .negInf .posInf
#guard tarskiQuery (ppI "x^2+1") (ppI "x^3-x")
        = tarskiQueryOnIntSRem (ppI "x^2+1") (ppI "x^3-x") .negInf .posInf
#guard tarskiQuery (ppI "x^3+2") (ppI "x^3-x")
        = tarskiQueryOnIntSRem (ppI "x^3+2") (ppI "x^3-x") .negInf .posInf

end Azurite.AzPolynomial
