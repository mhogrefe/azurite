/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.DivModByMonic

/-! Tests of `Azurite.AzPolynomial.DivModByMonic`. -/

section Tests

open Azurite Azurite.AzPolynomial

/-- Divide `P` by monic `f` and render `(quotient, remainder)` as strings. -/
private def divModStr (P f : String) : String × String :=
  let p := (parseAzPolynomial (R := AzInt) P).get!
  let g := (parseAzPolynomial (R := AzInt) f).get!
  let (q, r) := divModByMonic p g
  (toChars q, toChars r)

-- (x^2 + 2x + 1) / (x + 1) = (x + 1, 0)
#guard divModStr "x^2+2*x+1" "x+1" == ("x+1", "0")
-- (x^2 + 1) / (x + 1) = (x - 1, 2)
#guard divModStr "x^2+1" "x+1" == ("x-1", "2")
-- (x^3 - 2x + 1) / (x^2 + 1) = (x, -3x + 1)
#guard divModStr "x^3-2*x+1" "x^2+1" == ("x", "-3*x+1")
-- (x^3) / (x^2 - x - 1) = (x + 1, 2x + 1)   [Fibonacci-style monic]
#guard divModStr "x^3" "x^3-x-1" == ("1", "x+1")
-- deg P < deg f: (x + 1) / (x^2 + 1) = (0, x + 1)
#guard divModStr "x+1" "x^2+1" == ("0", "x+1")
-- P = 0
#guard divModStr "0" "x^2+1" == ("0", "0")

-- Reconstruction  P = q * f + r  (integer coefficients, monic divisor).
private def reconstructs (P f : String) : Bool :=
  let p := (parseAzPolynomial (R := AzInt) P).get!
  let g := (parseAzPolynomial (R := AzInt) f).get!
  let (q, r) := divModByMonic p g
  toChars (q * g + r) == toChars p

#guard reconstructs "x^4+3*x^2+7" "x^2+1"
#guard reconstructs "5*x^5-4*x^3+2*x-9" "x^3-x-1"
#guard reconstructs "x^2+2*x+1" "x+1"
#guard reconstructs "7" "x^2+1"

-- The in-place remainder against the second component of `divModByMonic` (which the compiler
-- does not replace), for monic, non-monic and zero divisors.
private def fastAgrees (P f : String) : Bool :=
  let p := (parseAzPolynomial (R := AzInt) P).get!
  let g := (parseAzPolynomial (R := AzInt) f).get!
  modByMonicFast p g == (divModByMonic p g).2

#guard fastAgrees "x^4+3*x^2+7" "x^2+1"
#guard fastAgrees "5*x^5-4*x^3+2*x-9" "x^3-x-1"
#guard fastAgrees "x^9-x^8+5*x^3-2" "x^4+7*x^3-x+3"
#guard fastAgrees "x^2+2*x+1" "x+1"
#guard fastAgrees "7" "x^2+1"
#guard fastAgrees "0" "x^2+1"
#guard fastAgrees "x^5+x+1" "1"
#guard fastAgrees "x^5+x+1" "2*x^2+1"
#guard fastAgrees "4*x^5+x+1" "2*x^2-x"
#guard fastAgrees "x^5+x+1" "3"
#guard fastAgrees "x^5+x+1" "0"

end Tests
