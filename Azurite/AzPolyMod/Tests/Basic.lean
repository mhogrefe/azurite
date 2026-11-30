/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolyMod.Basic

/-! Tests of `Azurite.AzPolyMod.Basic`. -/

section Tests

open Azurite Azurite.AzPolyMod Azurite.AzPolynomial

/-! ### Over `AzInt`, modulo `x² + 1` (so `x² ≡ -1`) -/

private def fI : AzPolynomial AzInt := (parseAzPolynomial (R := AzInt) "x^2+1").get!
private def pI (s : String) : AzPolyMod fI := ofPoly (parseAzPolynomial (R := AzInt) s).get!

-- Reduction of higher powers: `x² ≡ -1`, `x³ ≡ -x`.
#guard render (pI "x^2") == "-1"
#guard render (pI "x^3") == "-x"
-- A multiplication that genuinely wraps: `x · x = x² ≡ -1` (product degree ≥ deg f).
#guard render ((pI "x") * (pI "x")) == "-1"
-- `(x+2)(x+3) = x²+5x+6 ≡ 5x+5`.
#guard render ((pI "x+2") * (pI "x+3")) == "5*x+5"
-- Addition stays reduced: `(x+2)+(x+3) = 2x+5`.
#guard render ((pI "x+2") + (pI "x+3")) == "2*x+5"
-- Powers cycle: `x³ ≡ -x`, `x⁴ ≡ 1`.
#guard render ((pI "x") ^ 3) == "-x"
#guard render ((pI "x") ^ 4) == "1"

/-! ### Over `AzInt`, modulo `x³ - x - 1` (so `x³ ≡ x + 1`) -/

private def fC : AzPolynomial AzInt := (parseAzPolynomial (R := AzInt) "x^3-x-1").get!
private def qC (s : String) : AzPolyMod fC := ofPoly (parseAzPolynomial (R := AzInt) s).get!

#guard render (qC "x^3") == "x+1"
#guard render (qC "x^4") == "x^2+x"
-- Wrapping multiplication: `x² · x² = x⁴ ≡ x² + x`.
#guard render ((qC "x^2") * (qC "x^2")) == "x^2+x"
#guard render ((qC "x^2+1") + (qC "x^2+x")) == "2*x^2+x+1"

/-! ### Over `AzZMod 7` (prime field), modulo `x² + 1` (so `x² ≡ 6`) -/

private instance azPolyMod_fact_lt_7 : Fact (1 < (AzNat.ofNat 7).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private def f7 : AzPolynomial (AzZMod (AzNat.ofNat 7)) :=
  (parseAzPolynomial (R := AzZMod (AzNat.ofNat 7)) "x^2+1").get!
private def r7 (s : String) : AzPolyMod f7 :=
  ofPoly (parseAzPolynomial (R := AzZMod (AzNat.ofNat 7)) s).get!

-- `x² ≡ -1 ≡ 6 (mod 7)`; the wrapping product `x·x` reduces the same way.
#guard render (r7 "x^2") == "6"
#guard render ((r7 "x") * (r7 "x")) == "6"
#guard render (r7 "x^3") == "6*x"
-- Coefficients reduce mod 7 too: `(3x+4)+(5x+6) = 8x+10 ≡ x+3`.
#guard render ((r7 "3*x+4") + (r7 "5*x+6")) == "x+3"
-- `x⁴ = (x²)² ≡ (-1)² ≡ 1`.
#guard render ((r7 "x") ^ 4) == "1"

/-! #### Very large (`AzNat`) exponents — limb-level, `x^n` has period 4 (`x² ≡ -1`)

The exponents below are 40-to-48-digit numbers; `x ^ (N : AzNat)` reads `N`'s bits at the limb
level (never through `AzNat.toNat`), so these `#guard`s elaborate instantly.  Each `N`'s residue
mod `4` is pinned by its last two digits, giving a clean `1`/`x`/`6`/`6*x` (`x⁰`/`x¹`/`x²`/`x³`). -/

-- `…00` ⟹ `N ≡ 0 (mod 4)` ⟹ `x^N = 1`.
#guard render ((r7 "x") ^ (AzNat.parse "1234567890123456789012345678901234567800").get!) == "1"
-- `…13` ⟹ `N ≡ 1` ⟹ `x`.
#guard render ((r7 "x") ^ (AzNat.parse "1234567890123456789012345678901234567813").get!) == "x"
-- `…22` ⟹ `N ≡ 2` ⟹ `x² ≡ 6`.
#guard render ((r7 "x") ^ (AzNat.parse "1234567890123456789012345678901234567822").get!) == "6"
-- `…31` ⟹ `N ≡ 3` ⟹ `x³ ≡ 6x`.
#guard render ((r7 "x") ^ (AzNat.parse "1234567890123456789012345678901234567831").get!) == "6*x"
-- A `p^k`-style exponent: `3^100` (48 digits, `≡ (-1)^100 = 1 (mod 4)`) ⟹ `x`.
#guard render ((r7 "x") ^ ((AzNat.parse "3").get!.pow 100)) == "x"

/-! ### Over `AzZMod 8` (prime power, not a field), modulo `x² + 1` (so `x² ≡ 7`) -/

private instance azPolyMod_fact_lt_8 : Fact (1 < (AzNat.ofNat 8).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; omega⟩

private def f8 : AzPolynomial (AzZMod (AzNat.ofNat 8)) :=
  (parseAzPolynomial (R := AzZMod (AzNat.ofNat 8)) "x^2+1").get!
private def r8 (s : String) : AzPolyMod f8 :=
  ofPoly (parseAzPolynomial (R := AzZMod (AzNat.ofNat 8)) s).get!

-- `x² ≡ -1 ≡ 7 (mod 8)`; `x³ ≡ 7x`.
#guard render (r8 "x^2") == "7"
#guard render (r8 "x^3") == "7*x"
-- Wrapping product with coefficient reduction: `(x+1)² = x²+2x+1 ≡ 2x+8 ≡ 2x`.
#guard render ((r8 "x+1") * (r8 "x+1")) == "2*x"
-- `(3x)(3x) = 9x² ≡ x² ≡ 7 (mod 8)` (both degree and coefficient wrap).
#guard render ((r8 "3*x") * (r8 "3*x")) == "7"

/-! ### The fast powers against sliding-window powers with the plain product

`pow`/`powAzNat` compile to `powFast`/`powAzNatFast`, so the comparison is with
`slidingWindowPow`/`slidingWindowPowAzNat` over the plain `Mul` instance. -/

private def fBig : AzPolynomial (AzZMod (AzNat.ofNat 1000003)) :=
  AzPolynomial.monomial 20 1 + AzPolynomial.normalize ((Array.range 20).map fun i =>
    AzZMod.ofAzNat _ (AzNat.ofNat (i * i * 977 + 5)))
private def xBig : AzPolyMod fBig :=
  ofPoly (AzPolynomial.normalize ((Array.range 20).map fun i =>
    AzZMod.ofAzNat _ (AzNat.ofNat (i * 31337 + 7))))

#guard useInv fBig
#guard powAzNatFast xBig (AzNat.ofNat 1000003) =
  Azurite.slidingWindowPowAzNat xBig (AzNat.ofNat 1000003)
#guard powAzNatFast xBig ((AzNat.ofNat 3).pow 60) =
  Azurite.slidingWindowPowAzNat xBig ((AzNat.ofNat 3).pow 60)
#guard powFast xBig 12345 = Azurite.slidingWindowPow xBig 12345
#guard powFast xBig 0 = Azurite.slidingWindowPow xBig 0
#guard mulInv (AzPolynomial.invRev fBig) xBig xBig = xBig * xBig
-- a non-monic modulus takes the plain path
private def fNon : AzPolynomial (AzZMod (AzNat.ofNat 1000003)) :=
  AzPolynomial.monomial 20 2 + fBig
#guard !useInv fNon
#guard powAzNatFast (ofPoly (f := fNon) xBig.val) (AzNat.ofNat 999) =
  Azurite.slidingWindowPowAzNat (ofPoly (f := fNon) xBig.val) (AzNat.ofNat 999)

end Tests
