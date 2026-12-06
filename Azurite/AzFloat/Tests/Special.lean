/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Special
import Azurite.AzFloat.Conversion

/-! Tests of the special functions on `AzFloat`: values and the signs of zeros and poles. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

private def Q (n : Int) : AzRat := AzRat.ofAzInts (AzInt.ofInt n) 1

private def S (r : AzFloat × Ordering) : String := toString r.1

private def nz : AzFloat := zero false

-- The AGM of a zero and a negative number is `+0` (MPFR's rule).
#guard S (agmPrecRound nz (F "-3") 10 .Nearest) == "0.0"
#guard S (agmPrecRound (F "-3") 0 10 .Nearest) == "0.0"
#guard S (agmRatPrecRound 0 (Q (-3)) 10 .Nearest) == "0.0"
#guard S (agmFloatRatPrecRound nz (Q (-3)) 10 .Nearest) == "0.0"
#guard S (agmFloatRatPrecRound (F "-3") 0 10 .Nearest) == "0.0"
#guard S (agmPrecRound nz posInfinity 10 .Nearest) == "NaN"

-- `Γ` and its relatives at signed zeros (Malachite's special cases).
#guard S (gammaPrecRound 0 10 .Nearest) == "Infinity"
#guard S (gammaPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (gammaRatPrecRound (Q 0) 10 .Nearest) == "Infinity"
#guard S (gammaRatPrecRound (Q (-2)) 10 .Nearest) == "NaN"
#guard S (reciprocalGammaPrecRound nz 10 .Nearest) == "-0.0"
#guard S (reciprocalGammaPrecRound 0 10 .Nearest) == "0.0"
#guard S (reciprocalGammaPrecRound (F "-3") 10 .Nearest) == "0.0"
#guard S (lnGammaPrecRound nz 10 .Nearest) == "Infinity"
#guard S (lnAbsGammaPrecRound nz 10 .Nearest).1 == "Infinity"
#guard (lnAbsGammaPrecRound nz 10 .Nearest).2 == false
#guard (lnAbsGammaPrecRound 0 10 .Nearest).2 == true
#guard S (lnGammaPrecRound (F "2") 10 .Floor) == "0.0"

-- `ψ(±0) = ∓∞`; `ψ⁽ⁿ⁾(±0)` is `+∞` for odd `n` and `∓∞` for even `n`.
#guard S (digammaPrecRound 0 10 .Nearest) == "-Infinity"
#guard S (digammaPrecRound nz 10 .Nearest) == "Infinity"
#guard S (trigammaPrecRound nz 10 .Nearest) == "Infinity"
#guard S (polygammaPrecRound 2 nz 10 .Nearest) == "Infinity"
#guard S (polygammaPrecRound 2 0 10 .Nearest) == "-Infinity"

-- Values.
#guard S (gammaPrecRound (F "5") 10 .Nearest) == "24.0"
#guard S (gammaRatPrecRound (Q 6) 10 .Nearest) == "1.2e2"
#guard S (factorialPrecRound (AzNat.ofNat 10) 30 .Nearest) == "3.6288e6"
#guard S (betaPrecRound (F "2") (F "3") 10 .Nearest) == "0.0834" -- 683/8192
#guard S (pochhammerPrecRound (F "3") 2 10 .Nearest) == "12.0"
#guard S (fallingFactorialPrecRound (F "5") 3 10 .Nearest) == "6.0e1"

-- Zeros of the Pochhammer symbols, Barnes `G` and Lambert `W₀` at `±0`.
#guard S (pochhammerPrecRound nz 3 10 .Nearest) == "-0.0"
#guard S (fallingFactorialPrecRound nz 2 10 .Nearest) == "0.0"
#guard S (fallingFactorialPrecRound nz 3 10 .Nearest) == "-0.0"
#guard S (fallingFactorialPrecRound (F "2") 3 10 .Nearest) == "0.0"
#guard S (barnesGPrecRound nz 10 .Nearest) == "-0.0"
#guard S (lambertW0PrecRound nz 10 .Nearest) == "-0.0"
#guard S (lambertW0PrecRound 0 10 .Nearest) == "0.0"
#guard S (lambertWm1PrecRound nz 10 .Nearest) == "-Infinity"
#guard S (treeT0PrecRound nz 10 .Nearest) == "-0.0"
#guard S (treeTm1PrecRound nz 10 .Nearest) == "Infinity"
#guard S (wrightOmegaPrecRound negInfinity 10 .Nearest) == "0.0"

-- Overflow: `Γ(2^30)` is far beyond the exponent range.
#guard S (gammaPrecRound (F "1073741824") 10 .Nearest) == "Infinity"
#guard (gammaPrecRound (F "1073741824") 10 .Floor).2 == .lt


private def half : AzRat := AzRat.ofAzInts 1 2

-- Poles `≈ 1/a` at a zero argument: `±∞` by the sign of the zero, `NaN` for zeros of
-- opposite signs; `B(a, 1) = 1/a`.
#guard S (betaPrecRound nz (F "1") 10 .Nearest) == "-Infinity"
#guard S (betaPrecRound (F "1") nz 10 .Nearest) == "-Infinity"
#guard S (betaPrecRound 0 (F "2.5") 10 .Nearest) == "Infinity"
#guard S (betaPrecRound nz (F "-0.5") 10 .Nearest) == "-Infinity"
#guard S (betaPrecRound nz nz 10 .Nearest) == "-Infinity"
#guard S (betaPrecRound 0 0 10 .Nearest) == "Infinity"
#guard S (betaPrecRound 0 nz 10 .Nearest) == "NaN"
#guard S (betaPrecRound nz (F "-2") 10 .Nearest) == "NaN"
#guard S (betaFloatRatPrecRound nz (Q 1) 10 .Nearest) == "-Infinity"
#guard S (betaFloatRatPrecRound nz (Q 0) 10 .Nearest) == "NaN"
#guard S (betaFloatRatPrecRound 0 (Q 0) 10 .Nearest) == "Infinity"
#guard S (betaRatPrecRound (Q 0) (Q 1) 10 .Nearest) == "Infinity"
#guard S (qBetaPrecRound (F "0.5") nz (F "1") 10 .Nearest) == "-Infinity"
#guard S (qBetaPrecRound (F "1") nz (F "1") 10 .Nearest) == "-Infinity"
#guard S (qBetaRatFloatFloatPrecRound half (F "1") nz 10 .Nearest) == "-Infinity"
#guard S (qBetaRatPrecRound half (Q 0) (Q 1) 10 .Nearest) == "Infinity"
-- `ln |B|` keeps `+∞` and takes the sign of the zero; `ln B(−0, b) = +∞` as `ln Γ(−0)`.
#guard (lnAbsBetaPrecRound nz (F "1") 10 .Nearest).2 == false
#guard S (lnAbsBetaPrecRound nz (F "1") 10 .Nearest).1 == "Infinity"
#guard (lnAbsBetaPrecRound 0 (F "1") 10 .Nearest).2 == true
#guard S (lnAbsBetaPrecRound 0 nz 10 .Nearest).1 == "NaN"
#guard (lnAbsBetaFloatRatPrecRound nz (Q 1) 10 .Nearest).2 == false
#guard S (lnBetaPrecRound nz (F "1") 10 .Nearest) == "Infinity"
#guard S (lnBetaPrecRound 0 nz 10 .Nearest) == "NaN"
#guard (lnAbsQBetaPrecRound (F "0.5") nz (F "1") 10 .Nearest).2 == false
-- `Γ_q(±0) = ±∞` in every valid base, `Γ(±0)` at the base `1`.
#guard S (qGammaPrecRound (F "0.5") nz 10 .Nearest) == "-Infinity"
#guard S (qGammaPrecRound (F "0.5") 0 10 .Nearest) == "Infinity"
#guard S (qGammaPrecRound (F "1") nz 10 .Nearest) == "-Infinity"
#guard S (qGammaPrecRound (F "-1") nz 10 .Nearest) == "NaN"
#guard S (qGammaRatFloatPrecRound half nz 10 .Nearest) == "-Infinity"
#guard S (qGammaFloatRatPrecRound (F "0.5") (Q 0) 10 .Nearest) == "Infinity"
#guard S (qGammaRatPrecRound (Q 1) (Q 0) 10 .Nearest) == "Infinity"
#guard (lnAbsQGammaPrecRound (F "0.5") nz 10 .Nearest).2 == false
#guard (lnAbsQGammaRatFloatPrecRound half nz 10 .Nearest).2 == false
-- `(±0)_y = ±0 · sign Γ(y)`; `G(−0) = −0`, so `ln |G|` there has the sign `false`.
#guard S (genPochhammerPrecRound nz (F "1") 10 .Nearest) == "-0.0"
#guard S (genPochhammerPrecRound nz (F "0.5") 10 .Nearest) == "-0.0"
#guard S (genPochhammerPrecRound 0 (F "-0.5") 10 .Nearest) == "-0.0"
#guard S (genPochhammerPrecRound nz (F "-0.5") 10 .Nearest) == "0.0"
#guard (lnAbsBarnesGPrecRound nz 10 .Nearest).2 == false
#guard (lnAbsBarnesGPrecRound 0 10 .Nearest).2 == true
-- Rational `0` is `+0`.
#guard S (digammaRatPrecRound (Q 0) 10 .Nearest) == "-Infinity"
#guard S (polygammaRatPrecRound 2 (Q 0) 10 .Nearest) == "-Infinity"

end Azurite.AzFloat
