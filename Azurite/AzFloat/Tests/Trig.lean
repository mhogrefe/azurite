/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzFloat.Trig
import Azurite.AzFloat.Conversion

/-! Tests of the trigonometric functions on `AzFloat`: Malachite's signed zeros at `±0`, at the
exact zeros of the `π` and period variants, at the poles, and in `atan2`. -/

namespace Azurite.AzFloat

/-- Read a decimal at precision 20. -/
private def F (s : String) : AzFloat := (ofDecimalString s 20).get!

private def Q (n : Int) : AzRat := AzRat.ofAzInts (AzInt.ofInt n) 1

private def S (r : AzFloat × Ordering) : String := toString r.1

private def D (r : AzFloat × Ordering) : String × Ordering := (toString r.1, r.2)

private def nz : AzFloat := zero false

-- Odd functions at `±0`.
#guard S (sinPrecRound nz 10 .Nearest) == "-0.0"
#guard S (sinPrecRound 0 10 .Nearest) == "0.0"
#guard S (tanPrecRound nz 10 .Nearest) == "-0.0"
#guard S (asinPrecRound nz 10 .Nearest) == "-0.0"
#guard S (atanPrecRound nz 10 .Nearest) == "-0.0"
#guard S (atanPiPrecRound nz 10 .Nearest) == "-0.0"
#guard S (asinWithPeriodPrecRound nz 360 10 .Nearest) == "-0.0"
#guard S (cosPrecRound nz 10 .Nearest) == "1.0"
#guard S (secPrecRound nz 10 .Nearest) == "1.0"
#guard S (acosPrecRound (F "1") 10 .Nearest) == "0.0"
#guard (sinCosPrecRound nz 10 .Nearest).1.1.isNegZero
#guard S (sinCosPrecRound nz 10 .Nearest).2 == "1.0"

-- `csc(±0) = cot(±0) = ±∞`, `acot(±0) = ±π/2`, `acsc(±∞) = acot(±∞) = ±0`.
#guard S (cscPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (cscPrecRound 0 10 .Nearest) == "Infinity"
#guard S (cotPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (cotPiPrecRound nz 10 .Nearest) == "-Infinity"
#guard S (cscWithPeriodPrecRound nz 4 10 .Nearest) == "-Infinity"
#guard S (acscPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (acotPrecRound negInfinity 10 .Nearest) == "-0.0"
#guard S (acotPrecRound posInfinity 10 .Nearest) == "0.0"
#guard S (acotPrecRound nz 10 .Nearest) == "-1.57"
#guard S (acotPrecRound 0 10 .Nearest) == "1.57"
-- The reflection rounds `−π/2` in the requested direction.
#guard S (acotPrecRound nz 10 .Floor) == "-" ++ S (acotPrecRound 0 10 .Ceiling)
#guard (acotPrecRound nz 10 .Floor).2 == .lt
#guard (acotPrecRound nz 10 .Ceiling).2 == .gt
#guard S (acotWithPeriodPrecRound nz 4 10 .Nearest) == "-1.0"

-- `sin πx` at integers: a zero with the sign of `x`.
#guard S (sinPiPrecRound (F "2") 10 .Nearest) == "0.0"
#guard S (sinPiPrecRound (F "-2") 10 .Nearest) == "-0.0"
#guard S (sinPiPrecRound (F "-1") 10 .Nearest) == "-0.0"
#guard S (sinWithPeriodPrecRound (F "-2") 4 10 .Nearest) == "-0.0"
#guard S (sinPiRatPrecRound (Q (-1)) 10 .Nearest) == "-0.0"
#guard S (sinPiRatPrecRound (Q 0) 10 .Nearest) == "0.0"
#guard (sinCosPiPrecRound (F "-1") 10 .Nearest).1.1.isNegZero

-- `tan πx` at integers: the sign of `x` at even ones, the opposite at odd ones; poles signed.
#guard S (tanPiPrecRound (F "2") 10 .Nearest) == "0.0"
#guard S (tanPiPrecRound (F "1") 10 .Nearest) == "-0.0"
#guard S (tanPiPrecRound (F "-1") 10 .Nearest) == "0.0"
#guard S (tanPiPrecRound (F "-2") 10 .Nearest) == "-0.0"
#guard S (tanPiPrecRound (F "0.5") 10 .Nearest) == "Infinity"
#guard S (tanPiPrecRound (F "1.5") 10 .Nearest) == "-Infinity"
#guard S (tanWithPeriodPrecRound (F "2") 4 10 .Nearest) == "-0.0"
#guard S (tanWithPeriodPrecRound (F "4") 4 10 .Nearest) == "0.0"
#guard S (tanPiRatPrecRound (Q 1) 10 .Nearest) == "-0.0"
#guard S (tanRatWithPeriodPrecRound (Q 2) 4 10 .Nearest) == "-0.0"
-- A zero period gives a zero with the sign of `y`.
#guard S (atan2RatWithPeriodPrecRound (Q (-1)) (Q 0) 0 10 .Nearest) == "-0.0"
#guard S (atan2RatWithPeriodPrecRound (Q (-1)) (Q (-3)) 0 10 .Nearest) == "-0.0"
#guard S (atan2RatWithPeriodPrecRound (Q (-1)) (AzRat.ofAzInts (AzInt.ofInt 3) (AzInt.ofInt 4))
    0 10 .Nearest) == "-0.0"
#guard S (atan2RatWithPeriodPrecRound (Q (-1)) (Q 1) 0 10 .Nearest) == "-0.0"
#guard S (atan2RatWithPeriodPrecRound (Q 1) (Q (-2)) 0 10 .Nearest) == "0.0"
#guard S (atan2RatWithPeriodPrecRound (Q 1) (Q 0) 0 10 .Nearest) == "0.0"
#guard S (atan2RatWithPeriodPrecRound (Q 0) (Q (-1)) 0 10 .Nearest) == "0.0"

-- `cos πx` at half-integers is `+0`; `cot πx` there has the sign of the sine.
#guard S (cosPiPrecRound (F "0.5") 10 .Nearest) == "0.0"
#guard S (cosPiPrecRound (F "-0.5") 10 .Nearest) == "0.0"
#guard S (cotPiPrecRound (F "0.5") 10 .Nearest) == "0.0"
#guard S (cotPiPrecRound (F "1.5") 10 .Nearest) == "-0.0"
#guard S (cotPiPrecRound (F "-0.5") 10 .Nearest) == "-0.0"
#guard S (cotWithPeriodPrecRound (F "1") 4 10 .Nearest) == "0.0"
#guard S (cotWithPeriodPrecRound (F "3") 4 10 .Nearest) == "-0.0"
#guard S (cotRatWithPeriodPrecRound (Q 3) 4 10 .Nearest) == "-0.0"
#guard S (cotPiRatPrecRound (AzRat.ofAzInts (AzInt.ofInt 3) 2) 10 .Nearest) == "-0.0"
-- Poles of `cot`, `csc`, `sec`.
#guard S (cotPiPrecRound (F "1") 10 .Nearest) == "-Infinity"
#guard S (cotPiPrecRound (F "2") 10 .Nearest) == "Infinity"
#guard S (cscPiPrecRound (F "-1") 10 .Nearest) == "-Infinity"
#guard S (secPiPrecRound (F "0.5") 10 .Nearest) == "Infinity"

-- `atan2` with signed zeros.
#guard S (atan2PrecRound 0 0 10 .Nearest) == "0.0"
#guard S (atan2PrecRound nz 0 10 .Nearest) == "-0.0"
#guard S (atan2PrecRound 0 nz 10 .Nearest) == "3.14"
#guard S (atan2PrecRound nz nz 10 .Nearest) == "-3.14"
#guard S (atan2PrecRound nz (F "-1") 10 .Nearest) == "-3.14"
#guard S (atan2PrecRound nz (F "1") 10 .Nearest) == "-0.0"
#guard S (atan2PrecRound (F "1") nz 10 .Nearest) == "1.57"
#guard S (atan2PrecRound (F "-1") 0 10 .Nearest) == "-1.57"
#guard S (atan2PrecRound (F "-1") posInfinity 10 .Nearest) == "-0.0"
#guard S (atan2PrecRound (F "1") negInfinity 10 .Nearest) == "3.14"
#guard S (atan2PrecRound nz nz 10 .Floor) == "-" ++ S (atan2PrecRound 0 nz 10 .Ceiling)
#guard S (atan2PiPrecRound nz nz 10 .Nearest) == "-1.0"
#guard S (atan2PiPrecRound 0 nz 10 .Nearest) == "1.0"
#guard S (atan2WithPeriodPrecRound nz nz 360 10 .Nearest) == "-1.8e2"
#guard S (atan2WithPeriodPrecRound (F "-1") (F "0.75") 0 10 .Nearest) == "-0.0"
#guard S (atan2WithPeriodPrecRound (F "1") (F "-2") 0 10 .Nearest) == "0.0"
#guard S (atan2RatPrecRound (Q 0) (Q (-1)) 10 .Nearest) == "3.14"

-- Values.
#guard D (sinPrecRound (F "1") 10 .Nearest) == ("0.842", .gt) -- 431/512
#guard D (cosPiPrecRound (F "0.25") 10 .Nearest) == ("0.707", .lt)
#guard D (atanPrecRound (F "1") 10 .Nearest) == ("0.785", .lt)

end Azurite.AzFloat
