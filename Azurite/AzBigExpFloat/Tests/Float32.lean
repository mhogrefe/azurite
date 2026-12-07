/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.AddMulRat
import Azurite.AzBigExpFloat.MulAddMul
import Azurite.AzBigExpFloat.MulAddMulRat
import Azurite.AzBigExpFloat.Sum
import Azurite.AzBigExpFloat.Product
import Azurite.AzBigExpFloat.Sqrt
import Azurite.AzBigExpFloat.Shift
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for the `Float32` (binary32) conversions and correctly rounded functions

Expected bit patterns of the fused operations were computed exactly with rational arithmetic;
the others are checked against Lean's own `Float32` arithmetic.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
private def F (s : String) (p : Nat) : AzBigExpFloat := ofAzRat (Q s) p
private def inf : Float32 := 1.0 / 0.0
private def maxF : Float32 := Float32.ofBits 0x7F7FFFFF
private def minSub : Float32 := Float32.ofBits 1
private def eps : Float32 := toFloat32 (one >>> 23)
private def B (f : Float32) : UInt32 := f.toBits
/-- `true` for `−0` (and for negative values). -/
private def isNeg (f : Float32) : Bool := 1.0 / f < 0.0

/-! ## `ofFloat32` is exact -/

#guard toString (ofFloat32 2.5) == "2.5"
#guard toString (ofFloat32 0.1) == "0.1"
#guard ofFloat32 0.1 == F "13421773/134217728" 24
#guard toString (ofFloat32 (-3.0)) == "-3.0"
#guard toString (ofFloat32 (-0.0)) == "0.0"
#guard ofFloat32 inf == infinity true
#guard ofFloat32 (-inf) == infinity false
#guard (ofFloat32 (0.0 / 0.0)).isNaN
#guard toString (ofFloat32 maxF) == "3.4028235e38"
#guard toString (ofFloat32 minSub) == "1.4012985e-45"
#guard ofFloat32 (Float32.ofBits 0x007FFFFF) == setPrec ((F "8388607" 23) >>> 149) 24

/-! ## `toFloat32` -/

#guard B (toFloat32 (F "1/3" 24)) == B (1.0 / 3.0)
#guard B (toFloat32 (F "1/3" 100)) == B (1.0 / 3.0)
-- unlike binary64, the binary32 nearest value of `1/3` is above it
#guard B (toFloat32 (F "1/3" 100) .Ceiling) == B (1.0 / 3.0)
#guard B (toFloat32 (F "1/3" 100) .Floor) == B (1.0 / 3.0) - 1
#guard B (toFloat32 (F "-5/2" 3)) == B (-2.5)
#guard B (toFloat32 zero) == 0
#guard B (toFloat32 (infinity false)) == B (-inf)
#guard (toFloat32 nan).isNaN
#guard B (toFloat32 (sqrt (F "2" 200))) == B (Float32.sqrt 2.0)
-- overflow
#guard B (toFloat32 (one <<< 200)) == B inf
#guard B (toFloat32 (one <<< 200) .Down) == B maxF
#guard B (toFloat32 (-(one <<< 200)) .Ceiling) == B (-maxF)
#guard B (toFloat32 (-(one <<< 200)) .Floor) == B (-inf)
#guard B (toFloat32 (ofFloat32 maxF + setPrec (one <<< 103) 24)) == B inf  -- tie, to even (∞)
#guard B (toFloat32 (ofFloat32 maxF + setPrec (one <<< 102) 24)) == B maxF
-- subnormals
#guard B (toFloat32 (one >>> 149)) == 1
#guard B (toFloat32 (one >>> 150)) == 0                          -- tie to even: 0
#guard B (toFloat32 (one >>> 150) .Up) == 1
#guard B (toFloat32 ((F "3" 2) >>> 151)) == 1                    -- 0.75 ulp → 1 ulp
#guard B (toFloat32 ((F "3" 2) >>> 150)) == 2                    -- 1.5 ulp → 2 ulp (even)
#guard B (toFloat32 ((F "5" 3) >>> 150)) == 2                    -- 2.5 ulp → 2 ulp (even)
#guard B (toFloat32 (one >>> 126)) == 0x00800000                 -- least normal
#guard B (toFloat32 (one >>> 127)) == 0x00400000                 -- subnormal 2^-127

/-! ## Round trips -/

#guard [F "1/3" 24, F "1/10" 24, setPrec (one <<< 100) 24, setPrec (one >>> 149) 24,
  ofFloat32 maxF].all fun x => ofFloat32 (toFloat32 x) == x
#guard ([2.5, 0.1, -1e30, maxF, minSub, inf] : List Float32).all fun f =>
  B (toFloat32 (ofFloat32 f)) == B f
-- every bit pattern with a 7-bit exponent field and a few mantissas
#guard (List.range 256).all fun e => [0, 1, 0x2AAAAA, 0x7FFFFF].all fun m =>
  let f := Float32.ofBits (UInt32.ofNat (e * 2 ^ 23 + m))
  f.isNaN || B (toFloat32 (ofFloat32 f)) == B f

/-! ## Sums and products -/

#guard B (sumFloat32 []) == 0
#guard B (sumFloat32 [1.0, 2.0, 3.0]) == B 6.0
#guard B (sumFloat32 [0.1, 0.2]) == B (0.1 + 0.2)
#guard B (sumFloat32 [1.0e7, 1.0, 1.0]) == B (1.0e7 + 2.0)
#guard B (sumFloat32 [1.0e30, 1.0, -1.0e30]) == B 1.0
#guard B (sumFloat32 [1.0, 1.0e-20, -1.0]) == B 1.0e-20
-- one rounding: `1 + 2^-24 + 2^-30` is above the tie
#guard B (sumFloat32 [1.0, toFloat32 (one >>> 24), toFloat32 (one >>> 30)]) == 0x3F800001
#guard B (sumFloat32 [1.0, toFloat32 (one >>> 24)]) == B 1.0
#guard (sumFloat32 [1.0, 0.0 / 0.0]).isNaN
#guard (sumFloat32 [inf, -inf]).isNaN
#guard B (sumFloat32 [-inf, 1.0, -inf]) == B (-inf)
#guard B (sumFloat32 [maxF, maxF]) == B inf
#guard B (sumFloat32 [maxF, maxF, -maxF]) == B maxF
#guard B (sumFloat32 [minSub, minSub, minSub]) == 3
#guard B (productFloat32 [0.1, 0.3]) == B (0.1 * 0.3)
#guard B (productFloat32 []) == B 1.0
#guard B (productFloat32 [2.0, 3.0, 0.5]) == B 3.0
#guard B (productFloat32 [maxF, 2.0, 0.5]) == B maxF               -- exact product, one rounding
#guard B (productFloat32 [minSub, 0.5]) == 0                       -- tie to even: +0
#guard B (productFloat32 [minSub, 0.75]) == 1
#guard (productFloat32 [0.0, inf]).isNaN

/-! ## Fused operations -/

#guard B (addMulFloat32 1.0 2.0 3.0) == B 7.0
#guard B (subMulFloat32 1.0 2.0 3.0) == B (-5.0)
#guard B (addMulFloat32 0.1 0.2 0.3) == 1042536203
#guard B (subMulFloat32 0.1 0.2 0.3) == 1025758986
-- `−(1 + 2ε) + (1 + ε)² = ε² = 2^-46` exactly, with `ε = 2^-23`
#guard B (addMulFloat32 (-(1.0 + 2.0 * eps)) (1.0 + eps) (1.0 + eps)) == 679477248
#guard (addMulFloat32 1.0 0.0 inf).isNaN
#guard B (addMulFloat32 10.0 1.0e30 1.0e30) == B inf
#guard B (addMulFloat32 (-3.0) 1.0 3.0) == 0                       -- exact zero is +0.0
#guard B (mulAddMulFloat32 0.1 0.2 0.3 0.7) == 1047233823
#guard B (mulSubMulFloat32 0.1 0.2 0.3 0.7) == 3192033116
#guard B (addMulRatFloat32 0.1 0.2 (Q "1/3")) == 1042983595
#guard B (subMulRatFloat32 0.1 0.2 (Q "1/3")) == 1023969417
#guard B (mulAddMulRatFloat32 0.1 0.2 0.3 (Q "1/3")) == 1039516304
#guard B (mulSubMulRatFloat32 0.1 0.2 0.3 (Q "1/3")) == 3181631243

/-! ## Signs of exact zeros (Malachite's zero-sign rules) -/

#guard isNeg (sumFloat32 [-0.0, -0.0])
#guard !isNeg (sumFloat32 [-0.0, 0.0])
#guard !isNeg (sumFloat32 [1.0, -1.0])
#guard isNeg (productFloat32 [-0.0, 1.0])
#guard !isNeg (productFloat32 [-0.0, -1.0])
#guard isNeg (productFloat32 [-minSub, minSub])                    -- underflow keeps the sign
#guard isNeg (addMulFloat32 (-0.0) (-0.0) 1.0)
#guard !isNeg (addMulFloat32 (-0.0) 0.0 1.0)
#guard isNeg (subMulFloat32 (-0.0) 0.0 1.0)
#guard isNeg (addMulRatFloat32 (-0.0) (-1.0) (Q "0"))
#guard !isNeg (addMulRatFloat32 (-0.0) 1.0 (Q "0"))
#guard isNeg (subMulRatFloat32 (-0.0) 1.0 (Q "0"))
#guard isNeg (mulAddMulFloat32 (-0.0) 1.0 0.0 (-1.0))
#guard !isNeg (mulAddMulFloat32 (-0.0) 1.0 0.0 1.0)
#guard isNeg (mulSubMulFloat32 (-0.0) 1.0 0.0 1.0)
#guard isNeg (mulAddMulRatFloat32 (-0.0) 1.0 (-0.0) (Q "2"))
#guard isNeg (mulSubMulRatFloat32 (-0.0) 1.0 0.0 (Q "2"))
