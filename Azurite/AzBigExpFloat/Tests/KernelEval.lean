/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.Acos
import Azurite.AzBigExpFloat.Agm
import Azurite.AzBigExpFloat.Div
import Azurite.AzBigExpFloat.Exp
import Azurite.AzBigExpFloat.SinCos
import Azurite.AzBigExpFloat.Equiv.Pi
import Azurite.AzBigExpFloat.Equiv.RatData

/-!
# Tests: the kernel evaluates the correctly rounded functions

Proofs that use AzBigExpFloat for numerics evaluate a function in the kernel (`decide +kernel`; no
axiom beyond the three standard ones).  That needs the Ziv loop to be structurally recursive:
`zivLoopCertified` and `zivLoopCertified₂` start with the fuel loops `zivLoopOpt`, `zivLoopOpt₂`
and only fall back to well-founded recursion beyond `zivDefaultFuel p` doublings.  One function
per kind of loop: `exp` and `acos` (certified), `sinCos` (the joint loop), `agm` (backed).  A
result is compared through `ratData` (`AzBigExpFloat/RatData.lean`), the sign, numerator and
denominator of its rational value: a structural equality test between computed floats would not
evaluate.

The last section is a complete example of a numerical proof: `3.141592653 < π < 3.141592654`
from two kernel evaluations of `piPrecRound`, its specification and the bridge lemmas of
`Equiv/RatData.lean`.
-/

open Azurite Azurite.AzBigExpFloat

private def c2 : AzBigExpFloat := ofAzNat (AzNat.ofNat 2)
private def c3 : AzBigExpFloat := ofAzNat (AzNat.ofNat 3)
private def half : AzBigExpFloat := (divPrecRound (ofAzNat (AzNat.ofNat 1)) c2 10 .Nearest).1

set_option maxRecDepth 100000 in
/-- `e² ≈ 4159668786720471 / 2^49`. -/
example : ratData (expPrecRound c2 53 .Nearest)
    = some (true, 4159668786720471, 562949953421312) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `acos(1/2) = π/3 ≈ 2358079250676147 / 2^51`. -/
example : ratData (acosPrecRound half 53 .Nearest)
    = some (true, 2358079250676147, 2251799813685248) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `cos 2 ≈ −7496634952020485 / 2^54`, from the joint loop. -/
example : ratData (sinCosPrecRound c2 53 .Nearest).2
    = some (false, 7496634952020485, 18014398509481984) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `AGM(2, 3) ≈ 5572484945247439 / 2^51`. -/
example : ratData (agmPrecRound c2 c3 53 .Nearest)
    = some (true, 5572484945247439, 2251799813685248) := by
  decide +kernel

/-! ### A numerical proof -/

set_option maxRecDepth 100000 in
/-- `⌊π⌋₄₀`, computed by the kernel. -/
theorem pi_floor_40 :
    ratData (piPrecRound 40 .Floor) = some (true, 863554413089, 274877906944) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `⌈π⌉₄₀`, computed by the kernel. -/
theorem pi_ceiling_40 :
    ratData (piPrecRound 40 .Ceiling) = some (true, 431777206545, 137438953472) := by
  decide +kernel

/-- `3.141592653 < π`. -/
example : (3.141592653 : ℝ) < Real.pi := by
  have h := ratData_floor_le (piPrecRound_eq_liftVal₀ 40 .Floor) pi_floor_40
  rw [ratDataVal_true] at h
  have hnum : (3.141592653 : ℝ) < (863554413089 : ℕ) / (274877906944 : ℕ) := by norm_num
  linarith

/-- `π < 3.141592654`. -/
example : Real.pi < (3.141592654 : ℝ) := by
  have h := le_ratData_ceiling (piPrecRound_eq_liftVal₀ 40 .Ceiling) pi_ceiling_40
  rw [ratDataVal_true] at h
  have hnum : ((431777206545 : ℕ) : ℝ) / (137438953472 : ℕ) < 3.141592654 := by norm_num
  linarith
