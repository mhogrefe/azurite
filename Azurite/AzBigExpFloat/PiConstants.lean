/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Pi
public import Azurite.AzBigExpFloat.Equiv.PiDiv3Bracket
public import Azurite.AzBigExpFloat.Equiv.OneDivPiBracket
public import Azurite.AzBigExpFloat.Equiv.SqrtPiBracket

@[expose] public section

/-!
## The constants `τ = 2π`, `π/2`, `π/3`, `π/4`, `π/6`, `π/8`, `1/π`, `2/π`, `√π`, `1/√π`,
`1/√τ`, `2/√π`

`τ`, `π/2`, `π/4` and `π/8` are exact shifts of the correctly rounded `π` (the float set is
scale-invariant, so the rounding and its comparison carry over: `roundVal_mul_two_zpow`).  `π/3`
is a certified Ziv loop (no fuel) over `piDiv3Approx`, and `π/6` is its exact shift; likewise
`1/π` over `oneDivPiApprox` and `2/π` its exact shift, `√π` over `sqrtPiApprox` (square roots
of the ends), `1/√π` over `oneDivSqrtPiApprox` and `1/√τ` over `oneDivSqrtTauApprox`
(reciprocal square roots of the ends, one `rsqrtPrecRound` each), and `2/√π` the exact shift
of `1/√π`.  All return `(nan, .eq)` at precision `0` (no float set to round into), like every
`…PrecRound`.  The specifications are in `Equiv/PiConstants.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `τ = 2π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def tauPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := piPrecRound p mode
  (r.1 <<< AzInt.ofInt 1, r.2)

/-- `τ = 2π` rounded to nearest at precision `p`. -/
def tau (p : Nat) : AzBigExpFloat := (tauPrecRound p .Nearest).1

/-- `π/2` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def piDiv2PrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := piPrecRound p mode
  (r.1 <<< AzInt.ofInt (-1), r.2)

/-- `π/2` rounded to nearest at precision `p`. -/
def piDiv2 (p : Nat) : AzBigExpFloat := (piDiv2PrecRound p .Nearest).1

/-- `π/4` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def piDiv4PrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := piPrecRound p mode
  (r.1 <<< AzInt.ofInt (-2), r.2)

/-- `π/4` rounded to nearest at precision `p`. -/
def piDiv4 (p : Nat) : AzBigExpFloat := (piDiv4PrecRound p .Nearest).1

/-- `π/8` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def piDiv8PrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := piPrecRound p mode
  (r.1 <<< AzInt.ofInt (-3), r.2)

/-- `π/8` rounded to nearest at precision `p`. -/
def piDiv8 (p : Nat) : AzBigExpFloat := (piDiv8PrecRound p .Nearest).1

/-- `π/3` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def piDiv3PrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified piDiv3Approx p mode (p + zivGuardBits)
      (piDiv3Approx_isSome_exists p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `π/3` rounded to nearest at precision `p`. -/
def piDiv3 (p : Nat) : AzBigExpFloat := (piDiv3PrecRound p .Nearest).1

/-- `π/6` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def piDiv6PrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := piDiv3PrecRound p mode
  (r.1 <<< AzInt.ofInt (-1), r.2)

/-- `π/6` rounded to nearest at precision `p`. -/
def piDiv6 (p : Nat) : AzBigExpFloat := (piDiv6PrecRound p .Nearest).1

/-- `1/π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def oneDivPiPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified oneDivPiApprox p mode (p + zivGuardBits)
      (oneDivPiApprox_isSome_exists p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `1/π` rounded to nearest at precision `p`. -/
def oneDivPi (p : Nat) : AzBigExpFloat := (oneDivPiPrecRound p .Nearest).1

/-- `2/π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def twoDivPiPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := oneDivPiPrecRound p mode
  (r.1 <<< AzInt.ofInt 1, r.2)

/-- `2/π` rounded to nearest at precision `p`. -/
def twoDivPi (p : Nat) : AzBigExpFloat := (twoDivPiPrecRound p .Nearest).1

/-- `√π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def sqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified sqrtPiApprox p mode (p + zivGuardBits)
      (sqrtPiApprox_isSome_exists p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `√π` rounded to nearest at precision `p`. -/
def sqrtPi (p : Nat) : AzBigExpFloat := (sqrtPiPrecRound p .Nearest).1

/-- `1/√π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def oneDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified oneDivSqrtPiApprox p mode (p + zivGuardBits)
      (oneDivSqrtPiApprox_isSome_exists p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `1/√π` rounded to nearest at precision `p`. -/
def oneDivSqrtPi (p : Nat) : AzBigExpFloat := (oneDivSqrtPiPrecRound p .Nearest).1

/-- `2/√π` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def twoDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let r := oneDivSqrtPiPrecRound p mode
  (r.1 <<< AzInt.ofInt 1, r.2)

/-- `2/√π` rounded to nearest at precision `p`. -/
def twoDivSqrtPi (p : Nat) : AzBigExpFloat := (twoDivSqrtPiPrecRound p .Nearest).1

/-- `1/√τ` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def oneDivSqrtTauPrecRound (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified oneDivSqrtTauApprox p mode (p + zivGuardBits)
      (oneDivSqrtTauApprox_isSome_exists p mode (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `1/√τ` rounded to nearest at precision `p`. -/
def oneDivSqrtTau (p : Nat) : AzBigExpFloat := (oneDivSqrtTauPrecRound p .Nearest).1

end Azurite.AzBigExpFloat
