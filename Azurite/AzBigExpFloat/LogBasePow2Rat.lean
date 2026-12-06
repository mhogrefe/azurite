/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.LogBasePow2Bracket
public import Azurite.AzRat.Construct
public import Azurite.AzRat.LogBase2
import all Init.Data.Nat.Power2.Basic

@[expose] public section

/-!
## The logarithm of a rational in a power-of-two base

`logBasePow2RatPrecRound q k p mode` is `log_{2^k} q = log₂ q / k` for a rational `q` and an
integer `k ≠ 0` (possibly negative), correctly rounded to precision `p` in `mode`, with the
comparison against the exact value.  A rational power of two `q = 2^j` (`AzRat.checkedLogBase2`)
has the rational logarithm `j / k`, rounded once (`ofAzRatRound`); every other positive rational
has an irrational `log₂ q / k`, computed by the certified Ziv loop from `logBasePow2RatApprox`.
Special values: `NaN` for `k = 0` and for `q < 0`; `log_{2^k} 0 = ∓∞` by the sign of `k`.
The specification `logBasePow2RatPrecRound_eq` is in `Equiv/LogBasePow2Rat.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `logBasePow2RatPrecRound` built on a bracket function `A` of `log_{2^k} q` with its Ziv
certificate `hA` (`logBasePow2RatApprox`, or `logBasePow2RatApproxWith c`). -/
def logBasePow2RatPrecRoundCore (A : AzRat → AzInt → Nat → Roundable × Roundable)
    (hA : ∀ (p : Nat) [NeZero p] (mode : RoundingMode) (q : AzRat), (0 : ℚ) < AzRat.toRat q →
      q.isPowerOfTwo = false → ∀ k : AzInt, k ≠ 0 → ∀ w₀ : Nat, 0 < w₀ →
      ∃ f : Nat, (roundingPossible (A q k (w₀ * 2 ^ f)).1 (A q k (w₀ * 2 ^ f)).2 p mode).isSome
        = true)
    (q : AzRat) (k : AzInt) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hk : k = 0 then (nan, .eq)
  else if h0 : q.num = 0 then (infinity (!k.sign), .eq)
  else if hs : q.sign = true then
    if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match h2 : q.checkedLogBase2 with
      | some j => ofAzRatRound (AzRat.ofAzInts j k) p mode
      | none =>
        zivLoopCertified (A q k) p mode (p + zivGuardBits)
          (hA p mode q (toRat_pos_of_sign q hs h0)
            (AzRat.isPowerOfTwo_eq_false_of_checkedLogBase2_eq_none q h2) k hk
            (p + zivGuardBits) (by unfold zivGuardBits; omega))
  else (nan, .eq)

/-- `log_{2^k} q` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` or `k = 0`). -/
def logBasePow2RatPrecRound (q : AzRat) (k : AzInt) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  logBasePow2RatPrecRoundCore logBasePow2RatApprox @logBasePow2RatApprox_isSome_exists q k p mode

/-- `log_{2^k} q` rounded to nearest at precision `p`. -/
def logBasePow2Rat (q : AzRat) (k : AzInt) (p : Nat) : AzBigExpFloat :=
  (logBasePow2RatPrecRound q k p .Nearest).1

/-- `logBasePow2RatPrecRound` with the constants `c`; the same result
(`logBasePow2RatPrecRoundWith_eq_logBasePow2RatPrecRound`). -/
def logBasePow2RatPrecRoundWith (c : LnConsts) (q : AzRat) (k : AzInt) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  logBasePow2RatPrecRoundCore (logBasePow2RatApproxWith c)
    (@logBasePow2RatApproxWith_isSome_exists c) q k p mode

/-- `log_{2^k} q` rounded to nearest at precision `p`, with the constants `c`. -/
def logBasePow2RatWith (c : LnConsts) (q : AzRat) (k : AzInt) (p : Nat) : AzBigExpFloat :=
  (logBasePow2RatPrecRoundWith c q k p .Nearest).1

end Azurite.AzBigExpFloat
