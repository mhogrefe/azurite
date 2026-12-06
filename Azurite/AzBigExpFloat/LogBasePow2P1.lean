/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.LogBasePow2Bracket
public import Azurite.AzBigExpFloat.LnP1
public import Azurite.AzRat.Construct

@[expose] public section

/-!
## `log_{2^k} (1 + x)`

`logBasePow2P1PrecRound x k p mode` is `log_{2^k} (1 + x) = log₂ (1 + x) / k` for an integer
`k ≠ 0` (possibly negative), correctly rounded to precision `p` in `mode`, with the comparison
against the exact value; `logBasePow2P1 x k` rounds to nearest.  The working precision starts
at `lnP1Start e p` as `lnP1` does.  If `1 + x = 2^j` (`onePlusPow2Exponent?`) the
result is the rational `j / k`, rounded once (`ofAzRatRound`); otherwise `log₂ (1 + x) / k` is
irrational and the certified Ziv loop runs on `logBasePow2P1Approx`, the `ln (1 + x)` bracket of
`lnP1` turned into a `log₂` bracket and divided by `|k|`.  Special values: `NaN` for `NaN`, `−∞`,
`x < −1` and `k = 0`; `0 ↦ 0` exactly; `+∞ ↦ ±∞` and `−1 ↦ ∓∞` by the sign of `k`.  The
specification `logBasePow2P1PrecRound_eq_liftVal` is in `Equiv/LogBasePow2P1.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- The finite case of `logBasePow2P1PrecRound` for `x > −1`: the exact branch or the Ziv
loop. -/
def logBasePow2P1Finite (A : AzBigExpFloat → AzInt → Nat → Roundable × Roundable)
    (hA : ∀ (p : Nat) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {xv : ℝ},
      x.toVal = some (xv : EReal) → -1 < xv → ∀ k : AzInt, k ≠ 0 →
      Irrational (Real.logb 2 (1 + xv) / k.toInt) → ∀ w₀ : Nat, 0 < w₀ →
      ∃ f : Nat, (roundingPossible (A x k (w₀ * 2 ^ f)).1 (A x k (w₀ * 2 ^ f)).2 p mode).isSome
        = true)
    (s : Bool) (e : AzInt) {q : ℕ} {m : AzNat} (hv : FiniteValid q m)
    (hgt : -1 < finiteVal s e m) (k : AzInt) (hk : k ≠ 0) (p : Nat) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match h : onePlusPow2Exponent? (finite s e q m hv) (lnP1Start e p) with
  | some j => ofAzRatRound (AzRat.ofAzInts j k) p mode
  | none =>
    match log2P1Pow2Fast? (finite s e q m hv) k p mode with
    | some r => r
    | none =>
    zivLoopCertified (A (finite s e q m hv) k) p mode
      (lnP1Start e p)
      (hA p mode (toVal_finite s e q m hv) hgt k hk
        (Irrational.div_intCast
          (irrational_logb_two_one_add_of_none (toVal_finite s e q m hv)
            (by have := lnP1Start_ge e p; omega) (by linarith) h)
          (toInt_ne_zero_of_ne_zero hk))
        _ (by have := lnP1Start_ge e p; omega))

/-- `log_{2^k} (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact
value (`(nan, .eq)` for `p = 0` or `k = 0`). -/
def logBasePow2P1PrecRoundCore (A : AzBigExpFloat → AzInt → Nat → Roundable × Roundable)
    (hA : ∀ (p : Nat) [NeZero p] (mode : RoundingMode) {x : AzBigExpFloat} {xv : ℝ},
      x.toVal = some (xv : EReal) → -1 < xv → ∀ k : AzInt, k ≠ 0 →
      Irrational (Real.logb 2 (1 + xv) / k.toInt) → ∀ w₀ : Nat, 0 < w₀ →
      ∃ f : Nat, (roundingPossible (A x k (w₀ * 2 ^ f)).1 (A x k (w₀ * 2 ^ f)).2 p mode).isSome
        = true)
    (x : AzBigExpFloat) (k : AzInt) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hk : k = 0 then (nan, .eq)
  else
    match x with
    | nan => (nan, .eq)
    | infinity s => if s then (infinity k.sign, .eq) else (nan, .eq)
    | zero => (zero, .eq)
    | finite true e q m hv =>
      if hp : p = 0 then (nan, .eq)
      else
        haveI : NeZero p := ⟨hp⟩
        logBasePow2P1Finite A hA true e hv (by linarith [finiteVal_true_pos e hv]) k hk p mode
    | finite false e q m hv =>
      if hneg : e.sign = true ∧ e.abs ≠ 0 then
        if eqIEEE (finite false e q m hv) (-one) then (infinity (!k.sign), .eq) else (nan, .eq)
      else if hp : p = 0 then (nan, .eq)
      else
        haveI : NeZero p := ⟨hp⟩
        logBasePow2P1Finite A hA false e hv (finiteVal_false_gt_neg_one e hv hneg) k hk p mode

/-- `log_{2^k} (1 + x)` rounded to precision `p` with `mode`, and the comparison with the exact
value (`(nan, .eq)` for `p = 0` or `k = 0`). -/
def logBasePow2P1PrecRound (x : AzBigExpFloat) (k : AzInt) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  logBasePow2P1PrecRoundCore logBasePow2P1Approx @logBasePow2P1Approx_isSome_exists x k p mode

/-- `log_{2^k} (1 + x)` rounded to nearest at the precision of `x`. -/
def logBasePow2P1 (x : AzBigExpFloat) (k : AzInt) : AzBigExpFloat :=
  (logBasePow2P1PrecRound x k (x.precision?.getD 1) .Nearest).1

/-- `logBasePow2P1PrecRound` with the constants `c`; the same result
(`logBasePow2P1PrecRoundWith_eq_logBasePow2P1PrecRound`). -/
def logBasePow2P1PrecRoundWith (c : LnConsts) (x : AzBigExpFloat) (k : AzInt) (p : Nat)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  logBasePow2P1PrecRoundCore (logBasePow2P1ApproxWith c)
    (@logBasePow2P1ApproxWith_isSome_exists c) x k p mode

/-- `log_{2^k} (1 + x)` rounded to nearest at the precision of `x`, with the constants `c`. -/
def logBasePow2P1With (c : LnConsts) (x : AzBigExpFloat) (k : AzInt) : AzBigExpFloat :=
  (logBasePow2P1PrecRoundWith c x k (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
