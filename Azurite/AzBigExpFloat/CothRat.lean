/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.CothBracket

@[expose] public section

/-!
## The hyperbolic cotangent of a rational

`cothRatPrecRound q p mode` is `coth q = 1 / tanh q` for an `AzRat` `q`, correctly rounded to
precision `p` in `mode`, with the comparison against the exact value; `cothRat q p` rounds to
nearest.  `coth 0 = +∞`; tiny arguments by `cscTinyRat?` (`1/|q| < coth |q| ≤ 1/|q| + |q|`);
large arguments by `cothNearOne?` at `N = ⌊2|q|⌋` (the value is within `4 e^(−2|q|)` of `±1`);
otherwise a certified Ziv loop (`zivLoopCertified`, no fuel) on `cothRatApprox`
(`AzBigExpFloat/CothBracket.lean`), total because `tanh q`, hence `coth q`, is irrational for every
rational `q ≠ 0`.  The function is odd in `q`.  The specification `cothRatPrecRound_eq` is in
`Equiv/Coth.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `coth q` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless `q = 0`). -/
def cothRatLimPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if h0 : q.num = 0 then (infinity true, .eq)
  else if hp : p = 0 then (nan, .eq)
  else
    haveI : NeZero p := ⟨hp⟩
    match cscTinyRat? q p mode with
    | some r => r
    | none =>
    match cothNearOne? q.sign (tanhRatN q) p mode with
    | some r => r
    | none =>
      zivLoopCertified (cothRatApprox q) p mode (p + zivGuardBits)
        (cothRatApprox_isSome_exists p mode q h0 (p + zivGuardBits)
          (by unfold zivGuardBits; omega))

/-- `cothRatLimPrecRound` with `NaN` at a pole, where it gives `±∞` (Malachite's
`coth_rational_prec_round`). -/
def cothRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  infiniteToNaN (cothRatLimPrecRound q p mode)

/-- `coth q` rounded to nearest at precision `p`. -/
def cothRat (q : AzRat) (p : Nat) : AzBigExpFloat := (cothRatPrecRound q p .Nearest).1

end Azurite.AzBigExpFloat
