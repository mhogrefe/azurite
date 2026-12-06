/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.CoshBracket

@[expose] public section

/-!
## The hyperbolic cosine

`coshPrecRound x p mode` is `cosh x = (e^x + e^(−x))/2` correctly rounded to precision `p` in
`mode`, with the comparison against the exact value; `cosh x` rounds to nearest at the
precision of `x`.

A certified Ziv loop (`zivLoopCertified`, no fuel) on `coshApprox`
(`AzBigExpFloat/CoshBracket.lean`): `cosh x = (E + 1/E)/2` with `E = exp |x|`.  The loop terminates
because `cosh q` is irrational for every rational `q ≠ 0` (`irrational_cosh_rat`, from the
transcendence of `e^q`).

**Extreme arguments.**  A tiny `x` (`|x| < 2^e`, `2e − 1 ≤ −(p + 72)`) gives a value in
`(1, 1 + 2^(2e)]`, rounded by one test (`expNearOne?`) at no cost; the Ziv loop would need
about `2|e|` bits to separate the value from `1`.  A huge `x` costs what `exp x` costs.

Special values: `cosh NaN = NaN`, `cosh (±∞) = +∞`, `cosh 0 = 1` exactly.  The function is
even.
-/

namespace Azurite.AzBigExpFloat

/-- `cosh x` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` and a finite `x`). -/
def coshPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity _ => (infinity true, .eq)
  | zero => if p = 0 then (nan, .eq) else setPrecRound one p mode
  | finite s e q m hv =>
    if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      match expNearOne? true (coshTinyExp e) p mode with
      | some r => r
      | none =>
      zivLoopCertified (coshApprox (finite s e q m hv) e) p mode (p + zivGuardBits)
        (coshApprox_isSome_exists p mode (toVal_finite s e q m hv) (finiteVal_ne_zero s e hv)
          (abs_finiteVal_bounds s e hv).2 (p + zivGuardBits) (by unfold zivGuardBits; omega))

/-- `cosh x` rounded to nearest at the precision of `x`. -/
def cosh (x : AzBigExpFloat) : AzBigExpFloat := (coshPrecRound x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
