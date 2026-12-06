/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.AcotBracket
public import Azurite.AzBigExpFloat.PiConstants

@[expose] public section

/-!
## The arccotangent

`acotPrecRound x p mode` is `arccot x = arctan (1/x)` — the **odd** arccotangent, with range
`(−π/2, π/2]` and a jump from `−π/2` to `π/2` at zero; not the continuous branch
`π/2 − arctan x` with range `(0, π)` — correctly rounded to precision `p` in `mode`, with the
comparison against the exact value; `acot x` rounds to nearest at the precision of `x`.

A certified Ziv loop (`zivLoopCertified`, no fuel) on `acotApprox` (`AzBigExpFloat/AcotBracket.lean`).
The loop terminates because `arctan q` is irrational for every rational `q ≠ 0`.

**Oddness.**  The loop always runs on `−arccot |x|`; for `x > 0` the mode is negated and the
result is negated, so `acotPrecRound (−x) p mode` is the negation of
`acotPrecRound x p (−mode)`.

**Extreme arguments.**  For a huge `x` the result is `≈ 1/x`, enclosed with relative accuracy
by two divisions, at a cost that does not grow with the exponent.  When `x` is a power of two
the value `1/x − 1/(3x³) + …` is exponentially close to the float `1/x`, from below; that float
is the exact upper end of the enclosure of `arccot |x|`, hence the exact lower end of the
negated one — this is why the loop runs on the negated absolute value.  A tiny `x` gives a
value next to the irrational `±π/2` and costs no more than any other.

Special values: `acot NaN = NaN`; `acot (±∞) = 0` (there is no negative zero);
`acot 0 = π/2`, correctly rounded (the value approached from the right: there is one zero only);
`acot (±1) = ±π/4` comes out of the general path.
-/

namespace Azurite.AzBigExpFloat

/-- `arccot x` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0` unless `x = ±∞`). -/
def acotPrecRound (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match x with
  | nan => (nan, .eq)
  | infinity _ => (zero, .eq)
  | zero => piDiv2PrecRound p mode
  | finite s e q m hv =>
    if hp : p = 0 then (nan, .eq)
    else
      haveI : NeZero p := ⟨hp⟩
      let r := zivLoopCertified (acotApprox (finite s e q m hv) e) p
        (if s then -mode else mode) (p + zivGuardBits)
        (acotApprox_isSome_exists p _ (toVal_finite s e q m hv) (finiteVal_ne_zero s e hv)
          (abs_finiteVal_bounds s e hv).1 (abs_finiteVal_bounds s e hv).2 (p + zivGuardBits)
          (by unfold zivGuardBits; omega))
      if s then (-r.1, r.2.swap) else r

/-- `arccot x` rounded to nearest at the precision of `x` (`0` for `x = ±∞`, precision `1`
for `x = 0`). -/
def acot (x : AzBigExpFloat) : AzBigExpFloat := (acotPrecRound x (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
