/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.CompoundFar

@[expose] public section

/-!
# The compound function `(1 + x)^n`

`compoundPrecRound x n p mode` is `(1 + x)^n` for a float `x` and an integer `n` (IEEE 754's
`compound`; Malachite's `compound_prec_round`), correctly rounded to precision `p` in `mode`, with
the comparison against the exact value.

* **near one** (`x = ±m 2^(e−q)`, `|x| < 2^e`, `n ≠ 0`, `e + size |n| + T + 2 ≤ 0` with
  `T = max(1, p)`): by Bernoulli's inequality `(1 + x)^n` lies strictly within `2|n||x| <
  2^(−T−1)` of `1`, above it exactly when `x` and `n` have the same sign. That open interval
  holds no point or midpoint of the destination grid, so the representative `1 ± 2^(−T−2)` of the
  far case of addition is rounded instead; a tiny `x` never forms a long `1 + x`.
* **far above** (2026-12-13, Malachite's report: the exact `1 + x` of an `x ≈ 2^(10^19)` exhausted
  memory): a positive `x = m 2^(e − size m)` with `e > size m + p + 64` goes to Ziv's loop on
  `compoundFarApprox` (`1 + x` rounded down and up, then the directed integer power; certified
  because `1 + x` is then an odd integer above `2^(p+1)`). Also without the long sum: `n = 0` for a
  positive `x` gives `1`, and `x ≤ −2` (exponent `≥ 2`, negative) gives `NaN`.
* otherwise `1 + x` is formed exactly (`exactAdd`); it is `NaN` if `x < −1`, and the integer power
  `powIntLimPrecRound` (exact when cheap, Ziv's loop on `exp(n ln(1 + x))` otherwise) follows.

Special values (Malachite): `NaN` gives `1` for `n = 0` and `NaN` otherwise; `−∞` gives `NaN`;
`+∞` gives `1`, `+∞` or `0` by the sign of `n`; `0` gives `1`; `x = −1` gives `1`, `0` or `+∞`
by the sign of `n`. The specification `compoundPrecRound_eq` is in `Equiv/Compound.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- `1 ± 2^(−T−2)` (`T = max(1, p)`) rounded to precision `p`: the rounding of every value
strictly between `1` and `1 ± 2^(−T−1)`. -/
def compoundNearOne (up : Bool) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  let T := max (AzNat.ofNat 1).size p
  let base := (AzNat.ofNat 1).shiftLeft (T - (AzNat.ofNat 1).size + 3)
  roundScaled true (if up then base.addUInt64 1 else base - 1)
    ((AzNat.ofNat 1).toAzInt - (AzNat.ofNat (T + 3)).toAzInt) p mode

/-- `(1 + x)^n` for a finite `x ≠ 0` away from the near-one case, through the exact `1 + x`. -/
def compoundGeneral (x : AzBigExpFloat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match exactAdd one x with
  | finite false _ _ _ _ => (nan, .eq)
  | y => powIntLimPrecRound y n p mode

/-- `(1 + x)^n` rounded to precision `p` with `mode`, and the comparison with the exact value. -/
def compoundPrecRound (x : AzBigExpFloat) (n : AzInt) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match x with
  | nan => if n = 0 then setPrecRound one p mode else (nan, .eq)
  | infinity s => if s then powIntLimPrecRound (infinity true) n p mode else (nan, .eq)
  | zero => setPrecRound one p mode
  | finite s e q m hv =>
    if n ≠ 0 ∧ e + (AzNat.ofNat (n.abs.size + max (AzNat.ofNat 1).size p + 2)).toAzInt ≤ 0 then
      compoundNearOne (s == n.sign) p mode
    else if s = true ∧ n = 0 then setPrecRound one p mode
    else if hfar : s = true ∧ n ≠ 0 ∧ p ≠ 0 ∧ (AzNat.ofNat (m.size + p + 64)).toAzInt < e then
      haveI : NeZero p := ⟨hfar.2.2.1⟩
      let r := zivLoopCertified (compoundFarApprox (finite true e q m hv) n) p
        (if n.sign then mode else -mode) (p + zivGuardBits)
        (compoundFarApprox_isSome_exists e hv hfar.2.1 p _ hfar.2.2.2 _
          (by unfold zivGuardBits; omega))
      if n.sign then r else (-r.1, r.2.swap)
    else if s = false ∧ (AzNat.ofNat 2).toAzInt ≤ e then (nan, .eq)
    else compoundGeneral (finite s e q m hv) n p mode

/-- `(1 + x)^n` rounded to nearest at the precision of `x`. -/
def compound (x : AzBigExpFloat) (n : AzInt) : AzBigExpFloat :=
  (compoundPrecRound x n (x.precision?.getD 1) .Nearest).1

end Azurite.AzBigExpFloat
