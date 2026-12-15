/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.SciBracket
public import Azurite.AzRat.FromSci

@[expose] public section

/-!
# Rounding `± n · 10^e`

`ofSciRound nonneg n e p mode` is `± n · 10^e` correctly rounded to precision `p` in `mode`,
with the comparison against the exact value, for a natural number `n` and an integer exponent
`e` of any size, without fuel (`ofSciRound_eq`, `Equiv/OfSci.lean`).

* When `|e|` is at most `sciExactExponent n p`, the exact rational is rounded
  (`AzRat.ofSciParts`, `ofAzRatRound`).
* Beyond, `10^|e|` is never formed: the certified Ziv loop runs on directed roundings of `10^e`
  and of the product (`sciApprox`).  It terminates because, for `|e|` above `p` plus the bit
  length of `n`, the value is no rounding boundary at precision `p`: `5^|e|` exceeds both
  `2^(p+1)` and `n`, so `n · 10^e` is neither a float of precision `p + 1` (for `e > 0`) nor a
  dyadic rational at all (for `e < 0`) (`sciApprox_isSome_exists`).

The loop costs about the same for every exponent, and the exact rounding grows with `|e|`; the
two were measured to cross near `|e| = 2048 + 3 p` for `p` from `53` to `10000` bits, earlier for
a large `n` (benchmark `az_float_of_sci`, retuned 2026-12-13 after `pow10Bracket` made the loop
about 10× cheaper; it was `16384 + 32 p`).
-/

namespace Azurite.AzBigExpFloat

/-- The largest `|e|` for which `ofSciRound` rounds the exact rational `± n · 10^e`: at least
`p` plus the bit length of `n` (beyond which Ziv's loop is certified to terminate), and at least
`2048 + 3 p`, where the loop was measured to become the faster of the two. -/
def sciExactExponent (n : AzNat) (p : Nat) : Nat := max (p + n.size) (2048 + 3 * p)

/-- `± n · 10^e` rounded to precision `p` with `mode`, with the comparison with the exact value
(`(nan, .eq)` for `p = 0`), for an exponent of any size: the exact rational when `|e|` is at
most `sciExactExponent n p`, the certified Ziv loop on `sciApprox` beyond. -/
def ofSciRound (nonneg : Bool) (n : AzNat) (e : Int) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if hp : p = 0 then (nan, .eq)
  else if hn : n = 0 then (zero, .eq)
  else if hbig : sciExactExponent n p < e.natAbs then
    haveI : NeZero p := ⟨hp⟩
    zivLoopCertified (sciApprox nonneg n (AzInt.ofInt e)) p mode (p + zivGuardBits)
      (sciApprox_isSome_exists nonneg n hn e p mode
        (lt_of_le_of_lt (le_max_left _ _) hbig) _ (by unfold zivGuardBits; omega))
  else ofAzRatRound (AzRat.ofSciParts 10 nonneg n e) p mode

end Azurite.AzBigExpFloat
