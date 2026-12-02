/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Div
public import Azurite.AzNat.Mul.ShortProduct
public import Azurite.AzNat.ShiftRightRound
public import Azurite.AzNat.IsMultipleOfPow2
public import Azurite.AzNat.ModPow2
public import Azurite.AzNat.Size

@[expose] public section

/-!
# `a · b >> k` with rounding

`mulShrRound a b k mode` is `a · b / 2^k` rounded to a natural number in `mode`, with the
`Ordering` of the result against the exact quotient: the same pair as
`(a * b).shiftRightRound mode k` (`mulShrRound_eq`), computed without the low half of the
product when `k` discards it.

With `n` the larger operand's limb count and `k = 64n + s`, `s ≥ 64`, the high short product
`C = mulHigh a b n` (MCA Algorithm 3.4, Mulders) satisfies `C · β^n ≤ a b < (C + E + 1) β^n` with
`E = 3(n − 1)`.  If `C` and `C + E` lie strictly between two consecutive multiples of
`2^(s−1)` (`roundingSafe`, which reads only the low `s − 1` bits of `C`), then `2 a b / 2^k` and `2 C / 2^s` lie strictly between the same two consecutive
integers, so no rounding boundary (an integer or a half-integer) separates `a b / 2^k` from
`C / 2^s`, and `C.shiftRightRound mode s` is the answer, value and `Ordering` alike.  Otherwise
(rarely: the error is below `2^(s-1)` by a factor of about `2^63 / 3n`) the full product is
used.  Below `shortProductBase` limbs `mulHigh` is the full product anyway, so the full
product is used directly.

Correctness: `Equiv/MulShrRound.lean`.
-/

namespace Azurite.AzNat

/-- Do `C` and `C + E` lie strictly inside one interval between consecutive multiples of `2^t`?
Only the low `t` bits of `C` are read: `0 < C mod 2^t` and `C mod 2^t + E < 2^t`. -/
def roundingSafe (C : AzNat) (E t : Nat) : Bool :=
  let r := C.modPow2 t
  r.limbs.size != 0 && (r + ofNat E).size ≤ t

/-- `a · b / 2^k` rounded in `mode`, with its `Ordering` against the exact quotient. -/
def mulShrRound (a b : AzNat) (k : Nat) (mode : RoundingMode) : AzNat × Ordering :=
  let n := max a.limbs.size b.limbs.size
  if shortProductBase < n ∧ 64 * n + 64 ≤ k then
    let C := mulHigh shortProductBase a b n
    if roundingSafe C (3 * (n - 1)) (k - 64 * n - 1) then C.shiftRightRound mode (k - 64 * n)
    else (a * b).shiftRightRound mode k
  else (a * b).shiftRightRound mode k

end Azurite.AzNat
