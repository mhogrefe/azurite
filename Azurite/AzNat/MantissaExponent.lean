/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ShiftRight
public import Azurite.AzNat.TrailingZeros

@[expose] public section

/-!
# Integer mantissa and exponent

A nonzero `n` is `m · 2^e` with `m` odd in exactly one way (Malachite's
`IntegerMantissaAndExponent` for `Natural`): `e` is the number of trailing zero bits and `m`
is `n >>> e`.  `integerMantissaAndExponent n` returns `(m, e)`, `integerMantissa n` and
`integerExponent n` the two parts; all three are `none` for `0`, where Malachite panics.  The
inverse is `m <<< e`.  Correctness is in `Equiv/MantissaExponent.lean`.
-/

namespace Azurite.AzNat

/-- `(m, e)` with `m` odd and `n = m · 2^e` (`none` for `n = 0`). -/
def integerMantissaAndExponent (n : AzNat) : Option (AzNat × Nat) :=
  n.trailingZeros.map fun e => (n >>> e, e)

/-- The odd part `m` of `n = m · 2^e` (`none` for `n = 0`). -/
def integerMantissa (n : AzNat) : Option AzNat := n.trailingZeros.map fun e => n >>> e

/-- The exponent `e` of `n = m · 2^e`, `m` odd: the number of trailing zero bits (`none` for
`n = 0`). -/
def integerExponent (n : AzNat) : Option Nat := n.trailingZeros

end Azurite.AzNat
