/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Add
public import Azurite.AzInt.ToString
public import Azurite.AzNat.Pow

@[expose] public section

/-!
# Exponentiation for AzInt

`a ^ n` for sign-magnitude integers, **delegating the magnitude to `AzNat`'s sliding-window
exponentiation** (`AzNat.pow`). This is the `npow` of the `CommRing` instance, so
`(z : AzInt) ^ n` runs the same fast algorithm and `z.pow n = z ^ n` definitionally.

The sign of `z ^ n` is `z.sign` unless `n` is even — then the result is nonnegative; equivalently
it is negative exactly when `z` is negative and `n` is odd. `mkNorm` fixes up the sign in the
degenerate case where the magnitude is `0`.

## Main definitions

- `Azurite.AzInt.pow z n`.

The `ℤ`-equivalence proofs live in `Azurite.AzInt.Equiv.Pow` (`toInt_pow`, `ofInt_pow`).
-/

namespace Azurite.AzInt

/-- Exponentiation for `AzInt`: the magnitude is `AzNat`'s (sliding-window) power of `z.abs`, and
the result is nonnegative unless `z` is negative and `n` is odd. This is the `CommRing`'s `npow`,
so it is definitionally equal to `z ^ n`. -/
def pow (z : AzInt) (n : ℕ) : AzInt :=
  mkNorm (z.sign || (n % 2 == 0)) (z.abs.pow n)

end Azurite.AzInt
