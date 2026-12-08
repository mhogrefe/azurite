/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.JacobiSym

@[expose] public section

namespace Azurite.AzNat

/-!
The Kronecker symbol `(x/y)` of two naturals, extending the Jacobi symbol `jacobi` to every
`y`:

  - `(x/0)` is `1` if `x = 1` and `0` otherwise;
  - otherwise write `y = 2^v m` with `m` odd; then `(x/y) = (x/2)^v (x/m)`, where `(x/m)` is the
    Jacobi symbol and `(x/2)` is `0` for even `x`, `1` for `x ≡ ±1 (mod 8)` and `−1` for
    `x ≡ ±3 (mod 8)`.

`v` comes from `trailingZeros` and `m` from a shift; the factor `(x/2)^v` is `1` for even `v`,
and for even `x` and `v > 0` the result is `0` without computing the Jacobi symbol.  The names
`kronecker…` without `Symbol` belong to Kronecker substitution (`AzNat/Kronecker`).
Correctness against Mathlib's `jacobiSym` and `ZMod.χ₈` is in `Equiv/KroneckerSymbol.lean`.
-/

/-- **The Kronecker symbol `(x/y)`** on `AzNat`. -/
def kroneckerSymbol (x y : AzNat) : ℤ :=
  match y.trailingZeros with
  | none => if x = 1 then 1 else 0
  | some v =>
    if v = 0 then jacobi x y
    else if x.modPow2 1 = 0 then 0
    else
      let s : ℤ := if v % 2 = 0 then 1
        else if x.modPow2 3 = ofNat 1 ∨ x.modPow2 3 = ofNat 7 then 1 else -1
      s * jacobi x (y >>> v)

end Azurite.AzNat
