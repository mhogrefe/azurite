/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.DoubleFactorial
public import Azurite.AzNat.Pow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
## Multifactorial

`multiFactorial n m = n!⁽ᵐ⁾ = n (n − m)(n − 2m) ⋯`, the product of the positive terms of the
progression; `1` for `n = 0`, and by convention `1` for `m = 0`.  Mathlib has `Nat.factorial`
and `Nat.doubleFactorial` but no multifactorial, so the reference `Nat.multiFactorial` is
defined here first, as the closed-form product `∏_{i < ⌈n/m⌉} (n − i m)`.

The `AzNat` version: `m = 1` and `m = 2` are the factorial and the double factorial.  Otherwise
write `n = q m + r` with `r < m`.  If `r = 0` the product is `∏_{i=1}^{q} i m = m^q · q!`, a power
times a factorial (the prime-factorization factorial).  If `r ≠ 0` the terms `r, r + m, …, n`
have no factorial structure, and their product is formed by a balanced pairing tree
(`product`), i.e. binary splitting over the arithmetic progression.
-/

namespace Nat

/-- **Multifactorial** `n!⁽ᵐ⁾ = n (n − m)(n − 2m) ⋯`: the product of the positive terms, that is
of `n − i m` for `i < ⌈n / m⌉`; `1` for `n = 0` or `m = 0`. -/
def multiFactorial (n m : ℕ) : ℕ := ∏ i ∈ Finset.range ((n + m - 1) / m), (n - i * m)

end Nat

namespace Azurite.AzNat

/-- **Multifactorial** `n!⁽ᵐ⁾`: the factorial for `m = 1`, the double factorial for `m = 2`,
`m^q · q!` when `m ∣ n` with `q = n / m`, and a balanced product of the arithmetic progression
otherwise. -/
def multiFactorial (n m : Nat) : AzNat :=
  if m = 0 then 1
  else if m = 1 then factorial n
  else if m = 2 then doubleFactorial n
  else if n % m = 0 then (ofNat m).pow (n / m) * factorial (n / m)
  else product ((List.range (n / m + 1)).map fun i => ofNat (i * m + n % m))

end Azurite.AzNat

/-! ### Tests -/
