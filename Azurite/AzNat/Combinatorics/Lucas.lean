/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.Fibonacci
public import Azurite.AzNat.Sub

@[expose] public section

/-!
## Lucas numbers

`lucasNumber n = L_n` (`L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_n + L_{n+1}`) and
`lucasNumberPair n = (L_n, L_{n−1})`.  Mathlib has no Lucas numbers, so the reference
`Nat.lucas` is defined here by the recurrence.

The Lucas numbers ride on the Fibonacci pair: with `(a, b) = (F_n, F_{n−1})`,
`L_n = F_{n−1} + F_{n+1} = a + 2b` and `L_{n−1} = F_{n−2} + F_n = 2a − b`, so one call of the
fast-doubling `fibonacciPair` and two shifts give the pair at the same `O(M(F_n))` cost.  Since
`L_{−1} = −1` is not a natural number, the second component of `lucasNumberPair 0` is the
truncated `0`: `lucasNumberPair 0 = (2, 0)`.
-/

namespace Nat

/-- The Lucas numbers `L_0 = 2`, `L_1 = 1`, `L_{n+2} = L_n + L_{n+1}`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

@[simp] theorem lucas_zero : lucas 0 = 2 := rfl
@[simp] theorem lucas_one : lucas 1 = 1 := rfl
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := rfl

end Nat

namespace Azurite.AzNat

/-- **The Lucas pair** `(L_n, L_{n−1})`; `lucasNumberPair 0 = (2, 0)`. -/
def lucasNumberPair (n : Nat) : AzNat × AzNat :=
  let p := fibonacciPair n
  (p.1 + (p.2 <<< 1), (p.1 <<< 1) - p.2)

/-- **The Lucas number** `L_n`. -/
def lucasNumber (n : Nat) : AzNat := (lucasNumberPair n).1

end Azurite.AzNat

/-! ### Tests -/
