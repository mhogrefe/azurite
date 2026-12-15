/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.AzNat.Add
public import Azurite.AzNat.Conversion

@[expose] public section

/-!
# The number of representations as a sum of `k` squares

`AzNat.sumOfSquaresCount n k = r_k(n)` (Malachite's `sum_of_squares_count`): the number of
`(x₁, …, x_k) ∈ ℤ^k` with `x₁² + ⋯ + x_k² = n`, counting order and signs; `r_k(0) = 1` and
`r_0(n) = 0` for `n > 0`.

The table `r_k(0), …, r_k(n)` is built by the convolution with `θ(q) = 1 + 2 Σ_{j ≥ 1} q^{j²}`:
`r_{k+1}(m) = r_k(m) + 2 Σ_{1 ≤ j ≤ √m} r_k(m − j²)`, `O(k n √n)` additions. (Malachite uses
Jacobi's formulas for `k = 1, 2, 4`; the values are the same.) Correctness:
`Equiv/SumOfSquaresCount.lean`.
-/

namespace Azurite.AzNat

/-- `Σ_{i < r} f i`, accumulated from `acc`. -/
def sumRange (f : Nat → AzNat) : Nat → AzNat → AzNat
  | 0, acc => acc
  | r + 1, acc => sumRange f r (acc + f r)

/-- One convolution step with `θ`: `r_{k+1}(m) = r_k(m) + 2 Σ_{1 ≤ j ≤ √m} r_k(m − j²)`. -/
def sosStep (prev : Array AzNat) (n : Nat) : Array AzNat :=
  Array.ofFn fun m : Fin (n + 1) =>
    let s := sumRange (fun i => prev[m.val - (i + 1) * (i + 1)]?.getD 0) (Nat.sqrt m.val) 0
    prev[m.val]?.getD 0 + (s + s)

/-- The table `r_k(0), …, r_k(n)`. -/
def sosTable (n : Nat) : Nat → Array AzNat
  | 0 => Array.ofFn fun m : Fin (n + 1) => if m.val = 0 then 1 else 0
  | k + 1 => sosStep (sosTable n k) n

/-- **`r_k(n)`**, the number of representations of `n` as an ordered sum of `k` squares of
integers (Malachite's `sum_of_squares_count`). -/
def sumOfSquaresCount (n : AzNat) (k : Nat) : AzNat := (sosTable n.toNat k)[n.toNat]?.getD 0

end Azurite.AzNat
