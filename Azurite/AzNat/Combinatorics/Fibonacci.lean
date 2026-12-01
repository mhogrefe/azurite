/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Mul
public import Azurite.AzNat.Square
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ToStringBase
public import Azurite.AzNat.ParseBase

@[expose] public section

/-!
## Fibonacci numbers

`fibonacci n = F_n` (`F_0 = 0`, `F_1 = 1`, `F_{n+2} = F_n + F_{n+1}`) and
`fibonacciPair n = (F_n, F_{n−1})`, with `fibonacciPair 0 = (0, 1)` (the value `F_{−1} = 1` that
continues the recurrence backwards).

**Fast doubling.**  From the pair `(a, b) = (F_m, F_{m−1})`, so that `F_{m+1} = a + b`,
`F_{2m} = F_m (2 F_{m+1} − F_m) = a (a + 2b)` and `F_{2m+1} = F_{m+1}² + F_m² = (a + b)² + a²`,
hence `F_{2m−1} = F_{2m+1} − F_{2m} = a² + b²`.  Descending through the binary digits of `n`
(one recursive call on `n / 2`, then one doubling step and, for an odd `n`, one addition) costs
one multiplication and two squarings per bit — `O(M(F_n))` in total, since the sizes double at
each level — against `n` additions of growing numbers for the iteration.

Correctness: `Equiv/Fibonacci.lean` (`toNat_fibonacci`, `toNat_fibonacciPair`).
-/

namespace Azurite.AzNat

/-- One doubling step: `(F_m, F_{m−1}) ↦ (F_{2m}, F_{2m−1})`, and the extra step to
`(F_{2m+1}, F_{2m})` when `odd`. -/
def fibonacciDouble (a b : AzNat) (odd : Bool) : AzNat × AzNat :=
  let c := a * (a + (b <<< 1))
  let d := square a + square b
  if odd then (c + d, c) else (c, d)

/-- The recursion on the binary digits of `n`; `fuel` bounds the depth (`n` itself suffices). -/
def fibonacciPair.go : Nat → Nat → AzNat × AzNat
  | 0, _ => (0, 1)
  | fuel + 1, n =>
    if n = 0 then (0, 1)
    else
      let p := fibonacciPair.go fuel (n / 2)
      fibonacciDouble p.1 p.2 (n % 2 = 1)

/-- **The Fibonacci pair** `(F_n, F_{n−1})`; `fibonacciPair 0 = (0, 1)`. -/
def fibonacciPair (n : Nat) : AzNat × AzNat := fibonacciPair.go n n

/-- **The Fibonacci number** `F_n`. -/
def fibonacci (n : Nat) : AzNat := (fibonacciPair n).1

end Azurite.AzNat

/-! ### Tests -/
