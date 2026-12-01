/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.Factorial

@[expose] public section

/-!
## Double factorial

`doubleFactorial n = n‼ = n (n − 2) (n − 4) ⋯`.  For even `n = 2k`, `n‼ = 2^k k!`: the factorial
shifted.  For odd `n = 2k + 1`, `n‼ = n! / (2k)‼ = n! / (2^k k!)` is odd, and its prime
factorization has `v_p(n‼) = v_p(n!) − v_p(k!)` for every odd prime `p ≤ n`, so it is assembled
exactly as the odd part of the factorial (`prodPrimePowers`), from the differences of the
Legendre exponents.  No division is performed.
-/

namespace Azurite.AzNat

/-- The odd primes up to the odd `n = 2k + 1` with their exponents in `n‼`,
`v_p(n!) − v_p(k!)`. -/
def oddDoubleFactorialExps (n : Nat) : List (Nat × Nat) :=
  ((primesUpTo n).toList.filter (· ≠ 2)).map fun p =>
    (p, legendreExp p n n - legendreExp p (n / 2) (n / 2))

/-- **Double factorial** `n‼`. -/
def doubleFactorial (n : Nat) : AzNat :=
  if n % 2 = 0 then factorial (n / 2) <<< (n / 2)
  else prodPrimePowers (oddDoubleFactorialExps n) (Nat.log 2 n + 1)

end Azurite.AzNat

/-! ### Tests -/
