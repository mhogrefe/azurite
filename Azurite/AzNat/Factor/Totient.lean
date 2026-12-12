/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor

@[expose] public section

/-!
# Euler's totient function

`totient n` is the number of `k < n` coprime to `n`: from the factorization
`n = ∏ pᵢ ^ eᵢ` (`factor`), `φ(n) = ∏ pᵢ ^ (eᵢ − 1) (pᵢ − 1)`; `φ(0) = 0`.  The cost is that
of factoring `n`.  `totientOfFactor f` is the same product for a factorization `f` already
in hand (such as `factor n`), with no factoring.

`toNat_totient`, `toNat_totientOfFactor` (`Azurite/AzNat/Equiv/Factor/Totient.lean`): it is
Mathlib's `Nat.totient`.
-/

namespace Azurite.AzNat

/-- **Euler's totient function from a factorization**: `∏ p ^ (e − 1) (p − 1)` over the pairs
`(p, e)` of `f`.  For `f = factor n` with `n ≠ 0` this is `φ(n)`; `factor 0 = []` gives `1`. -/
def totientOfFactor (f : List (AzNat × Nat)) : AzNat :=
  f.foldl (fun acc pe => acc * (pow pe.1 (pe.2 - 1) * (pe.1 - 1))) 1

/-- **Euler's totient function** `φ(n)`: `∏ p ^ (e − 1) (p − 1)` over the factorization of
`n`; `0` for `n = 0`. -/
def totient (n : AzNat) : AzNat :=
  if n = 0 then 0
  else totientOfFactor (factor n)

end Azurite.AzNat
