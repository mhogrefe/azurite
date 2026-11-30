/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor

/-!
# Euler's totient function

`totient n` is the number of `k < n` coprime to `n`: from the factorization
`n = ∏ pᵢ ^ eᵢ` (`factor`), `φ(n) = ∏ pᵢ ^ (eᵢ − 1) (pᵢ − 1)`; `φ(0) = 0`.  The cost is that
of factoring `n`.

`toNat_totient` (`Azurite/AzNat/Equiv/Totient.lean`): it is Mathlib's `Nat.totient`.
-/

namespace Azurite.AzNat

/-- **Euler's totient function** `φ(n)`: `∏ p ^ (e − 1) (p − 1)` over the factorization of
`n`; `0` for `n = 0`. -/
def totient (n : AzNat) : AzNat :=
  if n = 0 then 0
  else (factor n).foldl (fun acc pe => acc * (pow pe.1 (pe.2 - 1) * (pe.1 - 1))) 1

end Azurite.AzNat

section Tests

open Azurite Azurite.AzNat

private def T (k : Nat) : Nat := (totient (ofNat k)).toNat

#guard (List.range 13).map T == [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4]
#guard T 97 == 96 && T 1024 == 512 && T 360 == 96 && T (10 ^ 30) == 4 * 10 ^ 29
#guard T (2 ^ 61 - 1) == 2 ^ 61 - 2 && T (2 ^ 32 + 1) == 640 * 6700416
#guard T (1000003 ^ 3) == 1000003 ^ 2 * 1000002
-- a product of two primes: `(p − 1) (q − 1)`
#guard T (1000000007 * 1000000009) == 1000000006 * 1000000008
#guard T (Nat.factorial 30) == 2 ^ 25 * 3 ^ 13 * 2 * 5 ^ 6 * 4 * 7 ^ 3 * 6 * 11 * 10 * 13 * 12 *
  16 * 18 * 22 * 28
-- against the count of the residues coprime to `n`
#guard (List.range 300).all fun k =>
  T k == ((List.range k).filter fun j => Nat.gcd k j == 1).length

end Tests
