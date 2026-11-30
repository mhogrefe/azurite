/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.PollardRho

/-! Tests of `Azurite.AzNat.Factor.PollardRho`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

/-- Does `pollardRho` split `n` (into a divisor strictly between `1` and `n`)? -/
private def splits (n : Nat) : Bool :=
  match pollardRho (N n) 8 1000000 with
  | some d => 1 < d.toNat && d.toNat < n && n % d.toNat == 0
  | none => false

#guard splits (10007 * 10009)
#guard splits (65537 * 4294967311)
#guard splits (1000003 * 1000033)
#guard splits (1000003 * 1000003 * 1000033)
#guard splits ((2 ^ 31 - 1) * (2 ^ 61 - 1))
#guard splits (104729 * (10 ^ 30 + 57))
#guard splits (1000003 * (10 ^ 50 + 151))
-- more than 126 bits: on `AzNat`
#guard splits (1000003 * (10 ^ 40 + 121))
#guard (rhoBrent (N (1000003 * (10 ^ 30 + 57))) (N 1) (N 2) 128 1000000).1.isSome
-- the fifth Fermat number
#guard (pollardRho (N (2 ^ 32 + 1)) 8 1000000).map toNat == some 641
-- nothing to find: primes (the budget runs out), even numbers, numbers below 4
#guard pollardRho (N 1000003) 2 2000 == none
#guard pollardRho (N (2 * 1000003)) 2 2000 == none
#guard pollardRho (N 3) 2 2000 == none && pollardRho (N 1) 2 2000 == none
#guard splits 15 && splits 9 && splits (3 * 1000003)
#guard absDiff (N 3) (N 10) == N 7 && absDiff (N 10) (N 3) == N 7

end Tests
