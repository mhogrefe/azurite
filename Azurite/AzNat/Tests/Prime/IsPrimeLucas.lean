/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.IsPrimeLucas

/-! Tests of `Azurite.AzNat.Prime.IsPrimeLucas`. -/

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

private def chk (n a : AzNat) (l : List AzNat) : Bool :=
  if h : n.toNat = 0 then false
  else
    haveI : NeZero n.toNat := ⟨h⟩
    lucasCheck n a l

#guard lucasCertified 40 (N 97) && lucasCertified 40 (N 4294967311)
#guard lucasCertified 40 (N (2 ^ 61 - 1)) && lucasCertified 40 (N 9223372036854775783)
#guard lucasCertified 40 (N 67280421310721) && lucasCertified 40 (N 1000000007)
-- a chain: 2 q + 1 with q = 2 r + 1, all above 2^32
#guard lucasCertified 40 (N 8589935801) && lucasCertified 40 (N 17179871603)
#guard lucasCertified 40 (N 34359743207) && !lucasCertified 1 (N 34359743207)
-- composites, and numbers out of range, are not certified
#guard !lucasCertified 40 (N (4294967311 * 4294967357 / 4294967311 * 3))
#guard !lucasCertified 40 (N 4294967297) && !lucasCertified 40 (N (2 ^ 61 + 1))
#guard !lucasCertified 40 (N (2 ^ 129 + 1113)) && !lucasCertified 0 (N 97)
#guard lucasCertified 40 (N (2 ^ 81 + 17)) && lucasCertified 40 (N (2 ^ 127 - 1))
-- `n − 1` has a cofactor that is a strong pseudoprime to the base 2
#guard lucasCertified 40 (N 221060721300960763374843611)
-- more than one word: primes of 64 to 128 bits, and composites
#guard lucasCertified 40 (N (2 ^ 64 + 13)) && lucasCertified 40 (N (10 ^ 20 + 39))
#guard lucasCertified 40 (N (2 ^ 80 - 65)) && lucasCertified 40 (N (10 ^ 23 + 117))
#guard !lucasCertified 40 (N (2 ^ 70 - 1)) && !lucasCertified 40 (N (2 ^ 64 + 15))
#guard !lucasCertified 40 (N ((2 ^ 35 + 53) * (2 ^ 36 + 31)))
#guard (lucasFactors (N (2 ^ 64 + 12))).map (fun l => (l.map toNat).mergeSort) ==
  some (Nat.primeFactorsList (2 ^ 64 + 12))
#guard (lucasFactors (N (2 ^ 80 - 66))).map (fun l => (l.map toNat).foldl (· * ·) 1) ==
  some (2 ^ 80 - 66)
#guard (lucasHint 1000000007).map (·.2.map UInt64.toNat) == some [2, 500000003]
#guard lucasHint 1000000008 == none && lucasHint 4 == none
-- the check itself: 5 is a primitive root modulo 1000000007, 4 is a square
#guard chk (N 1000000007) (N 5) [N 2, N 500000003]
#guard !chk (N 1000000007) (N 4) [N 2, N 500000003]
#guard !chk (N 1000000007) (N 5) [N 2, N 2, N 250000001]

end Tests
