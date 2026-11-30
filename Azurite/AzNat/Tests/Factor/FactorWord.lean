/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.FactorWord

/-! Tests of `Azurite.AzNat.Factor.FactorWord`. -/

section Tests

open Azurite.AzNat.Word

private def W (n : UInt64) : Option (List Nat) :=
  (factorWord n).map fun l => (l.map UInt64.toNat).mergeSort

#guard W 0 == none && W 1 == none && W 2 == some [2] && W 3 == some [3]
#guard W 360 == some [2, 2, 2, 3, 3, 5] && W 97 == some [97]
#guard W 1048573 == some [1048573] && W 1022117 == some [1009, 1013]
#guard W 600851475143 == some [71, 839, 1471, 6857]
#guard W 4294967297 == some [641, 6700417]
#guard W (1000003 * 1000033) == some [1000003, 1000033]
#guard W (1000003 * 1000003) == some [1000003, 1000003]
#guard W (2147483647 * 4294967291) == some [2147483647, 4294967291]
#guard W 9223372036854775783 == some [9223372036854775783]   -- the largest prime below 2^63
#guard W 9223372036854775807 == some [7, 7, 73, 127, 337, 92737, 649657]   -- 2^63 − 1
#guard W (3037000493 * 3037000493) == some [3037000493, 3037000493]
#guard W 9223372036854775808 == none
-- every number of a range multiplies back into probable primes
#guard (List.range 3000).all fun k =>
  match factorWord (k + 2).toUInt64 with
  | some l => (l.foldl (· * ·) 1).toNat == k + 2 && l.all isProbablePrime
  | none => false
#guard isProbablePrime 2305843009213693951 && !isProbablePrime 2305843009213693953
#guard !isProbablePrime 3215031751   -- a strong pseudoprime to the bases 2, 3, 5, 7
#guard sqrtWord 9223372036854775807 == 3037000499 && sqrtWord 15 == 3 && sqrtWord 16 == 4

end Tests
