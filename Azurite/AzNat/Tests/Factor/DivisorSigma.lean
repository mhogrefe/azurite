/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.DivisorSigma
import Azurite.AzNat.ParseBase

/-! Tests of `Azurite.AzNat.Factor.DivisorSigma`. -/

section Tests

open Azurite Azurite.AzNat

private def N (s : String) : AzNat := (AzNat.parse s).get!

private def S (n k : Nat) : Nat := (divisorSigma (ofNat n) k).toNat

-- Malachite's examples
#guard S 0 1 == 0 && S 12 0 == 6 && S 12 1 == 28
#guard let f := factor (N "30414093201713378043612608166064768844377641568960512000000000000")
  ToString.toString (divisorSigmaOfFactor f 0) == "4464046080" &&
  ToString.toString (divisorSigmaOfFactor f 1) ==
    "218174515904456969581674334837521529647143055709686266261790720000"
-- 2^128 + 1 = 59649589127497217 · 5704689200685129054721
#guard let n := N "340282366920938463463374607431768211457"
  divisorSigma n 0 == ofNat 4 && ToString.toString (divisorSigma n 2) ==
    "115792089237316195423570985008687940397429429371092562661215782888834021195780"

-- zero, one, primes, prime powers
#guard (List.range 5).all fun k => S 0 k == 0 && S 1 k == 1
#guard S 360 3 == 55798470 && S (2 ^ 100) 1 == 2 ^ 101 - 1 && S (2 ^ 100) 0 == 101
#guard S (2 ^ 61 - 1) 5 == 1 + (2 ^ 61 - 1) ^ 5
-- against the sum over the divisors by direct search
#guard (List.range 200).all fun n => (List.range 4).all fun k =>
  S n k == ((List.range (n + 1)).filter fun d => d != 0 && n % d == 0).foldl
    (fun s d => s + d ^ k) 0

-- `divisorSigmaOfFactor`: on `factor n`, and on factorizations written by hand
#guard (List.range 200).all fun n => n == 0 ||
  (divisorSigmaOfFactor (factor (ofNat n)) 2).toNat == S n 2
#guard (divisorSigmaOfFactor [] 7).toNat == 1
#guard (divisorSigmaOfFactor [(ofNat 2, 3), (ofNat 3, 2), (ofNat 5, 1)] 3).toNat == 55798470
#guard (divisorSigmaOfFactor [(ofNat (2 ^ 61 - 1), 1), (ofNat (2 ^ 89 - 1), 1)] 1).toNat ==
  2 ^ 61 * 2 ^ 89

end Tests
