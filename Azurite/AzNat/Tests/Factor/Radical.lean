/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Factor.Radical
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def P (s : String) : AzNat := (AzNat.parse s).get!
private def S (n : AzNat) : String := toString n

/-- The radical by brute force: the product of the primes dividing `n`. -/
private def bruteRadical (n : Nat) : Nat :=
  if n = 0 then 1 else ((List.range (n + 1)).filter fun p => p ∣ n ∧ p.Prime).prod

/-- The squarefree part by brute force: `n` over its largest square divisor. -/
private def bruteSquarefreePart (n : Nat) : Nat :=
  if n = 0 then 0
  else n / ((List.range (n + 1)).filter fun d => d * d ∣ n).foldl max 0 ^ 2

/-! `#guard` tests for `radical` and `squarefreePart`. -/

-- n = 0, …, 30
#guard (List.range 31).map (fun i => S (radical (ofNat i))) = ["1", "1", "2", "3", "2", "5", "6",
  "7", "2", "3", "10", "11", "6", "13", "14", "15", "2", "17", "6", "19", "10", "21", "22", "23",
  "6", "5", "26", "3", "14", "29", "30"]
#guard (List.range 31).map (fun i => S (squarefreePart (ofNat i))) = ["0", "1", "2", "3", "1",
  "5", "6", "7", "2", "1", "10", "11", "3", "13", "14", "15", "1", "17", "2", "19", "5", "21",
  "22", "23", "6", "1", "26", "3", "7", "29", "30"]

-- against brute force
#guard (List.range 300).all fun k => (radical (ofNat k)).toNat == bruteRadical k
#guard (List.range 300).all fun k => (squarefreePart (ofNat k)).toNat == bruteSquarefreePart k

-- 2^61 − 1 (prime), (2^64 + 1)^2 = (274177 · 67280421310721)^2, 2^1000
#guard S (radical (P "2305843009213693951")) = "2305843009213693951"
#guard S (squarefreePart (P "2305843009213693951")) = "2305843009213693951"
#guard S (radical (P "340282366920938463500268095579187314689")) = "18446744073709551617"
#guard S (squarefreePart (P "340282366920938463500268095579187314689")) = "1"
#guard S (radical (pow 2 1000)) = "2"
#guard S (squarefreePart (pow 2 1000)) = "1"
#guard S (squarefreePart (pow 2 1001)) = "2"
-- 6 · 1000000007^3 · 1000000009^2
#guard S (radical (P "6000000234000003636000028140000108486000166698")) = "6000000096000000378"
#guard S (squarefreePart (P "6000000234000003636000028140000108486000166698")) = "6000000042"

-- the `OfFactor` forms: on `factor n`, and on factorizations written by hand
#guard (List.range 200).all fun k =>
  k == 0 || (radicalOfFactor (factor (ofNat k)) == radical (ofNat k) &&
    squarefreePartOfFactor (factor (ofNat k)) == squarefreePart (ofNat k))
#guard S (radicalOfFactor []) = "1"
#guard S (squarefreePartOfFactor []) = "1"
#guard S (radicalOfFactor [(ofNat 2, 3), (ofNat 3, 2), (ofNat 5, 1)]) = "30"
#guard S (squarefreePartOfFactor [(ofNat 2, 3), (ofNat 3, 2), (ofNat 5, 1)]) = "10"
#guard S (radicalOfFactor [(ofNat 1000000007, 5), (ofNat 1000000009, 4)]) =
  "1000000016000000063"
#guard S (squarefreePartOfFactor [(ofNat 1000000007, 5), (ofNat 1000000009, 4)]) = "1000000007"

end Azurite.AzNat
