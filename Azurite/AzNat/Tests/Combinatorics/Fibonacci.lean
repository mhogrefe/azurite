/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Fibonacci

/-! Tests of `Azurite.AzNat.Combinatorics.Fibonacci`. -/

section Tests

open Azurite Azurite.AzNat

private def F (n : Nat) : String := AzNat.toString (fibonacci n)
private def FP (n : Nat) : String × String :=
  (AzNat.toString (fibonacciPair n).1, AzNat.toString (fibonacciPair n).2)

#guard F 0 == "0"
#guard F 1 == "1"
#guard F 2 == "1"
#guard F 3 == "2"
#guard F 4 == "3"
#guard F 5 == "5"
#guard F 6 == "8"
#guard F 7 == "13"
#guard F 10 == "55"
#guard F 12 == "144"
#guard F 20 == "6765"
#guard F 50 == "12586269025"
#guard F 100 == "354224848179261915075"
#guard F 200 == "280571172992510140037611932413038677189525"
#guard (F 1000).length == 209
#guard (F 1000).take 30 == "434665576869374564356885276750"
#guard (F 1000).drop (209 - 30) == "516003704476137795166849228875"
#guard FP 0 == ("0", "1")
#guard FP 1 == ("1", "0")
#guard FP 2 == ("1", "1")
#guard FP 3 == ("2", "1")
#guard FP 10 == ("55", "34")
#guard FP 11 == ("89", "55")
#guard FP 100 == ("354224848179261915075", "218922995834555169026")
-- agreement with the iteration
private def naive (n : Nat) : AzNat × AzNat :=
  (List.range n).foldl (fun (p : AzNat × AzNat) _ => (p.1 + p.2, p.1)) (0, 1)
#guard (List.range 400).all fun n => fibonacciPair n == naive n
#guard fibonacciPair 5000 == naive 5000

end Tests
