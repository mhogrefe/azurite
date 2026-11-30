/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Combinatorics.Subfactorial

/-! Tests of `Azurite.AzNat.Combinatorics.Subfactorial`. -/

section Tests

open Azurite Azurite.AzNat

private def S (n : Nat) : String := AzNat.toString (subfactorial n)

#guard S 0 == "1"
#guard S 1 == "0"
#guard S 2 == "1"
#guard S 3 == "2"
#guard S 4 == "9"
#guard S 5 == "44"
#guard S 6 == "265"
#guard S 7 == "1854"
#guard S 8 == "14833"
#guard S 9 == "133496"
#guard S 10 == "1334961"
#guard S 20 == "895014631192902121"
#guard S 30 == "97581073836835777732377428235481"
#guard (S 100).length == 158
#guard (S 100).take 20 == "34332795984163804765"
#guard (S 100).drop (158 - 20) == "53756854137069878601"
#guard (S 1000).length == 2568
#guard (S 1000).take 20 == "14803000037166908036"
#guard (S 1000).drop (2568 - 20) == "44750044815550686001"
-- agreement with the recurrence `!(n+2) = (n+1) (!n + !(n+1))`, iterated on pairs
private def naivePair : Nat → AzNat × AzNat
  | 0 => (1, 0)
  | n + 1 => let p := naivePair n; (p.2, ofNat (n + 1) * (p.1 + p.2))
private def naive (n : Nat) : AzNat := (naivePair n).1
#guard (List.range 300).all fun n => subfactorial n == naive n
#guard subfactorial 2000 == naive 2000

end Tests
