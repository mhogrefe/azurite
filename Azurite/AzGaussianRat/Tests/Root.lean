/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
import Azurite.AzGaussianRat.Instances
import Azurite.AzGaussianRat.Parse
import Azurite.AzGaussianRat.Sqrt
import Azurite.AzGaussianRat.Root

/-! Tests of `Azurite.AzGaussianRat.Root`: the examples of Malachite's documentation, and all powers in a box. -/

section Tests

open Azurite

private def q (s : String) : AzGaussianRat := (AzGaussianRat.parse s).getD 0

private def root (s : String) (n : Nat) : Option String := (AzGaussianRat.checkedRoot (q s) n).map (·.toString)

private def roots (s : String) (n : Nat) : List String := (AzGaussianRat.checkedRoots (q s) n).map (·.toString)

/-- The Gaussian rationals with numerator parts from `−n` to `n` and the given denominators. -/
private def box (n : Nat) (ds : List Nat) : List AzGaussianRat :=
  ds.flatMap fun d => (List.range (2 * n + 1)).flatMap fun a => (List.range (2 * n + 1)).map fun b =>
    AzGaussianRat.ofNumDen ⟨AzInt.ofInt ((a : Int) - n), AzInt.ofInt ((b : Int) - n)⟩ (AzNat.ofNat d)

-- `((2 + i)/5)⁵ = (−38 + 41i)/3125`
#guard root "-38/3125+41i/3125" 5 == some "2/5+i/5"
-- `−1/4 = ((1 + i)/2)⁴`, and `(1 + i)/2` is the principal root of the four
#guard root "-1/4" 4 == some "1/2+i/2"
#guard root "-1/8" 3 == some "-1/2"
#guard root "1/2" 3 == none
#guard root "0" 7 == some "0"
#guard root "5" 0 == none
#guard root "3/4+i" 2 == some "1+i/2"
#guard root "-1/4" 2 == some "i/2"
#guard root "i/8" 6 == some "1/2-i/2"
#guard root "-7/5+i" 1 == some "-7/5+i"

#guard roots "-1/4" 4 == ["-1/2-i/2", "-1/2+i/2", "1/2-i/2", "1/2+i/2"]
#guard roots "-1/4" 2 == ["-i/2", "i/2"]
#guard roots "-1/8" 3 == ["-1/2"]
#guard roots "1/2" 3 == []
#guard roots "0" 7 == ["0"]
#guard roots "1/16" 8 == ["-1/2-i/2", "-1/2+i/2", "1/2-i/2", "1/2+i/2"]
#guard roots "1/81" 4 == ["-1/3", "-i/3", "i/3", "1/3"]

/-- Every `n`-th power has its roots found, as many as there should be; for `n = 2` they are the square roots. -/
private def checkPow (n : Nat) : Bool :=
  (box 3 [1, 2, 3, 4, 6, 8]).all fun w =>
    let z := w ^ n
    let l := AzGaussianRat.checkedRoots z n
    l.contains w && l.all (fun y => y ^ n == z) &&
      (match AzGaussianRat.checkedRoot z n with
        | some r => l.contains r && (n != 2 || AzGaussianRat.checkedSqrt z == some r)
        | none => false) &&
      (w == 0 || l.length == Nat.gcd n 4) && (n != 2 || AzGaussianRat.checkedSqrts z == l)

#guard [1, 2, 3, 4, 5, 6, 7, 8].all checkPow

/-- The numbers of a box with an `n`-th root are the `n`-th powers. -/
private def checkBox (n : Nat) : Bool :=
  let pows := (box 4 [1, 2, 4]).map (· ^ n)
  (box 4 [1, 2, 4, 8, 16]).all fun z => (AzGaussianRat.checkedRoot z n).isSome == pows.contains z

#guard [2, 3, 4].all checkBox

end Tests
