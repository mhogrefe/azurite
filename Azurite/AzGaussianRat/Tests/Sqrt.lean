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

/-! Tests of `Azurite.AzGaussianRat.Sqrt`: the examples of Malachite's documentation, and all squares in a box. -/

section Tests

open Azurite

private def q (s : String) : AzGaussianRat := (AzGaussianRat.parse s).getD 0

private def sqrt (s : String) : Option String := (AzGaussianRat.checkedSqrt (q s)).map (·.toString)

private def sqrts (s : String) : List String := (AzGaussianRat.checkedSqrts (q s)).map (·.toString)

/-- The Gaussian rationals with numerator parts from `−n` to `n` and the given denominators. -/
private def box (n : Nat) (ds : List Nat) : List AzGaussianRat :=
  ds.flatMap fun d => (List.range (2 * n + 1)).flatMap fun a => (List.range (2 * n + 1)).map fun b =>
    AzGaussianRat.ofNumDen ⟨AzInt.ofInt ((a : Int) - n), AzInt.ofInt ((b : Int) - n)⟩ (AzNat.ofNat d)

#guard sqrt "3/4+i" == some "1+i/2"
#guard sqrt "-1/4" == some "i/2"
#guard sqrt "1/2" == none
#guard sqrt "0" == some "0"
#guard sqrt "-2i" == some "1-i"
#guard sqrt "i/2" == some "1/2+i/2"
#guard sqrt "-5/36-i/3" == some "1/3-i/2"

#guard sqrts "3/4+i" == ["-1-i/2", "1+i/2"]
#guard sqrts "-1/4" == ["-i/2", "i/2"]
#guard sqrts "1/2" == []
#guard sqrts "0" == ["0"]

-- Every square has its two roots found.
#guard (box 4 [1, 2, 3, 4, 6]).all fun w =>
  let l := AzGaussianRat.checkedSqrts (w * w)
  l.contains w && l.contains (-w) && l.length == (if w == 0 then 1 else 2) &&
    (AzGaussianRat.checkedSqrt (w * w) == some w || AzGaussianRat.checkedSqrt (w * w) == some (-w))

-- The numbers of a box with a root are the squares.
#guard
  let squares := (box 4 [1, 2, 4]).map fun w => w * w
  (box 4 [1, 2, 4, 8, 16]).all fun z => (AzGaussianRat.checkedSqrt z).isSome == squares.contains z

end Tests
