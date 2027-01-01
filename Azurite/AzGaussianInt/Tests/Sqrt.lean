/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Sqrt
import Azurite.AzGaussianInt.Pow
import Azurite.AzGaussianInt.Parse
import Azurite.AzGaussianInt.ToString

/-!
# Tests for the units and the square roots of Gaussian integers

Malachite's documented examples, and all Gaussian integers with parts from `−12` to `12`.
-/

open Azurite

private def g (s : String) : AzGaussianInt := (AzGaussianInt.parse s).getD 0

private def sqrt (s : String) : Option String := (AzGaussianInt.checkedSqrt (g s)).map (·.toString)

private def sqrts (s : String) : List String := (AzGaussianInt.checkedSqrts (g s)).map (·.toString)

/-! ## Units -/

#guard ((List.range 5).map fun k => ((g "2+3i").mulIPow k).toString) == ["2+3i", "-3+2i", "-2-3i", "3-2i", "2+3i"]
#guard (["0", "1", "i", "-1", "-i", "1+i", "1-i", "-1+i", "-1-i", "2+3i", "3-2i", "-3+2i", "-2-3i", "-5+i"].map fun s =>
    (g s).canonicalizeUnit.toString)
  == ["0", "1", "1", "1", "1", "1+i", "1+i", "1+i", "1+i", "3-2i", "3-2i", "3-2i", "3-2i", "5-i"]
#guard (["0", "1", "i", "-1", "-i", "1-i", "-1+i", "2+3i"].map fun s => (g s).canonicalUnitIPow) == [0, 0, 3, 2, 1, 1, 3, 3]
#guard AzGaussianInt.lexCompare (g "1+5i") (g "2-7i") == .lt
#guard AzGaussianInt.lexCompare (g "2+5i") (g "2-7i") == .gt
#guard AzGaussianInt.lexCompare (g "2-7i") (g "2-7i") == .eq

/-! ## Square roots -/

#guard sqrt "3+4i" == some "2+i"
#guard sqrt "-2i" == some "1-i"
#guard sqrt "-4" == some "2i"
#guard sqrt "2+i" == none
#guard sqrt "0" == some "0"
#guard sqrt "9" == some "3"
#guard sqrt "2i" == some "1+i"
#guard sqrt "-7-24i" == some "3-4i"
#guard sqrt "2" == none
#guard sqrt "5i" == none
#guard sqrt "-99999999999999999980000000000000000001" == some "9999999999999999999i"
#guard sqrt "-3999999999999999999999999999999999999999999+4000000000000000000000i" == some "1+2000000000000000000000i"
#guard sqrt "-3999999999999999999999999999999999999999999+4000000000000000000001i" == none
#guard sqrts "3+4i" == ["-2-i", "2+i"]
#guard sqrts "-4" == ["-2i", "2i"]
#guard sqrts "0" == ["0"]
#guard sqrts "2+i" == []

/-- The Gaussian integers with parts from `−n` to `n`. -/
private def box (n : Nat) : List AzGaussianInt :=
  (List.range (2 * n + 1)).flatMap fun a => (List.range (2 * n + 1)).map fun b =>
    ⟨AzInt.ofInt ((a : Int) - n), AzInt.ofInt ((b : Int) - n)⟩

-- the root of a square is the principal one of the two roots
#guard (box 12).all fun w =>
  let r := AzGaussianInt.checkedSqrt (w * w)
  (r == some w || r == some (-w)) && r.all fun x => decide (0 < x.re.toInt ∨ (x.re.toInt = 0 ∧ 0 ≤ x.im.toInt))

-- the numbers in the box with a root are exactly the squares
#guard ((box 12).filter fun z => (AzGaussianInt.checkedSqrt z).isSome).length
  == ((box 12).filter fun z => (box 4).any fun w => w * w == z).length
