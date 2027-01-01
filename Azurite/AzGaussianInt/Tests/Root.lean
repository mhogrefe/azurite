/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianInt.Root
import Azurite.AzGaussianInt.Instances
import Azurite.AzGaussianInt.Parse
import Azurite.AzGaussianInt.ToString

/-!
# Tests for the division, the greatest common divisor and the roots of Gaussian integers

Malachite's documented examples, and all Gaussian integers with small parts.
-/

open Azurite

private def g (s : String) : AzGaussianInt := (AzGaussianInt.parse s).getD 0

private def root (s : String) (n : Nat) : Option String := (AzGaussianInt.checkedRoot (g s) n).map (·.toString)

private def roots (s : String) (n : Nat) : List String := (AzGaussianInt.checkedRoots (g s) n).map (·.toString)

/-- The Gaussian integers with parts from `−n` to `n`. -/
private def box (n : Nat) : List AzGaussianInt :=
  (List.range (2 * n + 1)).flatMap fun a => (List.range (2 * n + 1)).map fun b =>
    ⟨AzInt.ofInt ((a : Int) - n), AzInt.ofInt ((b : Int) - n)⟩

/-! ## Division and the greatest common divisor -/

#guard ((AzGaussianInt.divRem (g "5+3i") (g "2+i")).1.toString, (AzGaussianInt.divRem (g "5+3i") (g "2+i")).2.toString)
  == ("3", "-1")
#guard (AzGaussianInt.divRem (g "5+3i") 0) == (0, g "5+3i")
#guard (AzGaussianInt.gcd (g "3+4i") (g "5")).toString == "2+i"
#guard (AzGaussianInt.gcd 0 (g "-3+i")).toString == "3-i"
#guard (AzGaussianInt.gcd 0 0).toString == "0"
#guard (AzGaussianInt.gcd (g "12345678901234567890+98765432109876543210i") (g "5+5i")).toString == "5+5i"

-- the remainder has at most half the norm of the divisor, and the quotient and remainder fit
#guard (box 6).all fun x => (box 4).all fun y =>
  let qr := AzGaussianInt.divRem x y
  qr.1 * y + qr.2 == x && (y == 0 || decide (2 * (AzGaussianInt.absSquared qr.2).toNat ≤ (AzGaussianInt.absSquared y).toNat))

-- the greatest common divisor of two multiples of `w` is a multiple of `w`
#guard (box 3).all fun w => (box 3).all fun x =>
  let d := AzGaussianInt.gcd (w * x) (w * (x + 1))
  d == w.canonicalizeUnit

/-! ## Removing `1 + i` -/

#guard ((AzGaussianInt.removeOnePlusI (g "8+8i")).1.toString, (AzGaussianInt.removeOnePlusI (g "8+8i")).2) == ("i", 7)
#guard (box 9).all fun z =>
  let xe := AzGaussianInt.removeOnePlusI z
  AzGaussianInt.onePlusI ^ xe.2 * xe.1 == z && (z == 0 || (AzGaussianInt.absSquared xe.1).toNat % 2 == 1)

/-! ## Roots -/

#guard root "-38+41i" 5 == some "2+i"
#guard root "-4" 4 == some "1+i"
#guard root "-8" 3 == some "-2"
#guard root "16" 8 == some "1+i"
#guard root "-4" 2 == some "2i"
#guard root "2+i" 3 == none
#guard root "2+i" 1 == some "2+i"
#guard root "0" 9 == some "0"
#guard root "7" 0 == none
#guard roots "16" 8 == ["-1-i", "-1+i", "1-i", "1+i"]
#guard roots "-4" 4 == ["-1-i", "-1+i", "1-i", "1+i"]
#guard roots "-4" 2 == ["-2i", "2i"]
#guard roots "0" 7 == ["0"]
#guard roots "2+i" 3 == []
#guard root "-237-3116i" 10 == some "2+i"
#guard roots "-237-3116i" 10 == ["-2-i", "2+i"]

-- a power has its base among its roots, and every root is a root
#guard (List.range 13).tail.all fun n => (box 3).all fun w =>
  (AzGaussianInt.checkedRoots (w ^ n) n).contains w && (AzGaussianInt.checkedRoots (w ^ n) n).all fun r => r ^ n == w ^ n

-- the numbers in the box with a root are exactly the powers
#guard (List.range 6).tail.tail.all fun n =>
  ((box 10).filter fun z => (AzGaussianInt.checkedRoot z n).isSome).length
    == ((box 10).filter fun z => (box 3).any fun w => w ^ n == z).length
