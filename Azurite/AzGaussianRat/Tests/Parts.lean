/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Parts
import Azurite.AzGaussianInt.Parse
import Azurite.AzRat.Parse

/-! Tests of `Azurite.AzGaussianRat.Parts`. -/

section Tests
open Azurite

/-- The numerator and denominator of `z`, printed. -/
def gaussianRatFields (z : AzGaussianRat) : String × String :=
  (z.num.toString, AzNat.toString z.den)

/-- `ofParts` of two parsed rationals, printed. -/
def ofPartsFields (x y : String) : Option (String × String) := do
  let x ← AzRat.parse x
  let y ← AzRat.parse y
  return gaussianRatFields (AzGaussianRat.ofParts x y)

-- `ofParts`: the common denominator, reduced.
#guard ofPartsFields "1/2" "1/3" == some ("3+2i", "6")
#guard ofPartsFields "1/2" "-1/2" == some ("1-i", "2")
#guard ofPartsFields "3/4" "5/6" == some ("9+10i", "12")
#guard ofPartsFields "1/6" "1/10" == some ("5+3i", "30")
#guard ofPartsFields "0" "0" == some ("0", "1")
#guard ofPartsFields "7" "0" == some ("7", "1")
#guard ofPartsFields "0" "-1" == some ("-i", "1")
#guard ofPartsFields "-2/3" "4/9" == some ("-6+4i", "9")

/-- The parts of `ofParts x y`, printed. -/
def partsOfParts (x y : String) : Option (String × String) := do
  let x ← AzRat.parse x
  let y ← AzRat.parse y
  let z := AzGaussianRat.ofParts x y
  return (z.re.toString, z.im.toString)

-- The getters recover the parts, reduced.
#guard partsOfParts "1/2" "1/3" == some ("1/2", "1/3")
#guard partsOfParts "-2/3" "4/9" == some ("-2/3", "4/9")
#guard partsOfParts "6/4" "0" == some ("3/2", "0")
#guard partsOfParts "0" "-5" == some ("0", "-5")

-- The getters on `(a + bi)/d` built directly.
#guard ((AzGaussianInt.parse "3+4i").map fun n =>
    let z := AzGaussianRat.ofNumDen n (AzNat.ofNat 6)
    (z.re.toString, z.im.toString)) == some ("1/2", "2/3")

/-- Set a part of `ofParts x y` and print the result's parts. -/
def setParts (x y v : String) (setReal : Bool) : Option (String × String) := do
  let x ← AzRat.parse x
  let y ← AzRat.parse y
  let v ← AzRat.parse v
  let z := AzGaussianRat.ofParts x y
  let w := if setReal then z.setRe v else z.setIm v
  return (w.re.toString, w.im.toString)

-- The setters change one part and keep the other.
#guard setParts "1/2" "1/3" "5/7" true == some ("5/7", "1/3")
#guard setParts "1/2" "1/3" "5/7" false == some ("1/2", "5/7")
#guard setParts "1/2" "1/3" "0" true == some ("0", "1/3")
#guard setParts "1/2" "1/3" "-1" false == some ("1/2", "-1")
#guard (do
    let x ← AzRat.parse "3/8"
    let y ← AzRat.parse "-1/4"
    let z := AzGaussianRat.ofParts x y
    return gaussianRatFields (z.setIm (AzRat.ofAzInts 0 1))) == some ("3", "8")
end Tests
