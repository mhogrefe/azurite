/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzGaussianRat.Construct
import Azurite.AzGaussianInt.Parse

/-! Tests of `Azurite.AzGaussianRat.Construct`. -/

section Tests
open Azurite

/-- Reduce `n/d` (parsed) and print the numerator and denominator. -/
def reduceGaussian (n d : String) : Option (String × String) := do
  let z ← AzGaussianInt.parse n
  let e ← AzNat.parse d
  let q := AzGaussianRat.ofNumDen z e
  return (q.num.toString, AzNat.toString q.den)

-- Common factors of the two parts and the denominator are cancelled.
#guard reduceGaussian "4+6i" "10" == some ("2+3i", "5")
#guard reduceGaussian "-4-6i" "8" == some ("-2-3i", "4")
#guard reduceGaussian "6i" "9" == some ("2i", "3")
#guard reduceGaussian "12" "18" == some ("2", "3")
#guard reduceGaussian "4+3i" "6" == some ("4+3i", "6")
#guard reduceGaussian "2+4i" "3" == some ("2+4i", "3")
#guard reduceGaussian "7-14i" "7" == some ("1-2i", "1")
#guard reduceGaussian "0" "5" == some ("0", "1")
#guard reduceGaussian "1+i" "0" == some ("0", "1")

-- The constants.
#guard (AzGaussianRat.i.num.toString, AzNat.toString AzGaussianRat.i.den) == ("i", "1")
#guard ((0 : AzGaussianRat).num.toString, AzNat.toString (0 : AzGaussianRat).den) == ("0", "1")
#guard ((1 : AzGaussianRat).num.toString, AzNat.toString (1 : AzGaussianRat).den) == ("1", "1")

-- Equal values reduce to the same structure.
#guard (do
    let a ← AzGaussianInt.parse "10+15i"
    let b ← AzGaussianInt.parse "2+3i"
    return decide (AzGaussianRat.ofNumDen a (AzNat.ofNat 35)
      = AzGaussianRat.ofNumDen b (AzNat.ofNat 7))) == some true
end Tests
