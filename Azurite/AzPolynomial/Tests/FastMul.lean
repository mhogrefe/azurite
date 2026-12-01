/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomial.FastMul

namespace Azurite.AzPolynomial

-- Testing the implementation using Integer polynomials
#guard toChars ((parseAzPolynomial (R := AzInt) "x+1").get! * (parseAzPolynomial (R := AzInt) "x+2").get!) == "x^2+3*x+2"
#guard toChars ((parseAzPolynomial (R := AzInt) "2*x^2+x").get! * (parseAzPolynomial (R := AzInt) "x-1").get!) == "2*x^3-x^2-x"
#guard toChars ((0 : AzPolynomial AzInt) * (parseAzPolynomial (R := AzInt) "x^2+1").get!) == "0"
#guard toChars ((parseAzPolynomial (R := AzInt) "3").get! * (parseAzPolynomial (R := AzInt) "4").get!) == "12"

-- (relocated from `Mul.lean`)
#guard ((· * ·) <$>
    (parseAzPolynomial "x-1/2" : Option (AzPolynomial AzRat)) <*>
    (parseAzPolynomial "x+1/2" : Option (AzPolynomial AzRat))).map
    toChars == some "x^2-1/4"

section PowTests

#guard toChars ((parseAzPolynomial (R := AzInt) "x+1").get!.pow 0) == "1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x+1").get!.pow 1) == "x+1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x+1").get!.pow 2) == "x^2+2*x+1"
#guard toChars ((parseAzPolynomial (R := AzInt) "x+1").get!.pow 3) == "x^3+3*x^2+3*x+1"
#guard toChars ((parseAzPolynomial (R := AzInt) "2*x").get!.pow 4) == "16*x^4"
#guard toChars ((0 : AzPolynomial AzInt).pow 5) == "0"
#guard toChars ((1 : AzPolynomial AzInt).pow 100) == "1"

end PowTests

#guard
  let p : AzPolynomial AzInt :=
    normalize ((Array.range 40).map fun (i : Nat) => AzInt.ofInt ((i : Int) * 37 - 500))
  useKroneckerInt p p && p * p = mulBasecaseFold p p && p ^ 3 = mulBasecaseFold p (p * p)
#guard
  let p : AzPolynomial AzInt :=
    normalize ((Array.range 5).map fun (i : Nat) => AzInt.ofInt ((i : Int) * 37 - 50))
  p * p = mulBasecaseFold p p
#guard
  let p : AzPolynomial AzNat :=
    normalize ((Array.range 40).map fun i => AzNat.ofNat (i * 37 + 5))
  useKroneckerNat p p && p * p = mulBasecaseFold p p
#guard
  let p : AzPolynomial (AzZMod (AzNat.ofNat 1000003)) :=
    normalize ((Array.range 20).map fun i => AzZMod.ofAzNat _ (AzNat.ofNat (i * i * 977 + 5)))
  p * p = mulBasecaseFold p p && p ^ 3 = mulBasecaseFold p (p * p)

end Azurite.AzPolynomial
