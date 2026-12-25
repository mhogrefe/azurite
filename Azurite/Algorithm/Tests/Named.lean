/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Basic
import Azurite.AzFermat.Basic
import Azurite.AzBigExpFloat.Basic
import Azurite.AzInt.Basic
import Azurite.AzMatrix.Basic
import Azurite.AzMvPolynomial.Basic
import Azurite.AzMvRationalFunction.Basic
import Azurite.AzNat.Basic
import Azurite.AzPolyMod.Basic
import Azurite.AzPolynomial.Monomial
import Azurite.AzPolynomialQ.Basic
import Azurite.AzRat.Basic
import Azurite.AzRationalFunction.Basic
import Azurite.AzVector.Basic
import Azurite.AzZMod.Basic
import Azurite.AzZModPow2.Basic

namespace Azurite

#guard Named.nameOf AzNat == "AzNat"
#guard Named.nameOf AzInt == "AzInt"
#guard Named.nameOf AzRat == "AzRat"
#guard Named.nameOf AzBigExpFloat == "AzBigExpFloat"
#guard Named.nameOf AzComplexBigExpFloat == "AzComplexBigExpFloat"
#guard Named.nameOf (AzZMod 7) == "AzZMod"
#guard Named.nameOf (AzZModPow2 64) == "AzZModPow2"
#guard Named.nameOf (AzPolynomial AzInt) == "AzPolynomial"
#guard Named.nameOf (AzPolynomial AzRat) == "AzPolynomial"
#guard Named.nameOf AzPolynomialQ == "AzPolynomialQ"
#guard Named.nameOf (AzMvPolynomial 3 AzInt .Degrevlex) == "AzMvPolynomial"
#guard Named.nameOf AzRationalFunction == "AzRationalFunction"
#guard Named.nameOf (AzMvRationalFunction 2 .Lex) == "AzMvRationalFunction"
#guard Named.nameOf (AzPolyMod (AzPolynomial.X : AzPolynomial AzInt)) == "AzPolyMod"
#guard Named.nameOf (AzVector AzInt 3) == "AzVector"
#guard Named.nameOf (AzMatrix AzRat 2 3) == "AzMatrix"
#guard Named.nameOf (AzFermat 64) == "AzFermat"

end Azurite
