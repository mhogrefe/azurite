/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Primality.ECPP.Gen.Forms

namespace Azurite.ECPP

#guard oddPrimeFactors 1 = []
#guard oddPrimeFactors 840 = [3, 5, 7]
#guard oddPrimeFactors 1999 = [1999]
#guard oddPrimeFactors 4 = []
#guard smoothFundamental 30 5 = [4, 8, 3, 24, 20, 15]
#guard (smoothDiscriminantTable 60 7 8 8 8 2000 10000).map (·.1) =
  [3, 4, 7, 8, 20, 35, 40, 15, 24, 56]
#guard classNumber 3 = 1
#guard classNumber 23 = 3
#guard classNumber 47 = 5
#guard classNumber 71 = 7
#guard classNumber 163 = 1
#guard classNumber 84 = 4
#guard primeDiscriminants 3 = [-3]
#guard primeDiscriminants 4 = [-4]
#guard primeDiscriminants 15 = [-3, 5]
#guard primeDiscriminants 24 = [8, -3]
#guard primeDiscriminants 40 = [-8, 5]
#guard primeDiscriminants 84 = [-4, -3, -7]
#guard (discriminantTable 30 2).map (·.1) = [3, 4, 7, 8, 11, 19, 15, 20, 24]

end Azurite.ECPP
