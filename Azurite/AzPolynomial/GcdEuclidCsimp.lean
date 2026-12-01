/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.GcdEuclid

@[expose] public section

/-!
# The compiler runs Euclid's algorithm for `gcdMonic`

`gcdMonic_eq_gcdMonicEuclid` is the `@[csimp]` theorem that makes compiled code run
`gcdMonicEuclid` (`GcdEuclid.lean`) wherever `gcdMonic` is called.  It is in a file of its own so
that the tests of `gcdMonicEuclid` can compare it with the subresultant `gcdMonic`.
-/

namespace Azurite.AzPolynomial

@[csimp] theorem gcdMonic_eq_gcdMonicEuclid : @gcdMonic = @gcdMonicEuclid := by
  funext K _ _ P Q
  have : AzPolynomialMulConfig K := .basecase
  exact toPoly_inj.mp ((toPoly_gcdMonic P Q).trans (toPoly_gcdMonicEuclid P Q).symm)

end Azurite.AzPolynomial
