/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.Basic
public import Azurite.AzPolynomial.Parse

@[expose] public section

namespace Azurite.AzPolynomial

variable {R S : Type _} [Semiring R] [SMulZeroClass S R] [DecidableEq R]

/-- Scalar multiplies a AzPolynomialnomial by mapping `r • c` over its coefficients. -/
def smul (r : S) (p : AzPolynomial R) : AzPolynomial R :=
  normalize (p.coeffs.map (r • ·))

instance : SMul S (AzPolynomial R) := ⟨smul⟩

end Azurite.AzPolynomial
