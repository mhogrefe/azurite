/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMvPolynomial.Equiv.CompareEmbed

/-! Tests of `Azurite.AzMvPolynomial.Equiv.CompareEmbed`. -/

namespace Azurite

section Tests

private def upoly (s : String) : AzPolynomial AzInt := (AzPolynomial.parseAzPolynomial s).getD 0
private def emb (s : String) : AzMvPolynomial 2 AzInt .Degrevlex :=
  (upoly s).toAzMvPolynomial (0 : Fin 2) .Degrevlex

-- the embedding preserves the univariate order term-for-term
#guard emb "x" < emb "x^2"
#guard emb "0" < emb "-5"
#guard emb "x^2+x+1" < emb "x^2+x+2"
#guard AzMvPolynomial.compare (emb "x^3-1") (emb "x^2+50*x") == .gt

end Tests

end Azurite
