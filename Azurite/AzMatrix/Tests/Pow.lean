/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzMatrix.Pow

/-! Tests of `Azurite.AzMatrix.Pow`. -/

namespace Azurite

section Tests

/-- The Fibonacci matrix [[1,1],[1,0]] over ZMod p.
    Its n-th power gives Fibonacci numbers mod p:
    `(fibMat^n)[0][1] = F(n) mod p`. -/
private def fibMat : AzMatrix (AzZMod (AzNat.ofNat 1000000007)) 2 2 :=
  AzMatrix.ofLists [[1, 1], [1, 0]]

-- Raise to 10^18 — runs in O(log(10^18)) ≈ 60 matrix multiplications.
-- Computes F(10^18) mod 10^9+7 instantly.
#guard toString (fibMat.pow 1000000000000000000) =
  "[680057396, 209783453; 209783453, 470273943]"

end Tests

end Azurite
