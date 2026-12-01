/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CohenLenstra.Tables

namespace Azurite

namespace CL

open Finset Polynomial AzPolyMod

#guard qPrimes 12 = [2, 3, 5, 7, 13]
#guard (qPrimes 55440).length = 45

#guard checkGenerator 13 2 = true
#guard checkGenerator 13 3 = false
#guard findGenerator 13 = some 2
#guard findGenerator 19 = some 2
#guard (findGenerator 55441).isSome = true

#guard checkIndexTable 13 2 (indexTable 13 2) = true
#guard checkIndexTable 19 2 (indexTable 19 2) = true
#guard checkIndexTable 13 2 (fun _ => 0) = false

section Counts

variable {p k : ℕ} (hp : p.Prime) (hk : 0 < k)

end Counts

section Correctness

variable {R : Type _} [CommRing R] {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {z : R}
  (hz : eval₂ (Int.castRingHom R) z (cyclotomic (p ^ k) ℤ) = 0)

end Correctness

section Model

open CP

variable (n : AzNat) {p k q : ℕ} [Fact (1 < n.toNat)] (hp : p.Prime) (hk : 0 < k)
  [Fact q.Prime]

end Model

section Guards

private abbrev n101 : AzNat := AzNat.ofNat 101

-- `p^k = 3`, `q = 13`: `σ₂ = conjugation`
#guard let j := jacobiSumT n101 3 1 13 (indexTable 13 2) 1 1
       j * sigmaT 2 j = (13 : CycT n101 3 1)
-- `p^k = 4`, `q = 13`: `σ₃ = conjugation`
#guard let j := jacobiSumT n101 2 2 13 (indexTable 13 2) 1 1
       j * sigmaT 3 j = (13 : CycT n101 2 2)
-- `p^k = 9`, `q = 19`: `σ₈ = conjugation`
#guard let j := jacobiSumT n101 3 2 19 (indexTable 19 2) 1 1
       j * sigmaT 8 j = (19 : CycT n101 3 2)
-- `p^k = 16`, `q = 17`
#guard let j := jacobiSumT n101 2 4 17 (indexTable 17 3) 1 1
       j * sigmaT 15 j = (17 : CycT n101 2 4)

end Guards

end CL

end Azurite
