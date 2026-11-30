/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.NormalizedCompare

/-! Tests of `Azurite.AzNat.NormalizedCompare`. -/

namespace Azurite.AzNat

section Tests

#guard normalizedCompare (ofNat 0) (ofNat 0) == Ordering.eq
#guard normalizedCompare (ofNat 0) (ofNat 1) == Ordering.lt
#guard normalizedCompare (ofNat 1) (ofNat 0) == Ordering.gt
#guard normalizedCompare (ofNat 2) (ofNat 4) == Ordering.eq
#guard normalizedCompare (ofNat 5) (ofNat 11) == Ordering.lt
#guard normalizedCompare (ofNat 5) (ofNat 9) == Ordering.gt
#guard normalizedCompare (ofNat (2 ^ 200)) (ofNat (2 ^ 500)) == Ordering.eq
#guard normalizedCompare (ofNat (2 ^ 500 + 1)) (ofNat (2 ^ 200 + 1)) == Ordering.lt
#guard normalizedCompare (ofNat (2 ^ 200 + 1)) (ofNat (2 ^ 500 + 1)) == Ordering.gt

-- Cross-check against a direct cross-multiplication reference, over many sizes / shift residues
-- (including cross-limb shifts). This is exactly the correctness statement
-- `normalizedCompare_eq_cross` proved in `Equiv/NormalizedCompare`.
private def refNormCompare (a b : ℕ) : Ordering := Ord.compare (a * 2 ^ Nat.size b) (b * 2 ^ Nat.size a)

#guard (List.range 40).all (fun a => (List.range 40).all (fun b => normalizedCompare (ofNat a) (ofNat b) == refNormCompare a b))
#guard [0, 1, 5, 63, 64, 65, 127, 200, 1000].all (fun s => [1, 7, 12345].all (fun t => normalizedCompare (ofNat (2 ^ s + t)) (ofNat (2 ^ 333 + 99)) == refNormCompare (2 ^ s + t) (2 ^ 333 + 99)))

end Tests

end Azurite.AzNat
