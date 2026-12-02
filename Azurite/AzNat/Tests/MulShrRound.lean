/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MulShrRound
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def modes : List RoundingMode := [.Floor, .Ceiling, .Down, .Up, .Nearest]

/-- `mulShrRound` against the full product, in every mode. -/
private def chk (a b k : Nat) : Bool :=
  modes.all fun m =>
    mulShrRound (ofNat a) (ofNat b) k m == (ofNat a * ofNat b).shiftRightRound m k

private def big (n s : Nat) : Nat := (3 ^ (40 * n + s)) % 2 ^ (64 * n) + 2 ^ (64 * n - 1)

-- small operands (full product)
#guard (mulShrRound (ofNat 3) (ofNat 5) 1 .Floor) == (ofNat 7, .lt)
#guard (mulShrRound (ofNat 3) (ofNat 5) 1 .Nearest) == (ofNat 8, .gt)
#guard (mulShrRound (ofNat 3) (ofNat 4) 2 .Nearest) == (ofNat 3, .eq)
#guard chk 0 5 3
#guard chk 12345 67890 7
#guard chk (2 ^ 200 - 1) (2 ^ 150 + 3) 100
-- operands above the short-product base (40 limbs), k beyond the product's low half
#guard chk (big 40 1) (big 40 2) (64 * 40 + 64)
#guard chk (big 40 3) (big 40 4) (64 * 40 + 100)
#guard chk (big 40 5) (big 40 6) (64 * 40 + 1000)
#guard chk (big 40 7) (big 40 8) (64 * 80 + 5)
#guard chk (big 50 1) (big 30 2) (64 * 50 + 77)
-- exact quotients and ties: the short product cannot decide, the full product is used
#guard chk (2 ^ 2600) (2 ^ 2600) (64 * 41 + 64)
#guard chk (2 ^ 2600) (3 * 2 ^ 2600) (5200 + 1)
#guard chk (2 ^ 2600 + 1) (2 ^ 2600) 5200
#guard chk (2 ^ 2600 * 3) (2 ^ 2600 * 5) (5200 + 1)
-- k below the cutoff
#guard chk (big 40 9) (big 40 10) (64 * 40)
#guard chk (big 40 9) (big 40 10) (64 * 40 + 63)

end Azurite.AzNat
