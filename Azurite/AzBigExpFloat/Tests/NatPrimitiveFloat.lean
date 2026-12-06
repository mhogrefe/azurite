/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.NatPrimitiveFloat
import Azurite.AzNat.Instances

namespace Azurite.AzNat

private def nan : Float := 0.0 / 0.0
private def inf : Float := 1.0 / 0.0
private def nan32 : Float32 := 0.0 / 0.0
private def inf32 : Float32 := 1.0 / 0.0

-- Malachite's `partial_cmp` with a `Float`.
#guard (ofNat 5).partialCompareFloat 5.0 == some .eq
#guard (ofNat 5).partialCompareFloat 4.5 == some .gt
#guard (ofNat 5).partialCompareFloat 5.5 == some .lt
#guard (ofNat 5).partialCompareFloat (-7.0) == some .gt
#guard (0 : AzNat).partialCompareFloat 0.0 == some .eq
#guard (0 : AzNat).partialCompareFloat (-0.0) == some .eq
#guard (0 : AzNat).partialCompareFloat 5.0e-324 == some .lt
#guard (ofNat (2 ^ 1000)).partialCompareFloat inf == some .lt
#guard (ofNat (2 ^ 1000)).partialCompareFloat (-inf) == some .gt
#guard (ofNat 5).partialCompareFloat nan == none
#guard (ofNat (2 ^ 53 + 1)).partialCompareFloat 9007199254740992.0 == some .gt
#guard (ofNat (2 ^ 1023)).partialCompareFloat 8.98846567431158e307 == some .eq
#guard (ofNat (2 ^ 1024)).partialCompareFloat 1.7976931348623157e308 == some .gt

-- Malachite's `partial_eq`.
#guard (ofNat 5).beqFloat 5.0
#guard !(ofNat 5).beqFloat 5.5
#guard !(ofNat 5).beqFloat (-5.0)
#guard (0 : AzNat).beqFloat (-0.0)
#guard !(ofNat 5).beqFloat nan
#guard !(ofNat 5).beqFloat inf

-- Malachite's `partial_cmp_abs` and `eq_abs`.
#guard (ofNat 5).partialCompareAbsFloat (-7.0) == some .lt
#guard (ofNat 7).partialCompareAbsFloat (-5.0) == some .gt
#guard (ofNat 5).partialCompareAbsFloat (-5.0) == some .eq
#guard (ofNat (2 ^ 1000)).partialCompareAbsFloat (-inf) == some .lt
#guard (ofNat 5).partialCompareAbsFloat nan == none
#guard (ofNat 5).eqAbsFloat (-5.0)
#guard (ofNat 5).eqAbsFloat 5.0
#guard !(ofNat 5).eqAbsFloat (-5.5)
#guard (0 : AzNat).eqAbsFloat (-0.0)
#guard !(ofNat 5).eqAbsFloat nan

-- The same for `Float32`.
#guard (ofNat 5).partialCompareFloat32 5.0 == some .eq
#guard (ofNat 5).partialCompareFloat32 4.5 == some .gt
#guard (ofNat 5).partialCompareFloat32 (-7.0) == some .gt
#guard (ofNat (2 ^ 128)).partialCompareFloat32 inf32 == some .lt
#guard (ofNat (2 ^ 127)).partialCompareFloat32 1.7014118e38 == some .eq
#guard (ofNat 5).partialCompareFloat32 nan32 == none
#guard (ofNat 16777217).partialCompareFloat32 16777217.0 == some .gt
#guard (ofNat 5).beqFloat32 5.0
#guard !(ofNat 5).beqFloat32 nan32
#guard (ofNat 5).partialCompareAbsFloat32 (-7.0) == some .lt
#guard (ofNat 5).eqAbsFloat32 (-5.0)
#guard !(ofNat 5).eqAbsFloat32 nan32

end Azurite.AzNat
