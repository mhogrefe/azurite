/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.BlockRem

namespace Azurite.AzNat

#guard blockRemsLimb 7 (by decide) (fun r _ => r) 1 0 3 #[10, 20, 30] == #[3, 6, 2]
#guard blockRemsLimb 7 (by decide) (fun r _ => r) 1 1 3 #[10, 20, 30] == #[6, 2, 0]
#guard blockRemsLimb 1000003 (by decide) (fun r _ => r.toNat) 2 0 3
    (ofNat (123456789 + 2 ^ 128 * (2 ^ 100 + 17) + 2 ^ 256 * 999)).limbs
  == #[123456789 % 1000003, (2 ^ 100 + 17) % 1000003, 999]
#guard blockRemsLimb 1000003 (by decide) (fun r _ => r.toNat) 2 1 2
    (ofNat (123456789 + 2 ^ 64 * (2 ^ 100 + 17) + 2 ^ 192 * 999)).limbs
  == #[(2 ^ 100 + 17) % 1000003, 999]
#guard blockRemsLimb 5 (by decide) (fun r _ => r) 3 0 0 #[10, 20, 30] == #[]

end Azurite.AzNat
