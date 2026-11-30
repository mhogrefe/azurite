/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Prime.LucasLehmerTest

/-! Tests of `Azurite.AzNat.Prime.LucasLehmerTest`. -/

namespace Azurite

namespace AzNat

section Tests

-- the nine Mersenne primes with single- or double-limb `M_p`
#guard lucasLehmerTest 3
#guard lucasLehmerTest 5
#guard lucasLehmerTest 7
#guard lucasLehmerTest 13
#guard lucasLehmerTest 17
#guard lucasLehmerTest 19
#guard lucasLehmerTest 31
#guard lucasLehmerTest 61
#guard lucasLehmerTest 89

-- composite Mersenne numbers with prime exponent are rejected
#guard !lucasLehmerTest 11    -- 2047 = 23 · 89
#guard !lucasLehmerTest 23    -- 8388607 = 47 · 178481
#guard !lucasLehmerTest 29    -- 536870911 = 233 · 1103 · 2089
#guard !lucasLehmerTest 37
#guard !lucasLehmerTest 41
#guard !lucasLehmerTest 43
#guard !lucasLehmerTest 47
#guard !lucasLehmerTest 53
#guard !lucasLehmerTest 59

end Tests

end AzNat

end Azurite
