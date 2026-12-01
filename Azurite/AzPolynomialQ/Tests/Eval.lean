/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolynomialQ.Eval

namespace Azurite

-- P = 3x²+2x+1, eval at 5/2 = 75/4 + 5 + 1 = 99/4
#guard AzPolynomialQ.eval ⟨#[1, 2, 3], 1, by omega, by simp, by simp [listIntGcd]⟩ (5/2) == 99/4

-- P = 1 + (1/2)x + (1/3)x² = numerators #[6,3,2]/denom 6, eval at 6 = 16
#guard AzPolynomialQ.eval ⟨#[6, 3, 2], 6, by omega, by simp, by simp [listIntGcd]⟩ 6 == 16

-- x²+1 at 3 = 10
#guard AzPolynomialQ.eval ⟨#[1, 0, 1], 1, by omega, by simp, by simp [listIntGcd]⟩ 3 == 10

-- Zero poly at anything = 0
#guard AzPolynomialQ.eval ⟨#[], 1, by omega, by simp, by simp [listIntGcd]⟩ 42 == 0

-- (1/2)x + 1 at 6 = 4
#guard AzPolynomialQ.eval ⟨#[2, 1], 2, by omega, by simp, by simp [listIntGcd]⟩ 6 == 4

end Azurite
