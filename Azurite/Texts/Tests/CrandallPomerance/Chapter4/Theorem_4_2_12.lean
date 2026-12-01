/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CrandallPomerance.Chapter4.Theorem_4_2_12

namespace Azurite

namespace CP

section StepAccessors

variable {σ : LenstraState}

end StepAccessors

section ChainSpec

variable {s a₁ : ℕ} {c₁ : ℤ}

end ChainSpec

section Walk

variable {s : ℕ} {A B : ℕ → ℤ} {t : ℕ}

end Walk

section Bridge

variable {s a₁ : ℕ} {c₁ : ℤ}

end Bridge

section AlgorithmSpec

section AlgorithmExample

-- the divisors of `91` congruent to `2 (mod 5)`: exactly `7`
#guard 7 ∈ lenstraDivisors 91 2 5 3
#guard 13 ∉ lenstraDivisors 91 2 5 3
#guard 1 ∉ lenstraDivisors 91 2 5 3

-- the `(n, r, s) = (50, 1, 4)` instance on which the book's PRINTED
-- algorithm loses the divisor `5` to its strict window: the corrected
-- algorithm finds all three divisors `≡ 1 (mod 4)`
#guard 1 ∈ lenstraDivisors 50 1 4 1
#guard 5 ∈ lenstraDivisors 50 1 4 1
#guard 25 ∈ lenstraDivisors 50 1 4 1
#guard 2 ∉ lenstraDivisors 50 1 4 1
#guard 10 ∉ lenstraDivisors 50 1 4 1

-- a bigger instance: `1001 = 7·11·13`, divisors `≡ 1 (mod 10)`
-- (`rs = 1`): exactly `1, 11, 91, 1001`
#guard 1 ∈ lenstraDivisors 1001 1 10 1
#guard 11 ∈ lenstraDivisors 1001 1 10 1
#guard 91 ∈ lenstraDivisors 1001 1 10 1
#guard 1001 ∈ lenstraDivisors 1001 1 10 1
#guard 7 ∉ lenstraDivisors 1001 1 10 1
#guard 13 ∉ lenstraDivisors 1001 1 10 1

end AlgorithmExample

end AlgorithmSpec

end CP

end Azurite
