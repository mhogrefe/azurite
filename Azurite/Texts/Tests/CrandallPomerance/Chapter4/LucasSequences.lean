/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CrandallPomerance.Chapter4.LucasSequences

/-! Tests of `Azurite.Texts.CrandallPomerance.Chapter4.LucasSequences`. -/

open Polynomial

section Tests

open Azurite.CP

example : lucasU 1 (-1) 10 = 55 := by decide      -- fib 10
example : lucasV 1 (-1) 10 = 123 := by decide     -- Lucas number L₁₀
example : lucasU 3 2 5 = 31 := by decide          -- 2⁵ − 1
example : lucasV 3 2 5 = 33 := by decide          -- 2⁵ + 1
example : lucasU 1 (-1) 8 = 21 := by decide       -- fib 8 = 21 = 3·7

end Tests
