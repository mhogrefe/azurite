/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.Texts.CrandallPomerance.Chapter4.Theorem_4_1_2

/-! Tests of `Azurite.Texts.CrandallPomerance.Chapter4.Theorem_4_1_2`. -/

section Tests

open Azurite.CP

example : (Nat.fermatNumber 1).Prime :=
  (theorem_4_1_2 (by norm_num)).mpr (by decide)

example : (Nat.fermatNumber 2).Prime :=
  (theorem_4_1_2 (by norm_num)).mpr (by decide)

end Tests
