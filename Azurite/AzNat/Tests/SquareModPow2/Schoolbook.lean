/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.SquareModPow2.Schoolbook

/-! Tests of `Azurite.AzNat.SquareModPow2.Schoolbook`. -/

section Tests

open Azurite Azurite.AzNat

private def parse (s : String) : AzNat := (AzNat.parse s).get!

#guard (squareSchoolbookModPow2 (parse "7") 4).toNat == 49 % 16
#guard (squareSchoolbookModPow2 (parse "255") 8).toNat == 65025 % 256
#guard (squareSchoolbookModPow2 (parse "255") 16).toNat == 65025
#guard (squareSchoolbookModPow2 (parse "0") 32).toNat == 0
#guard (squareSchoolbookModPow2 (parse "123456789012345678901234567890") 200).toNat ==
  (123456789012345678901234567890 ^ 2) % (2 ^ 200)

end Tests
