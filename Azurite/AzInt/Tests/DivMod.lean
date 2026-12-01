/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzInt.DivMod

namespace Azurite

section Examples

private def parse (s : String) : AzInt := (AzInt.parse s).get!

-- Euclidean (div / mod): always 0 ≤ r < |b|.
#guard Azurite.AzInt.toString ((parse "7").div (parse "2")) == "3"
#guard Azurite.AzInt.toString ((parse "7").mod (parse "2")) == "1"
#guard Azurite.AzInt.toString ((parse "-7").div (parse "2")) == "-4"
#guard Azurite.AzInt.toString ((parse "-7").mod (parse "2")) == "1"
#guard Azurite.AzInt.toString ((parse "7").div (parse "-2")) == "-3"
#guard Azurite.AzInt.toString ((parse "7").mod (parse "-2")) == "1"
#guard Azurite.AzInt.toString ((parse "-7").div (parse "-2")) == "4"
#guard Azurite.AzInt.toString ((parse "-7").mod (parse "-2")) == "1"
#guard Azurite.AzInt.toString ((parse "8").div (parse "2")) == "4"
#guard Azurite.AzInt.toString ((parse "8").mod (parse "2")) == "0"

-- Floor (fdiv / fmod): r has the sign of b.
#guard Azurite.AzInt.toString ((parse "7").fdiv (parse "2")) == "3"
#guard Azurite.AzInt.toString ((parse "7").fmod (parse "2")) == "1"
#guard Azurite.AzInt.toString ((parse "-7").fdiv (parse "2")) == "-4"
#guard Azurite.AzInt.toString ((parse "-7").fmod (parse "2")) == "1"
#guard Azurite.AzInt.toString ((parse "7").fdiv (parse "-2")) == "-4"
#guard Azurite.AzInt.toString ((parse "7").fmod (parse "-2")) == "-1"
#guard Azurite.AzInt.toString ((parse "-7").fdiv (parse "-2")) == "3"
#guard Azurite.AzInt.toString ((parse "-7").fmod (parse "-2")) == "-1"

-- Division by zero: q = 0, r = a (Lean's convention).
#guard Azurite.AzInt.toString ((parse "7").div (parse "0")) == "0"
#guard Azurite.AzInt.toString ((parse "7").mod (parse "0")) == "7"
#guard Azurite.AzInt.toString ((parse "-7").div (parse "0")) == "0"
#guard Azurite.AzInt.toString ((parse "-7").mod (parse "0")) == "-7"
#guard Azurite.AzInt.toString ((parse "-7").fdiv (parse "0")) == "0"
#guard Azurite.AzInt.toString ((parse "-7").fmod (parse "0")) == "-7"

-- divMod returns (div, mod).
#guard (let (q, r) := (parse "-7").divMod (parse "2")
        (Azurite.AzInt.toString q, Azurite.AzInt.toString r)) == ("-4", "1")

end Examples

end Azurite
