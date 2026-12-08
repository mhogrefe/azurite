/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.MathString
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

/-! `#guard` tests for the LaTeX and Typst strings of `AzNat`. -/

#guard toLatexString (0 : AzNat) == "0"
#guard toTypstString (0 : AzNat) == "0"
#guard toLatexString (AzNat.parse "123").get! == "123"
#guard toTypstString (AzNat.parse "123").get! == "123"
#guard toLatexString (AzNat.parse "1000000000000000000000").get! == "1000000000000000000000"
#guard toTypstString (AzNat.parse "1000000000000000000000").get! == "1000000000000000000000"

end Azurite.AzNat
