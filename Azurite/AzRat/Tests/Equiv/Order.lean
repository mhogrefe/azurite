/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Equiv.Order

namespace Azurite

#guard ((fun a b => decide (a < b)) <$> AzRat.parse "1/3" <*> AzRat.parse "1/2") == some true
#guard ((fun a b => decide (a ≤ b)) <$> AzRat.parse "-1/2" <*> AzRat.parse "-2/3") == some false
#guard ((fun a b => decide (a ≤ b)) <$> AzRat.parse "2/4" <*> AzRat.parse "1/2") == some true
#guard ((fun a b => AzRat.toString (max a b)) <$> AzRat.parse "2/3" <*> AzRat.parse "3/4") == some "3/4"
#guard ((fun a b => AzRat.toString (min a b)) <$> AzRat.parse "-2/3" <*> AzRat.parse "-3/4") == some "-3/4"

end Azurite
