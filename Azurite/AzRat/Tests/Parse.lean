/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Parse

namespace Azurite

#guard AzRat.parse "0" = some 0
#guard (AzRat.parse "4").isSome
#guard (AzRat.toString <$> AzRat.parse "4") = some "4"
#guard (AzRat.toString <$> AzRat.parse "1/3") = some "1/3"
#guard (AzRat.toString <$> AzRat.parse "-1/3") = some "-1/3"
#guard (AzRat.toString <$> AzRat.parse "2/4") = some "1/2"   -- permissive: reduces
#guard (AzRat.toString <$> AzRat.parse "0/7") = some "0"     -- permissive: canonicalizes zero
#guard AzRat.parse "5/0" = some 0                            -- mkRat convention

-- Sanity checks.

#guard AzRat.parse "1/-2" = none
#guard AzRat.parse "-0" = none
#guard AzRat.parse "-0/3" = none
#guard AzRat.parse "" = none
#guard AzRat.parse "1/" = none
#guard AzRat.parse "/3" = none
#guard AzRat.parse "1/2/3" = none

end Azurite
