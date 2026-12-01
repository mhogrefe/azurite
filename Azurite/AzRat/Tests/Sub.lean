/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Sub

namespace Azurite

#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "1/2" <*> AzRat.parse "1/3") == some "1/6"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "1/3" <*> AzRat.parse "1/2") == some "-1/6"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "1/6" <*> AzRat.parse "-1/10") == some "4/15"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "2/3" <*> AzRat.parse "1/6") == some "1/2"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "-1/2" <*> AzRat.parse "1/3") == some "-5/6"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "1/2" <*> AzRat.parse "1/2") == some "0"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "5/6" <*> AzRat.parse "-1/6") == some "1"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "0" <*> AzRat.parse "3/7") == some "-3/7"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "3/7" <*> AzRat.parse "0") == some "3/7"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "3" <*> AzRat.parse "3") == some "0"
#guard ((fun a b => AzRat.toString (a - b)) <$> AzRat.parse "-1/6" <*> AzRat.parse "-1/10") == some "-1/15"

end Azurite
