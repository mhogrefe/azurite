/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Div

namespace Azurite

#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "1/2" <*> AzRat.parse "3/4") == some "2/3"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "-2/3" <*> AzRat.parse "-4/9") == some "3/2"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "-2/3" <*> AzRat.parse "4/9") == some "-3/2"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "5/7" <*> AzRat.parse "5/7") == some "1"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "5" <*> AzRat.parse "0") == some "0"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "0" <*> AzRat.parse "5") == some "0"
#guard ((fun a b => AzRat.toString (a / b)) <$> AzRat.parse "6/35" <*> AzRat.parse "9/55") == some "22/21"

end Azurite
