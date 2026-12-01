/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Shift

namespace Azurite

#guard ((fun (q : AzRat) => AzRat.toString (q <<< 2)) <$> AzRat.parse "3/8") == some "3/2"
#guard ((fun (q : AzRat) => AzRat.toString (q <<< 5)) <$> AzRat.parse "3/8") == some "12"
#guard ((fun (q : AzRat) => AzRat.toString (q <<< 1)) <$> AzRat.parse "5/3") == some "10/3"
#guard ((fun (q : AzRat) => AzRat.toString (q <<< 3)) <$> AzRat.parse "-3/8") == some "-3"
#guard ((fun (q : AzRat) => AzRat.toString (q <<< 4)) <$> AzRat.parse "0") == some "0"
#guard ((fun (q : AzRat) => AzRat.toString (q >>> 2)) <$> AzRat.parse "12/5") == some "3/5"
#guard ((fun (q : AzRat) => AzRat.toString (q >>> 1)) <$> AzRat.parse "3/5") == some "3/10"
#guard ((fun (q : AzRat) => AzRat.toString (q >>> 5)) <$> AzRat.parse "8") == some "1/4"
#guard ((fun (q : AzRat) => AzRat.toString (q >>> 3)) <$> AzRat.parse "-12/5") == some "-3/10"
#guard ((fun (q : AzRat) => AzRat.toString (q >>> 3)) <$> AzRat.parse "0") == some "0"

end Azurite
