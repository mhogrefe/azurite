/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Pow

namespace Azurite

#guard ((fun q => AzRat.toString (AzRat.pow q 3)) <$> AzRat.parse "-2/3") == some "-8/27"
#guard ((fun q => AzRat.toString (AzRat.pow q 2)) <$> AzRat.parse "-2/3") == some "4/9"
#guard ((fun q => AzRat.toString (AzRat.pow q 0)) <$> AzRat.parse "5/7") == some "1"
#guard ((fun q => AzRat.toString (AzRat.pow q 5)) <$> AzRat.parse "0") == some "0"
#guard ((fun q => AzRat.toString (AzRat.pow q 0)) <$> AzRat.parse "0") == some "1"
#guard ((fun q => AzRat.toString (AzRat.pow q 10)) <$> AzRat.parse "2") == some "1024"
#guard ((fun q => AzRat.toString (AzRat.zpow q (-2))) <$> AzRat.parse "2/3") == some "9/4"
#guard ((fun q => AzRat.toString (AzRat.zpow q (-3))) <$> AzRat.parse "-1/2") == some "-8"
#guard ((fun q => AzRat.toString (AzRat.zpow q (-2))) <$> AzRat.parse "-1/2") == some "4"
#guard ((fun q => AzRat.toString (AzRat.zpow q (-1))) <$> AzRat.parse "0") == some "0"
#guard ((fun q => AzRat.toString (AzRat.zpow q (-1))) <$> AzRat.parse "5") == some "1/5"
#guard ((fun q => AzRat.toString (AzRat.zpow q 2)) <$> AzRat.parse "7/3") == some "49/9"
#guard ((fun q => AzRat.toString (AzRat.zpow q 0)) <$> AzRat.parse "-3/4") == some "1"

end Azurite
