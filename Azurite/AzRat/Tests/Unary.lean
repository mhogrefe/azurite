/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzRat.Unary

namespace Azurite

#guard ((fun q => AzRat.toString (-q)) <$> AzRat.parse "1/3") == some "-1/3"
#guard ((fun q => AzRat.toString (-q)) <$> AzRat.parse "-1/3") == some "1/3"
#guard ((fun q => AzRat.toString (-q)) <$> AzRat.parse "0") == some "0"
#guard ((fun q => AzRat.toString q.abs) <$> AzRat.parse "-2/9") == some "2/9"
#guard ((fun q => AzRat.toString q.abs) <$> AzRat.parse "4") == some "4"
#guard ((fun q => AzRat.toString q.abs) <$> AzRat.parse "0") == some "0"
#guard ((fun q => AzRat.toString q⁻¹) <$> AzRat.parse "-2/3") == some "-3/2"
#guard ((fun q => AzRat.toString q⁻¹) <$> AzRat.parse "5") == some "1/5"
#guard ((fun q => AzRat.toString q⁻¹) <$> AzRat.parse "1/5") == some "5"
#guard ((fun q => AzRat.toString q⁻¹) <$> AzRat.parse "0") == some "0"

end Azurite
