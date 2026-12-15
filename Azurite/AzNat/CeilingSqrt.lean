/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SqrtRem
public import Azurite.AzNat.Add

/-!
# Ceiling and checked square roots

`ceilingSqrt n = ⌈√n⌉` and `checkedSqrt n = some r` exactly when `r² = n` (Malachite's
`ceiling_sqrt` and `checked_sqrt`), both from one `sqrtRem`.
-/

@[expose] public section

namespace Azurite.AzNat

/-- **Ceiling square root** (Malachite's `ceiling_sqrt`): `⌈√n⌉`. -/
def ceilingSqrt (n : AzNat) : AzNat :=
  let sr := sqrtRem n
  if sr.2.limbs.size = 0 then sr.1 else sr.1.addUInt64 1

/-- **Checked square root** (Malachite's `checked_sqrt`): `some r` exactly when `r² = n`. -/
def checkedSqrt (n : AzNat) : Option AzNat :=
  let sr := sqrtRem n
  if sr.2.limbs.size = 0 then some sr.1 else none

end Azurite.AzNat
