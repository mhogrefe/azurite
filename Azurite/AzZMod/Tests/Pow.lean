/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzZMod.Pow

/-! Tests of `Azurite.AzZMod.Pow`. -/

section Tests

open Azurite Azurite.AzZMod

-- `3^4 = 81 ≡ 4 (mod 7)`, `2^10 = 1024 ≡ 24 (mod 1000)`, `7^0 = 1`.
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 7) 3).pow 4) == "4"
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 1000) 2).pow 10) == "24"
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 1000) 7).pow 0) == "1"
-- `123^5 mod 1000`: `123^5 = 28153056843`, `≡ 843`.
#guard Azurite.AzZMod.toString ((AzZMod.ofNat (AzNat.ofNat 1000) 123).pow 5) == "843"

-- Montgomery form (odd modulus, long exponent) against the plain sliding window.
#guard (List.range 40).all fun i =>
  let m := AzNat.pow (AzNat.ofNat 3) (20 + 13 * i) + AzNat.ofNat (2 * i)
  if h : m.toNat ≠ 0 then
    haveI : NeZero m.toNat := ⟨h⟩
    let a := AzZMod.ofAzNat m (AzNat.pow (AzNat.ofNat 7) (11 * i + 5))
    let e := AzNat.pow (AzNat.ofNat 5) (17 + i)
    AzZMod.powAzNatFast a e == Azurite.slidingWindowPowAzNat a e
      && AzZMod.powFast a (2 ^ 40 + 12345 * i) == Azurite.slidingWindowPow a (2 ^ 40 + 12345 * i)
  else false

end Tests
