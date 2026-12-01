/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.MulModPow2.Dispatch
public import Azurite.AzNat.Equiv.MulModPow2.Schoolbook
public import Azurite.AzNat.Equiv.MulModPow2.Karatsuba
public import Azurite.AzNat.Equiv.MulModPow2.ToomCook3

@[expose] public section

/-!
## Correctness of `AzNat.mulDispatchModPow2`

Every dispatch branch agrees with `(a.toNat * b.toNat) % 2 ^ k`.
-/

namespace Azurite.AzNat

theorem toNat_mulDispatchModPow2 (a b : AzNat) (k : Nat) :
    (mulDispatchModPow2 a b k).toNat = (a.toNat * b.toNat) % 2 ^ k := by
  unfold mulDispatchModPow2
  split
  · exact toNat_mulSchoolbookModPow2 a b k
  · split
    · exact toNat_mulKaratsubaModPow2 _ a b k
    · exact toNat_mulToomCook3ModPow2 _ _ a b k

end Azurite.AzNat
