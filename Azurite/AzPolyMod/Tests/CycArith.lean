/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzPolyMod.CycArith
import Mathlib.Tactic.NormNum

namespace Azurite

namespace AzPolyMod

/-- An element of `CycT n p k` with coefficients `(s + 7 i² + 3 i) · u` (dense, full size). -/
private def elt (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (s : ℕ) (u : AzNat) :
    CycT n p k :=
  ofCoeffFn ((p - 1) * p ^ (k - 1)) fun i =>
    AzZMod.ofAzNat n (AzNat.ofNat (s + 7 * i * i + 3 * i) * u)

/-- `cycMul` and `cycSquare` (one-pass reduction) against the ring operations. -/
private def chk (n : AzNat) (p k : ℕ) [Fact (1 < n.toNat)] (u : AzNat) : Bool :=
  let a := elt n p k 5 u
  let b := elt n p k 11 (u + 1)
  cycMul n p k a b == a * b && cycSquare n p k a == a * a

private instance : Fact (1 < (AzNat.ofNat 101).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; norm_num⟩
private instance : Fact (1 < (AzNat.ofNat (2 ^ 64 - 59)).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; norm_num⟩
private instance : Fact (1 < (AzNat.ofNat (10 ^ 40 + 121)).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; norm_num⟩
private instance : Fact (1 < (AzNat.ofNat (2 ^ 200 + 235)).toNat) :=
  ⟨by rw [AzNat.toNat_ofNat]; norm_num⟩

-- one-limb, two-limb and four-limb moduli; `p^k` with `P = 1` and with `P > 1`
#guard chk (AzNat.ofNat 101) 3 1 (AzNat.ofNat 99)
#guard chk (AzNat.ofNat 101) 2 4 (AzNat.ofNat 100)
#guard chk (AzNat.ofNat 101) 3 3 (AzNat.ofNat 77)
#guard chk (AzNat.ofNat (2 ^ 64 - 59)) 7 1 (AzNat.ofNat (2 ^ 64 - 60))
#guard chk (AzNat.ofNat (2 ^ 64 - 59)) 2 3 (AzNat.ofNat (2 ^ 63))
#guard chk (AzNat.ofNat (10 ^ 40 + 121)) 13 1 (AzNat.ofNat (10 ^ 40))
#guard chk (AzNat.ofNat (10 ^ 40 + 121)) 3 2 (AzNat.ofNat (3 ^ 80))
#guard chk (AzNat.ofNat (2 ^ 200 + 235)) 5 2 (AzNat.ofNat (2 ^ 200 + 234))
#guard chk (AzNat.ofNat (2 ^ 200 + 235)) 2 5 (AzNat.ofNat (3 ^ 120))

end AzPolyMod

end Azurite
