/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GammaNear
public import Azurite.AzBigExpFloat.PolygammaBracket
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## `ψ⁽ᵐ⁾` next to a pole

`ψ⁽ᵐ⁾(d − n) ≈ (−1)ᵐ⁺¹ m!/dᵐ⁺¹` for a tiny `d`, with a relative error of about `|d|ᵐ⁺¹`, as in
`AzBigExpFloat/GammaNear.lean`.  For an even `m` the two sides of the pole nearly cancel in the error, and
its sign is known for a `|d|` below about `(2n + 4)^(−m−1)` only.  The specifications are in
`Equiv/PolygammaNear.lean`.
-/

namespace Azurite.AzBigExpFloat

/-- **`ψ⁽ᵐ⁾` next to the pole `k ≤ 0`**, `m ≥ 1`. -/
def polygammaNearOf (m : Nat) (k : AzInt) (s : Bool) (D L : Nat → Encl) (p : Nat) (mode : RoundingMode) :
    Option (AzBigExpFloat × Ordering) :=
  let E := nearE D
  let n := k.abs.toNat
  let M := m + 1
  let l := n.log2 + 1
  let lM := M.log2 + 1
  let e := M * (E - 1) - (l + lM + 3)
  if (!k.sign || decide (n = 0)) && decide (2 + lM + l + (l + 2) * M ≤ E) && decide (p + nearGuard ≤ e) then
    firstSome? (fun P => nearSigned? (!s && m % 2 == 0) (L P)
      (!s || m % 2 == 1) e P p mode) 3 (p + nearGuard)
  else none

/-- `qⁿ`. -/
def ratPowNat (q : AzRat) : Nat → AzRat
  | 0 => 1
  | n + 1 => ratPowNat q n * q

/-- `ψ⁽ᵐ⁾(x)` for a float `x` next to a negative integer. -/
def polygammaNear? (m : Nat) (x : AzBigExpFloat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (intSplit? x p).bind fun kd =>
    polygammaNearOf m kd.1 kd.2.isNegative (fun _ => Encl.exact kd.2.abs)
      (fun P => Encl.div P (Encl.exact (ofAzNat (AzNat.factorial m))) (Encl.powBin P (Encl.exact kd.2.abs) (m + 1)))
      p mode

/-- `ψ⁽ᵐ⁾(x)` for a rational `x` next to a negative integer. -/
def polygammaRatNear? (m : Nat) (x : AzRat) (p : Nat) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  (ratSplit? x p).bind fun kd => polygammaNearOf m kd.1 (!kd.2.sign) (ratAbsEncl kd.2)
    (fun P => ratNearEncl ((AzNat.factorial m).toAzRat * (ratPowNat (ratAbsVal kd.2) (m + 1))⁻¹) P) p mode

end Azurite.AzBigExpFloat
