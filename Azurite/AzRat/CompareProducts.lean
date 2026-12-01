/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzRat.CompareProduct
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
## Comparing two products of rationals without multiplying

`compareProducts w x y z` compares `w · x` with `y · z`.  With `w = ±nw/dw` and so on, the signs
settle every case except nonzero products of the same sign, where the magnitudes compare as
`nw · nx · dy · dz` against `ny · nz · dw · dx`.  As in `compareProduct`, that comparison of two
four-factor products (`compareProductsMag`) multiplies only as a last resort: the bit lengths
with a surplus of four bits (eight constant-time bit counts, before any comparison of limbs),
then three factorwise screens (`screen4`) — `|w|, |x| ≤ 1` against `|y|, |z| ≥ 1` or the
reverse, then the pairings matching `w` with `y` and `x` with `z`, and `w` with `z` and `x` with
`y` — and finally the products `nw · nx`, `dw · dx`, `ny · nz`, `dy · dz` handed to
`AzNat.compareProducts`, whose own screens may still avoid the last two multiplications.
Neither `w · x` nor `y · z` is formed or reduced.

Correctness: `Equiv/CompareProducts.lean` (`compareProducts_eq`).
-/

namespace Azurite.AzRat

/-- Four factorwise comparisons decide a comparison of products when they all point one way
(equalities allowed). -/
def screen4 (o₁ o₂ o₃ o₄ : Ordering) : Option Ordering :=
  if o₁ ≠ .gt ∧ o₂ ≠ .gt ∧ o₃ ≠ .gt ∧ o₄ ≠ .gt then
    some (if o₁ = .eq ∧ o₂ = .eq ∧ o₃ = .eq ∧ o₄ = .eq then .eq else .lt)
  else if o₁ ≠ .lt ∧ o₂ ≠ .lt ∧ o₃ ≠ .lt ∧ o₄ ≠ .lt then some .gt
  else none

/-- Compare `nw · nx · dy · dz` with `ny · nz · dw · dx` (all positive), multiplying only as a
last resort. -/
def compareProductsMag (nw dw nx dx ny dy nz dz : AzNat) : Ordering :=
  let s₁ := nw.size + nx.size + dy.size + dz.size
  let s₂ := ny.size + nz.size + dw.size + dx.size
  if s₂ + 4 ≤ s₁ then .gt
  else if s₁ + 4 ≤ s₂ then .lt
  else
  match screen4 (AzNat.compare nw dw) (AzNat.compare nx dx) (AzNat.compare dy ny)
      (AzNat.compare dz nz) with
  | some o => o
  | none =>
  match screen4 (AzNat.compare nw ny) (AzNat.compare nx nz) (AzNat.compare dy dw)
      (AzNat.compare dz dx) with
  | some o => o
  | none =>
  match screen4 (AzNat.compare nw nz) (AzNat.compare nx ny) (AzNat.compare dy dx)
      (AzNat.compare dz dw) with
  | some o => o
  | none => AzNat.compareProducts (nw * nx) (dy * dz) (ny * nz) (dw * dx)

/-- **Compare `w · x` with `y · z`**, multiplying only as a last resort. -/
def compareProducts (w x y z : AzRat) : Ordering :=
  if w.num = 0 ∨ x.num = 0 then
    if y.num = 0 ∨ z.num = 0 then .eq else if y.sign == z.sign then .lt else .gt
  else if y.num = 0 ∨ z.num = 0 then (if w.sign == x.sign then .gt else .lt)
  else if w.sign == x.sign then
    if y.sign == z.sign then compareProductsMag w.num w.den x.num x.den y.num y.den z.num z.den
    else .gt
  else if y.sign == z.sign then .lt
  else (compareProductsMag w.num w.den x.num x.den y.num y.den z.num z.den).swap

end Azurite.AzRat

/-! ### Tests -/
