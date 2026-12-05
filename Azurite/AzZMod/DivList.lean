/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzZMod.Basic
public import Azurite.AzInt.ExtendedGcd
public import Azurite.AzInt.Equiv.ExtendedGcd
public import Azurite.AzNat.DivExact
public import Azurite.AzNat.Equiv.DivExact
public import Azurite.AzNat.Equiv.Div.DivMod

@[expose] public section

/-!
## All quotients modulo `m`

Malachite's `mod_div_list`: `AzZMod.divList x y` describes every `q` modulo `m` with
`q y ≡ x`.  With `g = gcd(y, m)` such `q` exist iff `g ∣ x`, and they are then
`start + (m / g) i` for `0 ≤ i < g`, `start` the least one.  The result is
`some (start, m / g, g)`: `start` a residue, the stride and the length naturals (the length
`g` can be as large as `m`, for `y = 0 = x`).

One extended gcd `s y + t m = g`, a divisibility test, two exact divisions
`x' = x / g`, `m' = m / g`, then `start = (s x') mod m'` (`s` is the inverse of `y / g`
modulo `m'`), with `s` first reduced into `[0, m')`.

Correctness: `Equiv/DivList.lean`.
-/

namespace Azurite.AzZMod

variable {m : AzNat}

/-- `(u * x') % (m / g)` is below `m` when `g` is the gcd of `y` and `m ≠ 0`. -/
theorem divList_start_lt [NeZero m.toNat] (y g u x' : AzNat)
    (hg : g.toNat = Nat.gcd y.toNat m.toNat) : (u * x' % m.divExact g).toNat < m.toNat := by
  have hm : 0 < m.toNat := Nat.pos_of_ne_zero (NeZero.ne _)
  have hdvd : g.toNat ∣ m.toNat := hg ▸ Nat.gcd_dvd_right _ _
  have hgpos : 0 < g.toNat := Nat.pos_of_dvd_of_pos hdvd hm
  rw [AzNat.toNat_mod, AzNat.toNat_divExact _ _ hdvd]
  have h1 : 0 < m.toNat / g.toNat := Nat.div_pos (Nat.le_of_dvd hm hdvd) hgpos
  exact lt_of_lt_of_le (Nat.mod_lt _ h1) (Nat.div_le_self _ _)

/-- `s` reduced into `[0, m')` (for `m' ≠ 0`): `|s| mod m'`, negated modulo `m'` when `s < 0`. -/
def cofactorMod (s : AzInt) (m' : AzNat) : AzNat :=
  let a := s.abs % m'
  if s.sign || a.limbs.size = 0 then a else m' - a

/-- `divList` from a gcd `g` of `y` and `m` with a cofactor `s` (`s y ≡ g (mod m)`). -/
def divListWith [NeZero m.toNat] (x y : AzZMod m) (g : AzNat) (s : AzInt)
    (hg : g.toNat = Nat.gcd y.val.toNat m.toNat) : Option (AzZMod m × AzNat × AzNat) :=
  if (x.val % g).limbs.size = 0 then
    let m' := m.divExact g
    let x' := x.val.divExact g
    let u := cofactorMod s m'
    some (⟨u * x' % m', divList_start_lt y.val g u x' hg⟩, m', g)
  else none

/-- **All quotients of `x` by `y` modulo `m`** (Malachite's `mod_div_list`):
`some (start, m / g, g)` with `g = gcd(y, m)`, the quotients being `start + (m / g) i` for
`i < g`; `none` when `g ∤ x` (no quotient). -/
def divList [NeZero m.toNat] (x y : AzZMod m) : Option (AzZMod m × AzNat × AzNat) :=
  let e := AzInt.egcd y.val m
  divListWith x y e.1 e.2.1 (AzInt.egcd_gcd y.val m)

end Azurite.AzZMod
