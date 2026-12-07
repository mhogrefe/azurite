/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Garner
public import Azurite.AzNat.CompareDouble
public import Azurite.AzInt.Add

@[expose] public section

/-!
# The balanced CRT representative

`AzNat.garnerBalanced ms ns` (Malachite's `MultiCrt::apply_balanced`) is the unique integer `x`
with `−P/2 < x ≤ P/2`, `P = ∏ mᵢ`, and `x ≡ nᵢ (mod mᵢ)` for every `i`, on positive, pairwise
coprime moduli. It runs Garner's algorithm (`AzNat.garner`), which gives the representative
`g ∈ [0, P)`, and then `balanceBelow g P`: `g` if `2g ≤ P`, otherwise `g − P`. The comparison of
`2g` with `P` is `AzNat.cmpDouble`, without forming `2g`; the product `P` is computed once and
shared with Garner's final reduction.

Correctness (`Equiv/GarnerBalanced.lean`): `toInt_garnerBalanced`, `garnerBalanced_bounds`,
`garnerBalanced_modEq`, and uniqueness `eq_garnerBalanced_of_modEq`.
-/

namespace Azurite.AzNat

/-- The balanced form of `x ∈ [0, P)`: `x` if `2x ≤ P`, otherwise `x − P`. -/
def balanceBelow (x P : AzNat) : AzInt :=
  match cmpDouble P x with
  | .lt => AzInt.mkNorm false (P - x)
  | _ => AzInt.mkNorm true x

/-- **The balanced CRT representative** (Malachite's `MultiCrt::apply_balanced`): the unique
`x ∈ (−P/2, P/2]`, `P = ∏ mᵢ`, with `x ≡ nᵢ (mod mᵢ)`. -/
def garnerBalanced (ms ns : List AzNat) : AzInt :=
  match ms, ns with
  | m₀ :: ms', n₀ :: ns' =>
    let P := (m₀ :: ms').prod
    balanceBelow (garnerLoop (n₀ % m₀) (garnerPrecomp m₀ ms') ns' % P) P
  | _, _ => 0

end Azurite.AzNat
