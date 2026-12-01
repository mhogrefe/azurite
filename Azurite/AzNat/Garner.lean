/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  **Algorithm 2.1.7 at limb level**: Garner's CRT reconstruction with
  preconditioning on `AzNat` — the port of the proven reference
  implementation `Azurite.CP.garner`
  (`Texts/CrandallPomerance/Chapter2/Algorithm_2_1_7.lean`).

  Step 1 (`garnerPrecomp`) computes the triples
  `(m_i, μ_i, c_i = μ_i^(−1) mod m_i)` once per modulus set, the
  inverse via the extended binary GCD (`AzNat.invMod`); step 2
  (`garnerLoop`, the book's reentry point) folds the Garner updates
  `n += ((n_i − n) c_i mod m_i) · μ_i` over the residues — all
  arithmetic limb-level, no divisions after the precomputation
  beyond the `mod m_i` reductions.

  The correctness bridge (`Azurite/AzNat/Equiv/Garner.lean`) proves
  `(garner ms ns).toNat` equal to the reference on positive pairwise
  coprime moduli, so the reference spec transfers: the result is the
  UNIQUE `n < ∏ ms` with `n ≡ n_i (mod m_i)`.
-/
module

public import Azurite.AzNat.InvMod
public import Azurite.AzNat.Div
public import Azurite.AzNat.Sub
public import Azurite.AzNat.Instances
public import Azurite.AzNat.AddMul
public import Azurite.AzNat.ParseBase
public import Azurite.AzNat.ToStringBase

@[expose] public section

namespace Azurite

namespace AzNat

/-- The inner-loop update of step 2 (the book's
`u := ((nᵢ − n) cᵢ) mod mᵢ; n := n + u μᵢ`, underflow-free). -/
def garnerStep (mᵢ μ c nᵢ x : AzNat) : AzNat :=
  addMul x (((nᵢ % mᵢ + (mᵢ - x % mᵢ)) * c) % mᵢ) μ

/-- **Step 1 (precomputation)**: the triples `(m_i, μ_i, c_i)` for
`1 ≤ i < r`, driven by the running product `μ` (initially `m_0`). -/
def garnerPrecomp (μ : AzNat) : List AzNat → List (AzNat × AzNat × AzNat)
  | [] => []
  | mᵢ :: ms => (mᵢ, μ, invMod μ mᵢ) :: garnerPrecomp (μ * mᵢ) ms

/-- **Step 2 (the reentry point)**: fold the Garner updates over the
precomputed triples and the residues. -/
def garnerLoop : AzNat → List (AzNat × AzNat × AzNat) → List AzNat → AzNat
  | x, _, [] => x
  | x, [], _ => x
  | x, (mᵢ, μ, c) :: pre, nᵢ :: ns => garnerLoop (garnerStep mᵢ μ c nᵢ x) pre ns

/-- **Algorithm 2.1.7 (Garner) at limb level**: CRT reconstruction
with preconditioning — the unique `n ∈ [0, M−1]` with
`n ≡ nᵢ (mod mᵢ)`. -/
def garner (ms ns : List AzNat) : AzNat :=
  match ms, ns with
  | m₀ :: ms', n₀ :: ns' =>
    garnerLoop (n₀ % m₀) (garnerPrecomp m₀ ms') ns' % (m₀ :: ms').prod
  | _, _ => 0

end AzNat
end Azurite
