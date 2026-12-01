/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
  Exhaustive generators for the modular-integer types: `AzZMod m` (general
  modulus) and `AzZModPow2 k` (power-of-two modulus), enumerated as the
  residues in increasing order `0, 1, …, card - 1`, then exhausted.

  Malachite has no modular-integer type in `malachite-base`, so there is no
  doctest to replay; these are the Azurite-native analogues of
  `exhaustive_unsigneds` for the computable coefficient rings — the missing
  ingredient for the chapter's motivating use: streams of polynomials over
  `ZMod p` (coefficient lists via `exhaustive_vecs`, exercised in the
  guards) feeding the factorization algorithms.

  Both types are structures `⟨val : AzNat, isLt : val.toNat < card⟩`, so the
  bounded builder `ofBoundedBijOn` constructs each residue DIRECTLY with its
  canonicity proof — no modular reduction and no reduction lemmas needed:
  injectivity and surjectivity are the `AzNat.toNat/ofNat` round-trips.
  `card` is `m.toNat` (computed from the modulus index) respectively `2 ^ k`,
  carried as `FiniteGenerator` data so the composites (capped fair products,
  fixed-length and all-length vecs) resolve through the finite rail.
-/
module

public import Azurite.ExhaustiveGenerator.ExhaustiveVecs
public import Azurite.AzZMod.Basic
public import Azurite.AzZModPow2.Basic

@[expose] public section

namespace Azurite

/-! ### `AzZMod m` -/

/-- The exhaustive generator for `AzZMod m`: residues `0, 1, …, m - 1` in
increasing order, constructed directly with their canonicity proofs. -/
instance azZModGen (m : AzNat) [NeZero m.toNat] : ExhaustiveGenerator (AzZMod m) :=
  ExhaustiveGenerator.ofBoundedBijOn m.toNat
    (fun n h => ⟨AzNat.ofNat n, by rw [AzNat.toNat_ofNat]; exact h⟩)
    (fun i j _ _ hij => by
      have := congrArg (fun a : AzZMod m => a.val.toNat) hij
      simpa [AzNat.toNat_ofNat] using this)
    (fun a => ⟨a.val.toNat, a.isLt, by
      apply AzZMod.ext
      show AzNat.ofNat a.val.toNat = a.val
      exact AzNat.ofNat_toNat a.val⟩)

/-- `AzZMod m` is finite with `card = m.toNat`. -/
instance (m : AzNat) [NeZero m.toNat] : FiniteGenerator (AzZMod m) :=
  .ofBoundedBijOn (azZModGen m) m.toNat rfl

/-! ### `AzZModPow2 k` -/

/-- The exhaustive generator for `AzZModPow2 k`: residues `0, 1, …, 2^k - 1`
in increasing order, constructed directly with their canonicity proofs. -/
instance azZModPow2Gen (k : ℕ) : ExhaustiveGenerator (AzZModPow2 k) :=
  ExhaustiveGenerator.ofBoundedBijOn (2 ^ k)
    (fun n h => ⟨AzNat.ofNat n, by rw [AzNat.toNat_ofNat]; exact h⟩)
    (fun i j _ _ hij => by
      have := congrArg (fun a : AzZModPow2 k => a.val.toNat) hij
      simpa [AzNat.toNat_ofNat] using this)
    (fun a => ⟨a.val.toNat, a.isLt, by
      apply AzZModPow2.ext
      show AzNat.ofNat a.val.toNat = a.val
      exact AzNat.ofNat_toNat a.val⟩)

/-- `AzZModPow2 k` is finite with `card = 2 ^ k`. -/
instance (k : ℕ) : FiniteGenerator (AzZModPow2 k) :=
  .ofBoundedBijOn (azZModPow2Gen k) (2 ^ k) rfl

/-! ### Guards

The base enumerations, the finite caps, and — the point of the exercise —
the composites: a capped fair pair with an infinite partner, and the fair
all-length vec enumeration of `AzZMod (AzNat.ofNat 3)` coefficient lists (the polynomial
coefficient stream shape). `AzZMod (AzNat.ofNat 3)` has the same cardinality as
`Ordering`, so its all-length table is the `ExhaustiveVecs` guard's table
under `.lt ↦ 0, .eq ↦ 1, .gt ↦ 2` — pinning that the fair machinery depends
only on the cards. -/

open ExhaustiveGenerator

end Azurite
