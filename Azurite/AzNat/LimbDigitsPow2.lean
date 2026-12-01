/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.GetBits
public import Azurite.AzNat.OfLimbs
public import Azurite.UInt64.Digits

@[expose] public section

namespace Azurite

/-- `n.limbDigitsPow2 k` returns the base-`2^k` digits of `n`, LSB-first,
    with trailing zeros trimmed (matching `Nat.digits (2^k) n.toNat`).
    Intended for `k ∈ [1, 64]`.

    Dispatches on the relationship between `k` and the limb width `64`:

    * `k = 64`: each limb is one digit. The `AzNat` invariant
      `back? ≠ some 0` ensures the limb array already has no trailing
      zeros, so we return it unchanged.
    * `k | 64` with `k < 64` (i.e., `k ∈ {1, 2, 4, 8, 16, 32}`): digits
      fit inside limbs, so each limb produces exactly `64 / k` digits via
      `UInt64.digitsPow2` (zero-padded to that width, since `digitsPow2`
      trims trailing zeros within a single limb). The concatenated result
      is then trimmed once at the end.
    * `k ∤ 64` with `k ∈ [1, 63]`: digits span limb boundaries; each digit
      is read via `AzNat.getBitsAsLimb`, then trimmed at the end.
    * Other `k` (zero or above 64): returns `#[]`. -/
def AzNat.limbDigitsPow2 (k : Nat) (n : AzNat) : Array UInt64 :=
  if k = 64 then
    n.limbs
  else if _h1 : 1 ≤ k ∧ k < 64 ∧ 64 % k = 0 then
    let perLimb := 64 / k
    let raw := n.limbs.foldl (init := (#[] : Array UInt64)) fun acc l =>
      let d := UInt64.digitsPow2 k l
      let padded :=
        if d.size < perLimb then d ++ Array.replicate (perLimb - d.size) (0 : UInt64)
        else d
      acc ++ padded
    AzNat.trimTrailingZeros raw
  else if h2 : 1 ≤ k ∧ k < 64 then
    let totalBits := n.limbs.size * 64
    let numDigits := (totalBits + k - 1) / k
    let raw := Array.ofFn (n := numDigits) fun i =>
      n.getBitsAsLimb (i.val * k) (i.val * k + k) (by have := h2.2; omega)
    AzNat.trimTrailingZeros raw
  else
    #[]

-- Sanity checks.

end Azurite
