/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.ShiftRightRound
public import Azurite.AzNat.Sub

/-!
# Rounded shifts of inexact values and shifts by signed counts

* `AzNat.shiftRightRoundWithOrdering n sh mode o` shifts an *inexact* value right with
  rounding. The value `n` stands for an exact value `x` with `compare n x = o`: `x` lies
  just above `n` if `o = .lt`, just below it if `o = .gt`, and `x = n` if `o = .eq`
  (Malachite's `shr_round_with_ordering`). The result is `x / 2^sh` rounded in `mode`, with
  how it compares with `x / 2^sh`. Specified in `Equiv/ShiftRoundWithOrdering.lean` as
  `(4n - o) >> (sh + 2)` rounded.
* `AzNat.shiftLeftRound n i mode` and `AzNat.shiftRightRoundInt n i mode` shift by a signed
  count with rounding (Malachite's `shl_round` / `shr_round` with signed counts).
* `AzNat.shiftLeftInt` / `AzNat.shiftRightInt` shift by a signed count, flooring when the shift
  goes right (Malachite's `<<` / `>>` with signed counts).
-/

@[expose] public section

namespace Azurite

/-- **Rounded right shift of an inexact value** (Malachite's `shr_round_with_ordering`).

`n` stands for an exact value `x` with `compare n x = o`. The result is `x / 2^sh` rounded
in `mode` (on naturals `Down` is `Floor` and `Up` is `Ceiling`), together with how it compares
with `x / 2^sh`. When the shift is exact the returned ordering is `o`.

Malachite panics when `x` is negative, i.e. `n = 0` and `o = .gt`, in `Floor`/`Down`; this
function returns the documented total value `(0, .gt)` there (the least natural, which lies
above `x / 2^sh`). -/
def AzNat.shiftRightRoundWithOrdering (n : AzNat) (sh : Nat) (mode : RoundingMode)
    (o : Ordering) : AzNat × Ordering :=
  match o with
  | .eq => n.shiftRightRound mode sh
  | o =>
    if n.isMultipleOfPow2 sh then
      let q := n.shiftRight sh
      match o, mode with
      | .gt, .Floor | .gt, .Down =>
        if q.limbs.size = 0 then (q, .gt) else (q - 1, .lt)
      | .lt, .Ceiling | .lt, .Up => (q.addUInt64 1, .gt)
      | o, _ => (q, o)
    else if mode = .Nearest ∧ sh ≠ 0 ∧ n.testBit (sh - 1) = true ∧
        n.isMultipleOfPow2 (sh - 1) = true then
      let q := n.shiftRight sh
      if o = .gt then (q, .lt) else (q.addUInt64 1, .gt)
    else n.shiftRightRound mode sh

/-- The `Exact` form of `shiftRightRoundWithOrdering`: `some (n >> sh)` when `o = .eq` and the
shift is exact, `none` where Malachite panics (an inexact value or an inexact shift). -/
def AzNat.shiftRightExactWithOrdering? (n : AzNat) (sh : Nat) (o : Ordering) : Option AzNat :=
  if o = .eq ∧ n.isMultipleOfPow2 sh = true then some (n.shiftRight sh) else none

/-- **Left shift by a signed count, with rounding** (Malachite's `shl_round`): an exact left
shift for `i ≥ 0`, and `n / 2^(-i)` rounded in `mode` otherwise. The ordering compares the
result with `n · 2^i`. -/
def AzNat.shiftLeftRound (n : AzNat) (i : Int) (mode : RoundingMode) : AzNat × Ordering :=
  if 0 ≤ i then (n.shiftLeft i.toNat, .eq) else n.shiftRightRound mode (-i).toNat

/-- **Right shift by a signed count, with rounding** (Malachite's `shr_round` with a signed
count): `n / 2^i` rounded in `mode`, an exact left shift for `i ≤ 0`. -/
def AzNat.shiftRightRoundInt (n : AzNat) (i : Int) (mode : RoundingMode) : AzNat × Ordering :=
  n.shiftLeftRound (-i) mode

/-- Left shift by a signed count (Malachite's `<<` with a signed count): `⌊n · 2^i⌋`. -/
def AzNat.shiftLeftInt (n : AzNat) (i : Int) : AzNat :=
  if 0 ≤ i then n.shiftLeft i.toNat else n.shiftRight (-i).toNat

/-- Right shift by a signed count (Malachite's `>>` with a signed count): `⌊n / 2^i⌋`. -/
def AzNat.shiftRightInt (n : AzNat) (i : Int) : AzNat :=
  n.shiftLeftInt (-i)

end Azurite
