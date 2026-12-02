/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.DivRound
public import Azurite.AzNat.ShiftRightRound
public import Azurite.AzNat.Sub
public import Azurite.AzNat.Add
public import Azurite.AzNat.TestBit
public import Azurite.AzNat.IsMultipleOfPow2
public import Azurite.AzNat.Pow2

@[expose] public section

/-!
# Rounding to a multiple

Malachite's `round_to_multiple` and `round_to_multiple_of_power_of_2`, each returning the
`Ordering` of the result against `x`.

* `roundToMultiple x y mode`: the multiple of `y` that `x` rounds to in `mode`, i.e.
  `y · (x.divRound y mode).1` (`roundToMultiple_eq`).  One division with remainder `r`, then
  `x - r` (down) or `x - r + y` (up): no multiplication.  The only multiple of `0` is `0`, so
  `y = 0` gives `0` in every mode (Malachite panics for `Up`/`Ceiling` when `x > 0`), with
  its true `Ordering` against `x`.
* `roundToMultipleOfPowerOf2 x k mode`: `(x.shiftRightRound mode k).1 · 2^k`
  (`roundToMultipleOfPowerOf2_eq`), computed on the low bits only: the bits below `k` cleared,
  then `2^k` added by a short carry when rounding up.  The decision reads bits `k − 1` and `k`
  and whether the bits below `k − 1` are zero.

Correctness: `Equiv/RoundToMultiple.lean`.
-/

namespace Azurite.AzNat

/-- `x` rounded to a multiple of `y` in `mode`, with the `Ordering` of the result against `x`. -/
def roundToMultiple (x y : AzNat) (mode : RoundingMode) : AzNat × Ordering :=
  if y.limbs.size = 0 then (0, if x.limbs.size = 0 then .eq else .lt)
  else
    let qr := x.divMod y
    let down := x - qr.2
    if qr.2.limbs.size = 0 then (x, .eq)
    else
      match mode with
      | .Floor | .Down => (down, .lt)
      | .Ceiling | .Up => (down + y, .gt)
      | .Nearest =>
        match cmpDouble y qr.2 with
        | .lt => (down + y, .gt)
        | .gt => (down, .lt)
        | .eq => if qr.1.isOdd then (down + y, .gt) else (down, .lt)

/-- `a` with limbs `0, …, q - 1` set to zero: a tail-recursive loop, in place when `a` is not
shared (otherwise after one copy). -/
def zeroLowLimbs (a : Array UInt64) (q : Nat) : Array UInt64 := go a 0
where
  /-- Zero limbs `i, …, q - 1`. -/
  go (a : Array UInt64) (i : Nat) : Array UInt64 :=
    if i < q then go (a.setIfInBounds i 0) (i + 1) else a
  termination_by q - i

theorem zeroLowLimbs.go_size (q : Nat) (a : Array UInt64) (i : Nat) :
    (zeroLowLimbs.go q a i).size = a.size := by
  induction h : q - i generalizing a i with
  | zero => rw [zeroLowLimbs.go]; simp [show ¬ i < q by omega]
  | succ m ih =>
    rw [zeroLowLimbs.go]; simp only [show i < q by omega, ↓reduceIte]
    rw [ih _ _ (by omega), Array.size_setIfInBounds]

/-- The limbs of `x` with the bits below `k` cleared (`k / 64 < x.size`): limbs below `k / 64`
zero, limb `k / 64` masked by a shift down and up.  When most limbs are cleared (`k / 64` at
least three quarters of the size) a fresh array is built (zeros, the masked limb, a copy of the
limbs above); otherwise the low limbs are zeroed by a loop (`zeroLowLimbs`).  Timed. -/
def clearedLimbs (x : Array UInt64) (k : Nat) (h : k / 64 < x.size) : Array UInt64 :=
  let m := (x[k / 64] >>> (k % 64).toUInt64) <<< (k % 64).toUInt64
  if 3 * x.size ≤ 4 * (k / 64) then
    (Array.replicate (k / 64) 0).push m ++ x.extract (k / 64 + 1) x.size
  else (zeroLowLimbs x (k / 64)).setIfInBounds (k / 64) m

theorem clearedLimbs_size (x : Array UInt64) (k : Nat) (h : k / 64 < x.size) :
    (clearedLimbs x k h).size = x.size := by
  unfold clearedLimbs
  split_ifs
  · simp; omega
  · rw [Array.size_setIfInBounds, zeroLowLimbs, zeroLowLimbs.go_size]

/-- `a + b · 2^(64q)` on limbs (`q < a.size`): the carry loop `addLimb` from limb `q`, in place
when `a` is not shared, plus a top limb on overflow. -/
def addLimbAt (a : Array UInt64) (q : Nat) (b : UInt64) (h : q < a.size) : Array UInt64 :=
  let r := addLimb a q a.size b h.le (Nat.le_refl _)
  if r.2 then r.1.push 1 else r.1

/-- Does `x` (not a multiple of `2^k`) round up to the next multiple of `2^k` in `mode`?  Reads
bits `k - 1` and `k` and whether the bits below `k - 1` are zero. -/
def roundsUpPow2 (x : AzNat) (k : Nat) (mode : RoundingMode) : Bool :=
  match mode with
  | .Floor | .Down => false
  | .Ceiling | .Up => true
  | .Nearest => x.testBit (k - 1) && (!x.isMultipleOfPow2 (k - 1) || x.testBit k)

/-- `x` rounded to a multiple of `2^k` in `mode`, with the `Ordering` of the result against
`x`, by manipulating the low bits: rounding down clears the bits below `k` (limbs below `k / 64`
zeroed, limb `k / 64` masked by a shift down and up: a loop over a copy for small `k`, a fresh
array of zeros plus the limbs above for `k` near the top);
rounding up then adds `2^k` by a carry from limb `k / 64` (`addLimbAt`). -/
def roundToMultipleOfPowerOf2 (x : AzNat) (k : Nat) (mode : RoundingMode) : AzNat × Ordering :=
  if x.isMultipleOfPow2 k then (x, .eq)
  else
    let up := roundsUpPow2 x k mode
    if h : k / 64 < x.limbs.size then
      let c := clearedLimbs x.limbs k h
      if up then
        (ofLimbs (addLimbAt c (k / 64) ((1 : UInt64) <<< (k % 64).toUInt64)
          (by rw [clearedLimbs_size]; exact h)), .gt)
      else (ofLimbs c, .lt)
    else if up then (pow2 k, .gt) else (0, .lt)

end Azurite.AzNat
