/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.OfLimbs
public import Azurite.UInt64.MulAddWithCarry
public import Azurite.UInt64.MulWithCarry

@[expose] public section

/-!
# Fused limb passes: `x + f · b` and `x - f · b` for a one-limb `b`

The passes behind `addMul`, `addMulShl`, `subMul` and `checkedSubMul`, kept below the
multiplication dispatcher (no product is formed) so that multiplication itself (Toom-Cook's
interpolation) can use them.

* `addMulLimbsAt` / `addMulLimbsShifted`: `x + f · b · 2^(64q)`, one `mulAddWithCarry` a limb,
  the low `q` limbs of `x` copied; `addMulUInt64 x f b = x + f · b`.
* `subMulLimbPass` / `checkedSubMulLimb`: `x - f · b`, `none` when `f · b > x` (a nonzero final
  carry); `subMulUInt64 x f b` is the truncated `x - f · b`.

Correctness: `Equiv/FusedMulAdd.lean`.
-/

namespace Azurite.AzNat

/-- The fused pass: pushes the limbs of `x[off:] + f · b` (from index `i` on, with incoming
`carry`) onto `out`, over `n` positions, then the final carry. -/
def addMulLimbsAt (x : Array UInt64) (off : Nat) (f : Array UInt64) (b : UInt64) (n : Nat)
    (i : Nat) (carry : UInt64) (out : Array UInt64) : Array UInt64 :=
  if i < n then
    let r := UInt64.mulAddWithCarry (f.getD i 0) b (x.getD (off + i) 0) carry
    addMulLimbsAt x off f b n (i + 1) r.1 (out.push r.2)
  else out.push carry
termination_by n - i

/-- Pushes limbs `i, i + 1, …, q - 1` of `x` (zero past its end) onto `out`. -/
def pushLowLimbs (x : Array UInt64) (q i : Nat) (out : Array UInt64) : Array UInt64 :=
  if i < q then pushLowLimbs x q (i + 1) (out.push (x.getD i 0)) else out
termination_by q - i

/-- `x + f · b · 2^(64q)`: the low `q` limbs of `x` (zero-padded) copied into an array of the
final capacity, then one fused pass over the rest. -/
def addMulLimbsShifted (x : Array UInt64) (q : Nat) (f : Array UInt64) (b : UInt64) : AzNat :=
  let n := max (x.size - q) f.size
  ofLimbs (addMulLimbsAt x q f b n 0 0 (pushLowLimbs x q 0 (Array.emptyWithCapacity (q + n + 1))))

/-- One step of the pass: `(c', r)` with `x_i + c' · 2^64 = r + f_i · b + c`.  Inlined, with the
borrow as a conditional scalar, so the pair stays in registers (as `mulAddWithCarry`). -/
@[inline]
def subMulLimbStep (xi fi b c : UInt64) : UInt64 × UInt64 :=
  let (hi, lo) := UInt64.mulWithCarry fi b c
  (hi + (if xi < lo then 1 else 0), xi - lo)

/-- The fused pass: pushes the limbs of `x - f · b` (from index `i`, incoming carry `c`) onto
`out` over `n` positions; returns the limbs and the final carry (`0` iff `f · b ≤ x`). -/
def subMulLimbPass (x f : Array UInt64) (b : UInt64) (n i : Nat) (c : UInt64)
    (out : Array UInt64) : Array UInt64 × UInt64 :=
  if i < n then
    let r := subMulLimbStep (x.getD i 0) (f.getD i 0) b c
    subMulLimbPass x f b n (i + 1) r.1 (out.push r.2)
  else (out, c)
termination_by n - i

/-- `x - f · b` for one limb `b`, or `none` when `f · b > x`. -/
def checkedSubMulLimb (x f : Array UInt64) (b : UInt64) : Option AzNat :=
  let n := max x.size f.size
  let r := subMulLimbPass x f b n 0 0 (Array.emptyWithCapacity n)
  if r.2 = 0 then some (ofLimbs r.1) else none

/-- `x + f · b` in one fused pass. -/
def addMulUInt64 (x f : AzNat) (b : UInt64) : AzNat := addMulLimbsShifted x.limbs 0 f.limbs b

/-- `x - f · b` in one fused pass, `0` when `f · b > x`. -/
def subMulUInt64 (x f : AzNat) (b : UInt64) : AzNat := (checkedSubMulLimb x.limbs f.limbs b).getD 0

end Azurite.AzNat
