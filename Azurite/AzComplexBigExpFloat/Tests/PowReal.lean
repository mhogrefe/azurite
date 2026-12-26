/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.PowComplex

/-!
# Tests for `z ^ u` with a real `u`

A sample of 540 cases that were compared with values computed by mpmath with 3000 bits (2026-12-26): the mode, the
parts of `z`, and `u`, and the real part with 9 bits and the imaginary part with 60 bits, each with its comparison.  A
number is given as `m k` for `m · 2^k`.  Then extremely small parts, perfect roots and large integers.
-/

open Azurite Azurite.AzBigExpFloat

private def F (m k : Int) : AzBigExpFloat := AzBigExpFloat.ofAzInt (AzInt.ofInt m) <<< AzInt.ofInt k
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"

/-- A part of `(a + bi) ^ (u + vi)`, `u ≠ 0`. -/
private def pw (sn : Bool) (a b u v : AzBigExpFloat) (p : Nat) (m : RoundingMode) : AzBigExpFloat × Ordering :=
  if hp : p = 0 then (.nan, .eq)
  else
    have : NeZero p := ⟨hp⟩
    if ha : a.isFinite = true then
      if hb : b.isFinite = true then
        if hu : u.isNormal = true then
          if h0 : a.isNormal = true ∨ b.isNormal = true then
            have h0' := h0.imp fval_normal_ne_zero fval_normal_ne_zero
            if hv : v.isNormal = true then
              cpowNonrealPart sn a b u v ha hb ((isNormal_iff_isFinite_ne_zero u).mp hu).1 hv h0' p m
            else cpowRealPart sn a b u ha hb hu h0' p m
          else (.nan, .eq)
        else (.nan, .eq)
      else (.nan, .eq)
    else (.nan, .eq)

private def check (l : String) : Bool :=
  let t := l.splitOn " "
  let m := match t[0]! with | "N" => RoundingMode.Nearest | "D" => .Floor | _ => .Ceiling
  let z := fun i => t[i]!.toInt!
  let f := fun sn p => pw sn (F (z 1) (z 2)) (F (z 3) (z 4)) (F (z 5) (z 6)) .zero p m
  let ok := fun (r : AzBigExpFloat × Ordering) (i : Nat) =>
    (if z i == 0 then r.1.isZero else r.1.eqIEEE (F (z i) (z (i + 1)))) && o r.2 == t[i + 2]!
  ok (f false 9) 7 && ok (f true 60) 10

#guard check "N 1 -2 0 0 -101 0 512 193 eq 0 0 eq"
#guard check "D 0 0 -4265933197810413 -33 7 0 0 0 eq 788823191824980491 73 lt"
#guard check "N -1 -35 0 0 3 -1 0 0 eq -815238614083298888 -112 gt"
#guard check "D 3 -29 0 0 -3 -52 256 -8 lt 0 0 eq"
#guard check "D 0 0 -8 0 1 0 0 0 eq -1152921504606846976 -57 eq"
#guard check "N 0 0 -8 0 3 0 0 0 eq 1152921504606846976 -51 eq"
#guard check "N 0 0 769 -36 3 0 0 0 eq -976582381647429632 -139 eq"
#guard check "U 0 0 2 0 -5 0 0 0 eq -1152921504606846976 -65 eq"
#guard check "D 0 0 2 0 -5 0 0 0 eq -1152921504606846976 -65 eq"
#guard check "D 0 0 2 0 -1 0 0 0 eq -576460752303423488 -60 eq"
#guard check "U 3 -29 0 0 -3 -52 257 -8 gt 0 0 eq"
#guard check "U 0 0 2 0 -2 0 -256 -10 eq 0 0 eq"
#guard check "N 0 0 -4265933197810413 -33 7 0 0 0 eq 788823191824980492 73 gt"
#guard check "N 0 0 2 0 -5 0 0 0 eq -1152921504606846976 -65 eq"
#guard check "U -3 0 4 0 3 0 468 -2 eq 792633534417207296 -54 eq"
#guard check "U -3 -54 1641221254152881 -39 475 -55 257 -8 gt 840065733053465902 -105 gt"
#guard check "D 0 0 87 -9 1 -20 511 -9 lt 905500901682499336 -79 lt"
#guard check "D -2808342317446537 -21 -3 0 -101 0 -452 -3071 lt 964040330807272727 -3144 lt"
#guard check "N 1 -28 3 -35 -2 0 511 47 lt -863741932593610937 -8 lt"
#guard check "N 1 1 -1 -60 -2 0 512 -11 gt 1152921504606846976 -122 gt"
#guard check "D -5599874501797421 -26 1 1 7 0 -295 176 lt 932092298290569376 102 lt"
#guard check "N 381 -48 3 -19 1 -20 512 -9 gt 905491871831323767 -79 gt"
#guard check "N -1 -48 3 -1 -101 0 -509 -110 gt -1089813841255400989 -119 gt"
#guard check "U -1899340796049255 -47 -4 0 1 -20 257 -8 gt -822452743997692258 -78 gt"
#guard check "D -1 0 -6106962880137985 -36 7 0 348 93 lt 607488828753121172 56 lt"
#guard check "U -3 0 4 0 3 -41 257 -8 gt 957341674159130177 -98 gt"
#guard check "N 1 0 -91 -16 -1 -1 512 -9 gt 819654144462348861 -70 gt"
#guard check "D -7 0 24 0 3 -1 -468 -2 eq 792633534417207296 -54 eq"
#guard check "D 381 -48 3 -19 1 -20 511 -9 lt 905491871831323766 -79 lt"
#guard check "D 1 1 -893 -56 3 -27 256 -8 lt -754071474290711978 -132 lt"
#guard check "U -4 0 1 1 3 -1 -387 -6 gt -1046412824021434275 -57 gt"
#guard check "D -1899340796049255 -47 -4 0 1 -20 256 -8 lt -822452743997692259 -78 lt"
#guard check "D -3 0 3 -1 1 -20 256 -8 lt 771865998341256253 -78 lt"
#guard check "D -145 -10 9 0 -101 0 -452 -329 lt 591073152412853238 -385 lt"
#guard check "N 9 0 3 -51 1 0 288 -5 eq 864691128455135232 -109 eq"
#guard check "N 1 3 9 0 1 -20 256 -8 lt 973245593387536895 -80 lt"
#guard check "U 4 0 -4 0 651 -58 257 -8 gt -1151332194142633161 -109 gt"
#guard check "D 5 0 12 0 1 0 320 -6 eq 864691128455135232 -56 eq"
#guard check "N 9 0 1 1 7 0 443 9 lt 777546860494585856 -37 eq"
#guard check "N 9 0 3051156918869941 -26 -2 0 -279 -59 lt -1042744633697272331 -132 lt"

/-! ## Extremely small parts, perfect roots and large integers -/

private def ep : AzBigExpFloat := .powerOf2 (AzInt.ofInt (-10 ^ 22))
private def ml (x y : AzBigExpFloat) : AzBigExpFloat := .exactMul x y

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none
private def pos (a b u v tr ti : AzBigExpFloat) (r i : Ordering) : Bool :=
  near (pw false a b u v 10) tr == some r && near (pw true a b u v 10) ti == some i

-- `(1 + ei)^(1/2) = 1 + e²/8 + (e/2 − e³/16) i`
#guard pos .one ep (F 1 (-1)) .zero .one (ml (F 1 (-1)) ep) .gt .lt
-- `(4 + ei)^(1/2) = 2 + e²/64 + (e/4 − e³/512) i`, and `(−4 + ei)^(1/2)`
#guard pos (F 4 0) ep (F 1 (-1)) .zero .two (ml (F 1 (-2)) ep) .gt .lt
#guard pos (F (-4) 0) ep (F 1 (-1)) .zero (ml (F 1 (-2)) ep) .two .lt .gt
-- `(9 + ei)^(3/2) = 27 − e²/8 + (9e/2 + e³/432) i`, up to higher terms
#guard near (pw true (F 9 0) ep (F 3 (-1)) .zero 10) (ml (F 9 (-1)) ep) == some .gt
-- `(3 + ei)³` and `(2 + ei)^(−1)`
#guard pos (F 3 0) ep (F 3 0) .zero (F 27 0) (ml (F 27 0) ep) .lt .lt
#guard pos .two ep (F (-1) 0) .zero (F 1 (-1)) (ml (F (-1) (-2)) ep) .lt .gt
-- `(4 + ei)^(1/2 + e² i)`, with two nested scales
#guard pos (F 4 0) ep (F 1 (-1)) (ml ep ep) .two (ml (F 1 (-2)) ep) .gt .gt
-- `(−3/4 + i)^(1/2 + ei)` is close to `1/2 + i`
#guard pos (F (-3) (-2)) .one (F 1 (-1)) ep (F 1 (-1)) .one .lt .lt
-- the principal eighth root of `(2 + i)^8` is not a Gaussian rational, and that of `−4` is `1 + i`
#guard (pw false (F (-527) 0) (F (-336) 0) (F 1 (-3)) .zero 10 .Nearest).2 != .eq
#guard pos (F (-4) 0) .zero (F 1 (-2)) .zero .one .one .eq .eq
#guard pos .zero .two (F 3 (-1)) .zero (F (-2) 0) .two .eq .eq
-- `(1 + i)^(10^12) = 2^(5·10^11)`, `(2 + ei)^(10^6)` and `(3 + 4i)^(10^9)`
#guard pos .one .one (F (10 ^ 12) 0) .zero (F 1 (5 * 10 ^ 11)) .zero .eq .eq
#guard near (pw false .two ep (F (10 ^ 6) 0) .zero 10) (F 1 (10 ^ 6)) == some .lt
#guard near (pw false (F 3 0) (F 4 0) (F (10 ^ 9) 0) .zero 10) (F (-555) (2321928095 - 10)) == some .gt
