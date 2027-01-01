/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.PowComplex

/-!
# Tests for `z ^ w` with a `w` that is not real

A sample of 567 cases that were compared with values computed by mpmath with 900 bits (2026-12-26): the mode,
the parts of `z` and `w`, and the real part with 9 bits and the imaginary part with 60 bits, each with its
comparison.  A number is given as `m k` for `m · 2^k`.
-/

open Azurite Azurite.AzBigExpFloat

private def F (m k : Int) : AzBigExpFloat := AzBigExpFloat.ofAzInt (AzInt.ofInt m) <<< AzInt.ofInt k
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"

private def check (l : String) : Bool :=
  let t := l.splitOn " "
  let m := match t[0]! with | "N" => RoundingMode.Nearest | "D" => .Floor | _ => .Ceiling
  let z := fun i => t[i]!.toInt!
  let a := F (z 1) (z 2)
  let b := F (z 3) (z 4)
  let u := F (z 5) (z 6)
  let v := F (z 7) (z 8)
  let ok := fun (r : AzBigExpFloat × Ordering) (i : Nat) =>
    (if z i == 0 then r.1.isZero else r.1.eqIEEE (F (z i) (z (i + 1)))) && o r.2 == t[i + 2]!
  if ha : a.isFinite = true then
    if hb : b.isFinite = true then
      if hu : u.isFinite = true then
        if hv : v.isNormal = true then
          if h0 : a.isNormal = true ∨ b.isNormal = true then
            have h0' := h0.imp fval_normal_ne_zero fval_normal_ne_zero
            ok (cpowNonrealPart false a b u v ha hb hu hv h0' 9 m) 9 &&
              ok (cpowNonrealPart true a b u v ha hb hu hv h0' 60 m) 12
          else false
        else false
      else false
    else false
  else false

#guard check "N 1 0 0 0 555 -24 -1 -13 256 -8 eq 0 0 eq"
#guard check "U 1 0 0 0 555 -24 -1 -13 256 -8 eq 0 0 eq"
#guard check "D 1 0 0 0 555 -24 -1 -13 256 -8 eq 0 0 eq"
#guard check "N 1 -2 -1 -42 -539 -37 1 -2 482 -9 gt -783242128566214499 -61 gt"
#guard check "U -3 0 -3 0 3 -1 -785 -22 -258 -5 gt 964108152102553412 -58 gt"
#guard check "N 3 -1 3 -1 -121 -7 1 1 303 -12 gt 649935386196070418 -63 lt"
#guard check "U -1165253955761421 -7 -7485001599873113 -26 -1 -23 -1 0 -493 -21 gt 797151202808682721 -64 gt"
#guard check "D -3 -2 -1 -8 -1 -22 -3 -31 256 -8 lt 904487132951166762 -80 lt"
#guard check "N 139 -51 -3 0 1 0 -361 -50 -280 -48 gt -864691128454699732 -58 lt"
#guard check "N 3 -1 847 -12 -1 0 -6379699884353035 -38 -358 4578 gt 1014011632934777116 4524 lt"
#guard check "N 1 -47 -909 -53 -475 -4 587 -29 319 1273 gt 907753192772218820 1221 lt"
#guard check "N 1 0 -3 0 8530957225599183 -49 -1 0 442 13 lt -701269019215374097 -36 lt"
#guard check "U -3 0 3 -1 0 0 -191 -14 265 -8 gt -1073960436134559982 -66 gt"
#guard check "U 3 -1 1 1 0 0 1 0 494 -11 gt 723727073656227810 -61 gt"
#guard check "U 1 -2 127 -28 3 -1 1385963080985857 -24 351 -237 gt 784503799230906352 -292 gt"
#guard check "U 3 -1 -445 -20 1 0 3 -1 316 -8 gt 988168242925820251 -60 gt"
#guard check "D -1 0 1 0 1 0 -1 -12 -257 -8 lt 576841254490909438 -59 lt"
#guard check "D 0 0 -3 -28 3 -1 8473965465865905 -54 -297 -52 lt 783626419986029827 -98 lt"
#guard check "D -3527317932429763 -28 -3 0 -619480214952461 -44 -3 0 315 -857 lt -916125147654642843 -906 lt"
#guard check "N 1 1 -143 2 1 -2 -3 -22 289 -6 lt -1076578563346613250 -59 lt"
#guard check "U 1 -24 3 -32 3 -17 3 -37 512 -9 gt 647364165029177605 -81 gt"
#guard check "U -17 -13 -3 0 3 -41 1 -20 257 -8 gt 633306657558581906 -79 gt"
#guard check "U -4536382096851095 -29 1 0 -1 0 3 -1 -414 -40 gt 615291837486661780 -89 gt"
#guard check "D -111 -25 1 1 1 0 -775 -29 -351 -28 lt 576462059444974977 -58 lt"
#guard check "D 1 -7 8371589123192905 -10 3 -45 1 1 -346 -13 lt 714397746508087689 -66 lt"
#guard check "N 339 -8 2861610866270569 -29 -339 -36 1 -2 -257 -9 gt -1039033226626900528 -61 gt"
#guard check "D -1 -14 -3 0 -1 0 -3 0 -483 -20 lt -873256767087869597 -68 lt"

/-! ## Extremely small parts -/

private def ep : AzBigExpFloat := .powerOf2 (AzInt.ofInt (-10 ^ 22))
private def fp : AzBigExpFloat := .powerOf2 (AzInt.ofInt (-10 ^ 30))
private def ml (x y : AzBigExpFloat) : AzBigExpFloat := .exactMul x y

/-- Is the part `r`, computed by `f`, just below (`.lt`) or above (`.gt`) `t`, or equal to it? -/
private def near (f : RoundingMode → AzBigExpFloat × Ordering) (t : AzBigExpFloat) : Option Ordering :=
  let (a, oa) := f .Floor
  let (b, ob) := f .Ceiling
  if a.eqIEEE t && b.eqIEEE t then (if oa == .eq then some .eq else none)
  else if b.eqIEEE t && a.lt t && ob == .gt && oa == .lt then some .lt
  else if a.eqIEEE t && t.lt b && ob == .gt && oa == .lt then some .gt
  else none

/-- The position of a part relative to `t`, with 10 bits. -/
private def pos (sn : Bool) (a b u v t : AzBigExpFloat) : Option Ordering :=
  if ha : a.isFinite = true then
    if hb : b.isFinite = true then
      if hu : u.isFinite = true then
        if hv : v.isNormal = true then
          if h0 : a.isNormal = true ∨ b.isNormal = true then
            near (cpowNonrealPart sn a b u v ha hb hu hv
              (h0.imp fval_normal_ne_zero fval_normal_ne_zero) 10) t
          else none
        else none
      else none
    else none
  else none

-- `(1 + ei)^i = 1 − e + (e²/2 − e³/2) i`
#guard pos false one ep zero one one == some .lt
#guard pos true one ep zero one (ml (F 1 (-1)) (ml ep ep)) == some .lt
-- `(1 + ei)^(2 − ei) = 1 + e⁴/6 + (2e + 3e³/2) i`
#guard pos false one ep two (-ep) one == some .gt
#guard pos true one ep two (-ep) (ml two ep) == some .gt
-- `(1 + ei)^(1 + ei) = 1 − e² + (e − e³/2) i`
#guard pos false one ep one ep one == some .lt
#guard pos true one ep one ep ep == some .lt
-- `3^(2 + ei)`, `(1 + i)^(2 + ei)`, `i^(2 + ei)`
#guard pos false (F 3 0) zero two ep (F 9 0) == some .lt
#guard pos true one one two ep two == some .lt
#guard pos false zero one two ep (-one) == some .gt
#guard pos true zero one two ep zero == some .eq
-- two scales: `(1 + ei)^(e + fi)` and `(1 + fi)^(1 + ei)`
#guard pos false one ep ep fp one == some .gt
#guard pos true one ep ep fp (ml ep ep) == some .lt
#guard pos false one fp one ep one == some .lt
#guard pos true one fp one ep fp == some .lt
