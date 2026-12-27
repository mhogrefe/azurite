/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Pow
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `z ^ w` with parts close to short numbers

The cases of Malachite's review of 2026-12-26 (`azurite-pow-note.md`), with `e = 2^(−10^22)`: a base next to an axis whose
power is on a diagonal, a tiny part that is close to a short number, the bases `−1` and `i`, and a power `s^u` with more bits
than the precision.  The values agree with the leading terms in the note.
-/

open Azurite

/-- `m`, `m@e` for `m · 2^e`, or `m/d` for a power of two `d`. -/
private def f (s : String) : AzBigExpFloat :=
  match s.splitOn "@" with
  | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
  | _ => match s.splitOn "/" with
    | [a, b] => (AzBigExpFloat.ofAzInt (AzInt.ofInt a.toInt!)) >>> (Nat.log2 b.toNat!)
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

/-- `a b u v p = x y c d`: the parts of `(a + bi) ^ (u + vi)` with `p` bits, to nearest, and the comparisons with the exact
values (`e`, `l` or `g`). -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, u, v, p] =>
      let t := AzComplexBigExpFloat.powPrecRound ⟨f a, f b⟩ ⟨f u, f v⟩ p.toNat! p.toNat! .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## The suggested tests -/

#guard power "-4 1@-10000000000000000000000 1/4 0 10 = 1.0 1.0 l g"
#guard power "-4 1@-10000000000000000000000 1/4 0 60 = 1.0 1.0 l g"
#guard power "-1/4 1@-10000000000000000000000 1/4 0 10 = 0.5 0.5 l g"
#guard power "-1/4 1@-10000000000000000000000 1/4 0 60 = 0.5 0.5 l g"
#guard power "4 1@-10000000000000000000000 1@-10000000000000000000000 0 10 = 1.0 4.17e-6020599913279623904276 l l"
#guard power "4 1@-10000000000000000000000 1@-10000000000000000000000 0 60 = 1.0 4.16913078230751171e-6020599913279623904276 l l"
#guard power "1/2 1@-10000000000000000000000 -1@-10000000000000000000000 0 10 = 1.0 -3.335e-6020599913279623904275 l g"
#guard power "1/2 1@-10000000000000000000000 -1@-10000000000000000000000 0 60 = 1.0 -3.33530462584600937e-6020599913279623904275 l g"
#guard power "-1 1@-10000000000000000000000 0 1@-10000000000000000000000 10 = 1.0 3.405e-9030899869919435856413 g g"
#guard power "-1 1@-10000000000000000000000 0 1@-10000000000000000000000 60 = 1.0 3.405087446337727137e-9030899869919435856413 g g"
#guard power "-1 0 1@-10000000000000000000000 0 10 = 1.0 1.283e-3010299956639811952137 g l"
#guard power "-1 0 1@-10000000000000000000000 0 60 = 1.0 1.282929016240249175e-3010299956639811952137 g l"
#guard power "-9 1@-10000000000000000000000 7/2 0 10 = -3.47e-3010299956639811952135 -2188.0 g l"
#guard power "-9 1@-10000000000000000000000 7/2 0 60 = -3.473178252646894697e-3010299956639811952135 -2187.0 l l"

/-! ## The other cases of the note -/

#guard power "0 1 1@-10000000000000000000000 0 20 = 1.0 6.41465e-3010299956639811952138 g g"
#guard power "-1 0 1@-10000000000000000000000 1 20 = 0.0432139 5.54404e-3010299956639811952139 l g"
#guard power "-1 0 1@-10000000000000000000000 1@-20000000000000000000000 20 = 1.0 1.28293e-3010299956639811952137 g g"
#guard power "1@-10000000000000000000000 1 0 1@-10000000000000000000000 20 = 1.0 3.40509e-9030899869919435856413 g g"
#guard power "1@-10000000000000000000000 1@-20000000000000000000000 1@-10000000000000000000000 0 20 = 1.0 1.667652e-6020599913279623904275 g g"
#guard power "1@-10000000000000000000000 1@-20000000000000000000000 1@-10000000000000000000000 1 20 = -0.2006986 -0.979653 l l"

/-! ## The power of the point on the axis is rational, but not a float

`(9 + 27εi)^(−1/2)` is next to `1/3 − (ε/2) i`: the factor `1/3` is the float `3` over the divisor `9`. -/

#guard power "-9 27@-10000000000000000000000 -1@-1 1@-20000000000000000000000 10 = 2.042e-3010299956639811952138 -0.3335 l l"
#guard power "-9 27@-10000000000000000000000 -1@-1 1@-20000000000000000000000 60 = 2.041844945706581245e-3010299956639811952138 -0.3333333333333333335 l l"
#guard power "27@-10000000000000000000000 -9 -3@-1 0 10 = -0.02618 0.02618 g l"
#guard power "27@-10000000000000000000000 -9 -3@-1 0 60 = -0.0261891400439462046 0.0261891400439462046 g l"
#guard power "3 27@-10000000000000000000000 -2 1@-20000000000000000000000 10 = 0.1111 -8.17e-3010299956639811952138 l l"
#guard power "3 27@-10000000000000000000000 -2 1@-20000000000000000000000 60 = 0.1111111111111111111 -8.16737978282632498e-3010299956639811952138 g l"
#guard power "3 9@-10000000000000000000000 -1 1@-20000000000000000000000 10 = 0.3335 -4.084e-3010299956639811952138 g l"
#guard power "3 9@-10000000000000000000000 -1 1@-20000000000000000000000 60 = 0.3333333333333333335 -4.08368989141316249e-3010299956639811952138 g l"
#guard power "9 27@-10000000000000000000000 -1@-1 0 10 = 0.3335 -2.042e-3010299956639811952138 g l"
#guard power "9 27@-10000000000000000000000 -1@-1 0 60 = 0.3333333333333333335 -2.041844945706581245e-3010299956639811952138 g l"
#guard power "9 27@-10000000000000000000000 -1@-1 1@-20000000000000000000000 10 = 0.3335 -2.042e-3010299956639811952138 g l"
#guard power "9 27@-10000000000000000000000 -1@-1 1@-20000000000000000000000 60 = 0.3333333333333333335 -2.041844945706581245e-3010299956639811952138 g l"
