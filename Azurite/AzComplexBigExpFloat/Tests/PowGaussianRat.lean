/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.PowGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `z ^ w` for Gaussian rationals on `AzComplexBigExpFloat`

The exact results and the traps for exact roots, powers of `0`, large exponents, and a sample of 700 powers whose 1,400 parts and
comparisons all agreed with mpmath at 900 bits (2026-12-26).
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat
private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

/-- `a b u v = x y c d`: the parts of `(a + bi) ^ (u + vi)` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, u, v] =>
      let t := AzComplexBigExpFloat.gaussianRatPowGaussianRatPrecRound (.ofParts (q a) (q b)) (.ofParts (q u) (q v)) 53 53
        .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Exact parts -/

#guard power "-8 0 1/3 0 = 1.0 1.7320508075688772 e l"
#guard power "-27 0 1/6 0 = 1.5 0.8660254037844386 e l"
#guard power "0 1 1/3 0 = 0.8660254037844386 0.5 l e"
#guard power "0 1 2/3 0 = 0.5 0.8660254037844386 e l"
#guard power "-1 1 2/3 0 = 0.0 1.2599210498948732 e g"
#guard power "-7/25 24/25 1/2 0 = 0.6 0.8 l g"
#guard power "-2 2 1/3 0 = 1.0 1.0 e e"
#guard power "-11 -2 1/3 0 = 1.2320508075688772 -1.8660254037844386 l g"
#guard power "-527 -336 1/8 0 = 2.1213203435596424 -0.7071067811865476 l l"
#guard power "1/2 1/2 -4 0 = -4.0 0.0 e e"
#guard power "3/5 4/5 0 1/3 = 0.7341085257877052 0.0 g e"
#guard power "-1 0 1/2 1/3 = 0.0 0.350919807178411 e g"

/-! ## Zero -/

#guard power "0 0 0 0 = 1.0 0.0 e e"
#guard power "0 0 1/2 1 = 0.0 0.0 e e"
#guard power "0 0 -1/3 0 = NaN NaN e e"
#guard power "0 0 0 2/3 = NaN NaN e e"
#guard power "1 0 5/7 3/2 = 1.0 0.0 e e"

/-! ## Large and small exponents -/

#guard power "-2 0 1000001/3 0 = 1.3526995014274626e100343 -2.342944263845454e100343 g g"
#guard power "3 4 100000 0 = -6.46574902677284e69896 7.641594732999442e69896 l g"
#guard power "3/7 4/9 100000 1/3 = -2.3718869960088984e-20943 5.465901646112281e-20943 l l"
#guard power "2 1 1/1000000000 0 = 1.000000000804719 4.636476093739121e-10 g l"
#guard power "3/5 4/5 1/1000000007 0 = 1.0 9.272952115105458e-10 g g"
#guard power "3/5 4/5 123456789 0 = -0.9618109068562156 -0.2737147775558056 g l"
#guard
  let r := (AzComplexBigExpFloat.gaussianRatPowGaussianRatPrecRound (.ofParts (q "-1/4") 0) (.ofParts (q "1000000000001/2") 0)
    9 9 .Nearest .Nearest).1
  r.re.isZero && (r.im <<< AzInt.ofInt 1000000000001).eqIEEE .one

/-! ## A sample -/

#guard power "3 8/7 -2/7 7/5 = 0.01802113077534789 0.4301179523929872 g l"
#guard power "-9/4 -5 -8/11 0 = 0.03497782666563341 0.28797594316848707 l l"
#guard power "2 2 2/3 0 = 1.7320508075688772 1.0 l e"
#guard power "3/5 4/5 4 0 = -0.8432 -0.5376 g g"
#guard power "0 1 -6 -4 = -535.4916555247647 0.0 g e"
#guard power "-2 -2 -5/11 0 = 0.29875382820479757 0.5471267865638715 g g"
#guard power "-16 -16 -2/9 0 = 0.4330127018922193 0.25 l e"
#guard power "-7/3 1 0 0 = 1.0 0.0 e e"
#guard power "0 3/4 9 -3 = -6.350827886436905 5.433921542354605 g g"
#guard power "4/3 0 3 -7/5 = 2.1807044528003985 -0.9290768441126284 l g"
#guard power "729/64 -729/64 -1/3 0 = 0.382463146870924 0.10248069133872996 l l"
#guard power "-1/3 1/3 1/4 0 = 0.6889612839159072 0.46034921226606224 g g"
#guard power "-3 9/7 -3 0 = -0.010026909520533695 -0.02695545806169448 g l"
#guard power "0 -1 2 2/3 = -2.8496539082263617 0.0 l e"
#guard power "1 0 2 4/3 = 1.0 0.0 e e"
#guard power "0 -1 4 0 = 1.0 0.0 e e"
#guard power "0 1 5/2 0 = -0.7071067811865476 -0.7071067811865476 l l"
#guard power "5/7 -9/2 2 -6/7 = -3.4173493395352144 5.151052334896638 l l"
#guard power "-625/81 0 -1/2 0 = 0.0 -0.36 e g"
#guard power "3/2 6/7 3/4 1/2 = 0.9163365628998436 0.7151959633058586 l g"
#guard power "2/3 0 7/3 6 = -0.29474303019069076 -0.2527267467995106 l g"
#guard power "-32 -32 9/11 0 = -7.907471717642111 -21.200752133702476 l g"
#guard power "5/13 12/13 0 -1/2 = 1.800388731531377 0.0 l e"
#guard power "11/2 117/8 -4 0 = 2.207640196898357e-6 0.00001663133492753046 l g"
#guard power "8/17 -15/17 0 1 = 2.9471511755045703 0.0 g e"
#guard power "-1024/59049 -1024/59049 3/10 0 = 0.24999207283201963 -0.2135134009248042 g g"
#guard power "4 -4 -2/5 0 = 0.47552825814757677 0.15450849718747373 l g"
#guard power "-9/4 1 -9/5 -3/4 = 1.159535741066112 0.9872691374683602 l l"
