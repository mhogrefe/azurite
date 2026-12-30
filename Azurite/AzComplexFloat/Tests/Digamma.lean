/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/


import Azurite.AzComplexFloat.Digamma
import Azurite.AzComplexFloat.ToString

/-!
# Tests for the complex digamma function on `AzComplexFloat`

`digammaPrecRound`: both half planes, nearly real arguments and poles, the two sides of the real axis (the imaginary zero has the sign
of the imaginary part of the argument; `∓∞` at `±0`, `NaN` at the other poles), results beyond the exponent range, and combinations
of finite numbers, `±∞` and `NaN`.  Other finite values are tested in `AzComplexBigExpFloat/Tests/Digamma.lean`.  Then Gaussian
rational arguments (`digammaGaussianRatPrecRound`).
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan | "0" => .posZero | "-0" => .zero false
  | _ => match s.splitOn "@" with
    | [m, e] => .ofBig ((AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!)
    | _ => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!))

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def md : String → RoundingMode
  | "F" => .Floor | "C" => .Ceiling | "U" => .Up | "D" => .Down | _ => .Nearest

/-- `f a b p p' m m' = x y c d`: the parts of `ψ(a + bi)` with `p` and `p'` bits and the modes `m` and `m'`, and the comparisons
with the exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.digammaPrecRound ⟨f a, f b⟩ p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Both half planes -/

#guard value "f 1 1 53 53 N N = 0.09465032062247698 1.0766740474685812 g g"
#guard value "f -1 1 53 53 N N = 0.594650320622477 2.576674047468581 g g"
#guard value "f 3@-2 5@-1 53 53 N N = 0.9146126144906827 1.4697378791256308 l l"
#guard value "f -7@-1 -3@-2 53 53 F C = 1.4058961599932163 -2.901197671746344 l g"
#guard value "f 10 10 24 113 U D = 2.6241586 0.810814829568106897988540134203903 g l"
#guard value "f -5 -40 53 53 N N = 3.698219715836457 -1.7074463888687308 l l"

/-! ## Nearly real arguments and poles -/

#guard value "f 3@-1 1@-200 53 53 N N = 0.03648997397857652 5.8172883757677543e-61 l g"
#guard value "f -5@-1 -1@-300 53 53 N N = 1.103156640645243 -4.682905336877937e-90 l l"
#guard value "f 0 1@-20 53 53 N N = -0.5772156649004396 1048576.0000015688 l g"
#guard value "f -0 -1@-20 53 53 N N = -0.5772156649004396 -1048576.0000015688 l l"
#guard value "f -1 1@-30 53 53 N N = 0.42278433509846713 1073741824.0 l l"
#guard value "f 1@-30 1@-30 53 53 N N = -536870912.5772157 536870912.0 l l"

/-! ## The real axis -/

#guard value "f 1 0 53 53 N N = -0.5772156649015329 0.0 l e"
#guard value "f 1 -0 53 53 N N = -0.5772156649015329 -0.0 l e"
#guard value "f 5@-1 0 53 53 N N = 0.7031566406452432 0.0 g e"
#guard value "f -5@-1 -0 53 53 F C = 1.103156640645243 -0.0 l e"
#guard value "f -41@-2 0 53 53 N N = 5.516858419886273 0.0 g e"
#guard value "f 0 0 53 53 N N = -Infinity 0.0 e e"
#guard value "f 0 -0 53 53 N N = -Infinity -0.0 e e"
#guard value "f -0 0 53 53 N N = Infinity 0.0 e e"
#guard value "f -0 -0 53 53 N N = Infinity -0.0 e e"
#guard value "f -2 0 53 53 N N = NaN NaN e e"
#guard value "f -2 -0 53 53 N N = NaN NaN e e"
#guard value "f inf 0 53 53 N N = Infinity 0.0 e e"
#guard value "f inf -0 53 53 N N = Infinity -0.0 e e"
#guard value "f -inf 0 53 53 N N = NaN NaN e e"

/-! ## The exponent range -/

#guard value "f 3 1@-1073741824 53 53 N N = 0.9227843350984671 0.0 l l"
#guard value "f 3 -1@-1073741824 53 53 N N = 0.9227843350984671 -0.0 l g"
#guard value "f 1@-1073741824 1@-1073741824 53 53 N N = -Infinity Infinity l g"
#guard value "f 1@-1073741824 -3@-1073741824 53 53 U D = -4.1971574329347756e323228495 -1.2591472298804326e323228496 l g"

/-! ## Special values -/

#guard value "f nan 1 53 53 N N = NaN NaN e e"
#guard value "f 1 nan 53 53 N N = NaN NaN e e"
#guard value "f inf 1 53 53 N N = Infinity 0.0 e e"
#guard value "f inf -1 53 53 N N = Infinity -0.0 e e"
#guard value "f -inf 1 53 53 N N = NaN NaN e e"
#guard value "f 1 inf 53 53 N N = Infinity 1.5707963267948966 e l"
#guard value "f 1 -inf 53 53 F C = Infinity -1.5707963267948966 e g"
#guard value "f -0 inf 24 24 N N = Infinity 1.5707964 e g"
#guard value "f 0 -inf 24 24 N N = Infinity -1.5707964 e l"
#guard value "f inf inf 53 53 N N = NaN NaN e e"
#guard value "f -inf inf 53 53 N N = NaN NaN e e"
#guard value "f 1 1 0 53 N N = NaN NaN e e"

/-- `n` or `n/d`. -/
private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `q a b p p' m m' = x y c d`: the parts of `ψ(a + bi)` for rational `a` and `b`. -/
private def valueQ (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [_, a, b, p, p', m, m'] =>
      let t := AzComplexFloat.digammaGaussianRatPrecRound (.ofParts (q a) (q b)) p.toNat! p'.toNat! (md m) (md m')
      s!"{id t.1.re} {id t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Gaussian rationals -/

#guard valueQ "q 1/2 1/2 53 53 N N = -0.8681073626454773 1.4406595199775145 g l"
#guard valueQ "q -5/2 1/1000000 53 53 N N = 1.1031566406452973 9.539246644956666e-6 l l"
#guard valueQ "q 3 1/1000000000 53 53 F C = 0.9227843350984671 3.9493406684822647e-10 l g"
#guard valueQ "q -7/2 -1/3 30 30 U D = 1.392279329 -2.369964797 g g"
#guard valueQ "q 0 1 53 53 N N = 0.09465032062247698 2.076674047468581 g g"
#guard valueQ "q -3 1/2 53 53 N N = 1.2660262023889826 3.284389687837231 l l"
#guard valueQ "q 1/4 -22/7 40 40 N N = 1.144072980984 -1.650862501145 g g"
#guard valueQ "q 22/7 355/113 64 64 C F = 1.4119042695158400226 0.86896193110398930066 g l"
#guard valueQ "q -1001/10 1/7 53 53 N N = 7.5818119388742184 5.169191400283228 l l"

/-! ## Next to the real axis and to the pole at 0 -/

#guard valueQ "q 1/3 1/1000000000000000000000000000000 53 53 N N = -3.1320337800208065 1.0095597125427095e-29 l g"
#guard valueQ "q -5/2 -1/1267650600228229401496703205376 53 53 F C = 1.103156640645243 -7.525138743492619e-30 l g"
#guard valueQ "q -2 1/1000000000000000000000000000000 53 53 N N = 0.9227843350984671 1.0e30 l g"
#guard valueQ "q 1/1048576 1/1048576 53 53 N N = -524288.5772140962 524288.0000015687 l l"
#guard valueQ "q 0 1/1267650600228229401496703205376 53 53 N N = -0.5772156649015329 1.2676506002282294e30 l l"
#guard valueQ "q -1/1000000000000000000000000000000 3/1000000000000000000000000000000 64 24 U D = 1.0000000000000000001e29 2.9999999e29 g l"

/-! ## Gaussian rationals on the real axis -/

#guard valueQ "q -5/2 0 53 53 N N = 1.103156640645243 0.0 l e"
#guard valueQ "q 7/3 0 53 53 F C = 0.6179662199791937 0.0 l e"
#guard valueQ "q -22/7 0 40 70 U D = 7.819452607124 0.0 g e"
#guard valueQ "q 1/3 0 10 10 N N = -3.133 0.0 l e"
#guard valueQ "q -1001/10 0 64 64 C F = 14.279984365171568813 0.0 g e"
#guard valueQ "q 5 0 53 53 N N = 1.5061176684318005 0.0 g e"
#guard valueQ "q 0 0 53 53 N N = NaN NaN e e"
#guard valueQ "q -3 0 53 53 N N = NaN NaN e e"
#guard valueQ "q 1/2 1/2 0 53 N N = NaN NaN e e"

/-! ## Next to the poles, and large arguments -/

#guard value "f -2 1@-1000000 53 53 N N = 0.9227843350984671 9.900656229295898e301029 l l"
#guard value "f -3 -3@-200 24 24 F C = 1.2561176 -5.35646e59 l g"
#guard value "f 1@1000000 1 53 53 N N = 693147.1805599453 1.0100340591980302e-301030 l l"
#guard value "f 0 1@32000000 53 53 N N = 22180709.77791825 1.5707963267948966 l l"
#guard value "f -1@1000000 3 53 53 N N = 693147.1805599453 3.1415926945084856 l l"
