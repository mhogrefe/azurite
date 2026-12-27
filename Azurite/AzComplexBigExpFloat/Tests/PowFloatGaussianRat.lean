/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.PowFloatGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `z ^ w` for a complex float `z` and a Gaussian rational `w` on `AzComplexBigExpFloat`

The exact results of the specification, bases with enormous exponents, bases with one part extremely small compared with the
other (the rows of the specification with `ε = 2^(−10^22)`), special values, and a sample of 260 powers whose 520 parts and
comparisons all agreed with mpmath at 4,000 bits (2026-12-26).
-/

open Azurite

private def q (s : String) : AzRat := match s.splitOn "/" with
  | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
  | _ => (AzInt.ofInt s.toInt!).toAzRat

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

/-- `a b u v = x y c d`: the parts of `(a + bi) ^ (u + vi)` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def power (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [a, b, u, v] =>
      let t := AzComplexBigExpFloat.powGaussianRatPrecRound ⟨f a, f b⟩ (.ofParts (q u) (q v)) 53 53 .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Exact results -/

#guard power "-8 0 1/3 0 = 1.0 1.7320508075688772 e l"
#guard power "-27 0 1/6 0 = 1.5 0.8660254037844386 e l"
#guard power "0 1 1/3 0 = 0.8660254037844386 0.5 l e"
#guard power "0 1 2/3 0 = 0.5 0.8660254037844386 e l"
#guard power "-1 1 2/3 0 = 0.0 1.2599210498948732 e g"
#guard power "-2 2 1/3 0 = 1.0 1.0 e e"
#guard power "-11 -2 1/3 0 = 1.2320508075688772 -1.8660254037844386 l g"
#guard power "-527 -336 1/8 0 = 2.1213203435596424 -0.7071067811865476 l l"
#guard power "1@-1 1@-1 -4 0 = -4.0 0.0 e e"
#guard power "-1 0 1/2 1/3 = 0.0 0.350919807178411 e g"
#guard power "3 4 5/2 0 = -38.0 41.0 e e"
#guard power "2 3 1/3 0 = 1.4518566183526649 0.4934035341040047 l g"
#guard power "3 4 1/2 1/4 = 1.1489345350508247 1.3508794375556883 l l"

/-! ## Enormous exponents, and one part much smaller than the other -/

#guard power "-8@3000000000000 0 1/3 0 = 9.576244231492743e301029995663 1.6586541554633808e301029995664 e l"
#guard power "5@1000000000000000000000 3@1000000000000000000000 2/7 0 = 2.6588739756894376e86008570189708912918 4.138389844107863e86008570189708912917 g l"
#guard power "5@1000000000000 3@1000000000000 2/7 1/3 = -6.573405786301851e86008570189 -2.6048058913568866e86008570189 g l"
#guard power "-8 1@-100 1/3 0 = 1.0 1.7320508075688772 l l"
#guard power "-8 1@-400 1/3 0 = 1.0 1.7320508075688772 l l"
#guard power "1 1@-2000 1/3 0 = 1.0 2.903269938739072e-603 l l"

/-! ## One part extremely small: next to an exact result -/

#guard power "-8 1@-10000000000000000000000 1/3 0 = 1.0 1.7320508075688772 l l"
#guard power "-1 1@-10000000000000000000000 2/3 0 = -0.5 0.8660254037844386 l l"
#guard power "1@-10000000000000000000000 1 1/3 0 = 0.8660254037844386 0.5 l g"
#guard power "1 1@-10000000000000000000000 1/3 0 = 1.0 1.3612299638043874e-3010299956639811952138 l l"
#guard power "-1 1@-10000000000000000000000 1/2 1/3 = 7.165238346355665e-3010299956639811952139 0.350919807178411 g g"

/-! ## One part extremely small: the difference from the exact result is next to a short number as well

The imaginary part of `(1 − 3εi)^(1/3)` is `−ε − 5ε³/3 + …`.  Reported by Malachite (2026-12-27). -/

#guard power "1 -3@-10000000000000000000000 1/3 0 = 1.0 -4.0836898914131625e-3010299956639811952138 l l"
#guard power "1 -3@-10000000000000000000000 -5/6 0 = 1.0 1.0209224728532906e-3010299956639811952137 g g"
#guard power "1 -3@-10000000000000000000000 0 1/3 = 1.0 2.501478469384507e-6020599913279623904275 l l"
#guard power "1 -3@-10000000000000000000000 1/3 -1/7 = 1.0 -4.0836898914131625e-3010299956639811952138 g g"
#guard power "1 1@-10000000000000000000000 1/2 1/3 = 1.0 2.0418449457065812e-3010299956639811952138 g g"
#guard power "1 1@-10000000000000000000000 2 1/3 = 1.0 8.167379782826325e-3010299956639811952138 g g"
#guard power "8 -3@-10000000000000000000000 1/3 0 = 2.0 -1.0209224728532906e-3010299956639811952138 l l"
#guard power "8 -3@-10000000000000000000000 2/3 0 = 4.0 -4.0836898914131625e-3010299956639811952138 l l"
#guard power "8 -3@-10000000000000000000000 -1/3 0 = 0.5 2.5523061821332266e-3010299956639811952139 g g"
#guard power "1 -3@-10000000000000000000000 2/3 0 = 1.0 -8.167379782826325e-3010299956639811952138 l l"
#guard power "1 -3@-10000000000000000000000 1/6 0 = 1.0 -2.0418449457065812e-3010299956639811952138 l l"
#guard power "8 -3@-10000000000000000000000 4/3 0 = 16.0 -3.26695191313053e-3010299956639811952137 g g"
#guard power "-27 9@-10000000000000000000000 2/3 0 = -4.5 7.794228634059948 l g"
#guard power "-3@-10000000000000000000000 1 4/3 0 = -0.5 0.8660254037844386 g l"
#guard power "8 -3@-10000000000000000000000 10000/3 0 = 1.9950631168807584e3010 -1.0184023853921487e-3010299956639811949124 g l"
#guard power "1 -3@-10000000000000000000000 -1000000/3 1/3 = 1.0 4.0836898914131625e-3010299956639811952132 l l"

/-! ## One part small: a sample of 150 powers that agreed with mpmath at 12,000 bits -/

#guard power "3@-900 -1 -4 4/3 = 8.120527396669777 -1.152840922734884e-269 g l"
#guard power "1@-2500 1 -7/12 4/3 = 0.07496575028592027 -0.09769726786668917 g l"
#guard power "-1 -1@-400 4/7 -7/3 = -0.00014582300663599883 -0.000638892336464941 g g"
#guard power "1 1@-150 3/2 -5/7 = 1.0 1.0509738482436128e-45 l l"
#guard power "8 -1@-150 -3/5 0 = 0.2871745887492588 1.5090649132779268e-47 g l"
#guard power "1 7@-70 -1 -7/3 = 1.0 -5.929230630780102e-21 l g"
#guard power "1 -1@-150 2 -2/9 = 1.0 -1.401298464324817e-45 g l"
#guard power "-5@-400 1 3/2 2/3 = -0.2481377753085301 0.2481377753085301 l g"
#guard power "1 1@-150 -4 4/7 = 1.0 -2.802596928649634e-45 g l"
#guard power "1@-400 4 3/7 0 = 1.4162465502756525 1.1294189359413385 l l"
#guard power "-5@-400 4 -5/3 0 = -0.08592060231241266 -0.04960628287400624 g l"
#guard power "-5@-70 3 -5/3 0 = -0.1387805296092674 -0.08012497612818935 l g"
#guard power "1 -5@-900 1/8 9/8 = 1.0 -7.394076163542342e-272 l l"
#guard power "-1 -5@-400 1 1/6 = -1.6880917949644687 -3.268645318351437e-120 l l"
#guard power "-5@-150 -1 1 -2/3 = -1.2293584672506706e-45 -0.350919807178411 l l"
#guard power "1 3@-2500 1/4 -1/5 = 1.0 1.9955936045045838e-753 l g"

/-! ## Special values -/

#guard power "-inf inf 2/3 0 = 0.0 Infinity e e"
#guard power "-inf inf 1/3 0 = Infinity Infinity e e"
#guard power "inf 0 1/3 0 = Infinity 0.0 e e"
#guard power "-inf 0 1/3 0 = Infinity Infinity e e"
#guard power "inf 0 -1/3 0 = 0.0 0.0 e e"
#guard power "inf inf 1/3 1/5 = Infinity NaN e e"
#guard power "0 inf 2/3 0 = Infinity Infinity e e"
#guard power "0 -inf 1/3 0 = Infinity -Infinity e e"
#guard power "0 0 1/3 0 = 0.0 0.0 e e"
#guard power "0 0 -1/3 0 = NaN NaN e e"
#guard power "0 0 0 1/3 = NaN NaN e e"
#guard power "0 0 1/3 1/7 = 0.0 0.0 e e"
#guard power "nan 1 1/3 0 = NaN NaN e e"
#guard power "nan 1 0 0 = 1.0 0.0 e e"
#guard power "1 0 1/3 2/7 = 1.0 0.0 e e"
#guard (AzComplexBigExpFloat.powGaussianRatPrecRound ⟨f "2", f "3"⟩ (.ofParts (q "1/3") 0) 0 9 .Nearest .Nearest).1.re.isNaN

/-! ## A sample -/

#guard power "7 0 -2 -11/9 = -0.014746686593801836 -0.014107741221314469 g l"
#guard power "1005285381@1 1005285381@1 11/3 -2 = -2.18200321098519e35 -4.0604024624861714e34 l g"
#guard power "508055345@-1 31 1/4 0 = 126.2467646730126 3.851597806596615e-6 g g"
#guard power "-495@1 -17 1 0 = -9.9e2 -17.0 e e"
#guard power "-7@3 31 -11/7 -7/4 = 0.060293080724697946 0.1332239232260884 l g"
#guard power "-717@-33 494602515 4/3 0 = -195574291145.6012 338744608918.4491 l g"
#guard power "7500682295363283 -266776619@-33 -7/3 -11/7 = 5.694232262081173e-38 -7.0729632735798e-38 l l"
#guard power "353091825@-33 -751391045@-7 -8 -5/9 = -2.1350840685877287e-55 -2.0547162301997118e-55 l g"
#guard power "-11 0 -11/8 3 = -2.87883857688258e-6 7.89298387609982e-7 g g"
#guard power "-52 -47 1/3 0 = 2.866025403784439 -2.9641016151377544 g g"
#guard power "7 -7 -9/2 0 = -0.00003057431076997687 -0.000012664294181134206 l g"
#guard power "-459@3 -5@-33 -5/8 0 = -0.002263473895930597 0.005464509377634646 g g"
#guard power "-995@-7 -995@-7 -1 3/5 = -0.2970402497816338 -0.22720814271085774 g g"
#guard power "0 -3@3 2/3 3/5 = 13.937241139834276 16.17693021325133 l l"
#guard power "22873101@-1 0 -5/3 2/3 = -2.756105000565934e-13 -1.7003703690688841e-12 g l"
#guard power "664072512921329@20 0 1/3 0 = 8863497.759130856 0.0 g e"
#guard power "-1@-33 1@-33 -4 0 = -1.361129467683754e39 0.0 e e"
#guard power "0 1@-33 4/7 8/5 = -7.076042158523195e-8 1.5521337732670656e-7 g l"
#guard power "4216012851578685@-7 -9@3 3/4 0 = 13748932104.071846 -0.022540875004154616 l l"
#guard power "-1@3 925 8/7 0 = -569.7129243215187 2387.070452720342 l l"
#guard power "-2531452175456825@1 253153901@-1 9/7 0 = -9.687248574857316e19 -1.2147424692934808e20 g l"
#guard power "-1@3 711@-7 4/3 5 = -0.000038039714381041437 0.00005291740464232313 l g"
#guard power "1@3 0 1/3 0 = 2.0 0.0 e e"
#guard power "27@3 0 -9/5 1 = 0.000038649026775280515 -0.00004950274187585644 g g"
#guard power "3@1 0 2 -1 = -7.890100198552435 -35.124725178381155 l l"
#guard power "1@-1 0 -4/9 0 = 1.360790000174377 0.0 l e"
#guard power "352 -936 1 0 = 352.0 -936.0 e e"
#guard power "1013452223 -1013452223 -1 7/5 = 9.240293226599301e-10 -1.8803695050237868e-9 l l"
#guard power "1@-33 141347860816433 -9 0 = 3.291245290473027e-151 -4.440141783647809e-128 l l"
#guard power "-201 -3@-7 -11/3 0 = 1.7930649142651384e-9 -3.1087483033225367e-9 g l"
#guard power "-324 0 -2 0 = 9.525986892242037e-6 0.0 g e"
#guard power "643480435 0 -4/3 0 = 1.800056779548272e-12 0.0 l e"
#guard power "-1@20 -979@3 1 1 = -6348174.439088587 -23233219.297439598 g g"
#guard power "-531995268177823@-7 -1@-33 -1/2 0 = 6.869631600537998e-30 4.905136530057757e-7 l l"
#guard power "289 -5@-1 -3/2 0 = 0.00020351306834018502 2.6408228457090373e-6 l g"
#guard power "0 -5832 11/5 -3/8 = 97423796.89590591 -44002586.20977937 l l"
#guard power "-1024 0 4/3 0 = -5160.636620369401 -8938.484825880341 l g"
#guard power "7@-33 -9@3 1 0 = 8.149072527885437e-10 -72.0 e e"
#guard power "0 -51 -5/3 0 = -0.0012347537056266761 0.0007128853843264494 l g"
#guard power "-1@-1 -29 -5/6 0 = 0.014801245984506845 0.0585934246672703 l g"
#guard power "-8042737124517277 -123@20 1/2 0 = 0.7190731821084652 -89681308.66862547 l l"
#guard power "3 -5 5/8 0 = 2.407239423256025 -1.8072522383896512 l l"
#guard power "-93323489@-1 5524195171538881@1 -1/4 0 = 0.0000901136525820742 -0.000037326297165943404 l g"
#guard power "3@3 17 -2/7 -1 = -0.6447521047917006 0.28473052171497837 g l"
#guard power "-1@-1 1@-1 1/3 3/5 = 0.18156324866975113 0.11829493001049413 g g"
#guard power "-8 -6 -9/8 0 = -0.07091298938828944 0.024387726173627597 l l"
#guard power "1@-1 -1 1/8 0 = 1.0043487816017056 -0.13988966792818922 l l"
#guard power "-733@3 733@3 7/9 -7/12 = -4230.222368989211 1259.2301259334095 l g"
