/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Tan
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `tan z` and `tanh z` on `AzComplexBigExpFloat`

The directions of the specification's table for tiny arguments (a part is next to `a` or `b`) and for a large real part (next
to `±1`), and a sample of 700 results whose 1,400 parts and comparisons all agreed with mpmath at 12,000 bits or more
(2026-12-27).
-/

open Azurite

/-- `m` or `m@e`, which is `m · 2^e`. -/
private def f (s : String) : AzBigExpFloat := match s with
  | "inf" => .infinity true | "-inf" => .infinity false | "nan" => .nan
  | _ => match s.splitOn "@" with
    | [m, e] => (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!)) <<< AzInt.ofInt e.toInt!
    | _ => AzBigExpFloat.ofAzInt (AzInt.ofInt s.toInt!)

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def run (fn a b : String) (p : Nat) : AzComplexBigExpFloat.Rounded :=
  if fn == "tan" then AzComplexBigExpFloat.tanPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  else AzComplexBigExpFloat.tanhPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of `tan (a + bi)` or `tanh (a + bi)` with 53 bits, to nearest, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b 53; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Tiny arguments: `a = m ε`, `b = n ε` with `ε = 2^(−10^22)` -/

/-- The parts of `tanh ((m + ni) ε)` are rounded to `m ε` and `n ε`, with these comparisons. -/
private def tiny (m n : String) (c : String) : Bool :=
  let e := "@-10000000000000000000000"
  let t := run "tanh" (m ++ e) (n ++ e) 20
  t.1.re.eqIEEE (f (m ++ e)) && t.1.im.eqIEEE (f (n ++ e)) && s!"{tag t.2.1} {tag t.2.2}" == c

#guard tiny "1" "1" "l g"
#guard tiny "2" "1" "g g"
#guard tiny "1" "2" "l l"
#guard tiny "3" "2" "l g"
#guard tiny "2" "3" "l g"
#guard value "tanh 1 1@-10000000000000000000000 = 0.7615941559557649 1.7150449735020966e-3010299956639811952138 l g"
#guard value "tanh 1@-10000000000000000000000 1 = 1.398875658140677e-3010299956639811952137 1.5574077246549023 l g"

/-! ## A large real part: next to `±1`, from the side given by the sign of `cos 2b` -/

/-- The real part of `tanh (a + bi)` is `x`, with this comparison, and the imaginary part has this sign. -/
private def large (a b x c : String) (neg : Bool) : Bool :=
  let t := run "tanh" a b 30
  t.1.re.eqIEEE (f x) && tag t.2.1 == c && t.1.im.isNegative == neg

#guard large "1@70" "1" "1" "l" false
#guard large "1@70" "1@-1" "1" "g" false
#guard large "1@70" "2" "1" "l" true
#guard large "1@70" "3" "1" "g" true
#guard large "-1@70" "1" "-1" "g" false

/-! ## A sample -/

#guard value "tanh -13@-2 -4@-200 = -0.996997635486526 -1.4924570006159787e-62 g l"
#guard value "tanh 86@3 -6@-6 = 1.0 -9.600116113905404e-599 g l"
#guard value "tan 433@0 8693094675366217@-48 = -2.6351820371018875e-27 1.0 g g"
#guard value "tanh 6@-200 -5211843609858275@-385 = 3.733809166716685e-60 -6.613677973502768e-101 g l"
#guard value "tan 6@-100 19@-100 = 4.733165431326071e-30 1.4988357199199224e-29 g g"
#guard value "tan 7@-200 2@-200 = 4.356110694502799e-60 1.2446030555722283e-60 l l"
#guard value "tanh 2335459767587937@-51 8925908670486789@-49 = 0.7834855347773885 0.058210925706615575 g g"
#guard value "tan 551@0 551@0 = 3.2888079068718255e-479 1.0 g l"
#guard value "tanh -5@-2 6@-1 = -0.8530474166065063 -0.03939613440262601 l g"
#guard value "tan 915@-3 -14@-4 = 0.25959979275597816 -1.3093315872651938 l l"
#guard value "tanh -914594541@-30 5377920575839229@-54 = -0.724668878645439 0.15341312236330604 g l"
#guard value "tanh -652095764099361@-50 5@-9 = -0.5221034986819312 0.007104003634729052 g l"
#guard value "tanh -1@-200 -5@-200 = -6.223015277861142e-61 -3.111507638930571e-60 g g"
#guard value "tanh -200@-4 -6@1 = -0.9999999999882181 2.5153242913451763e-11 l l"
#guard value "tanh -694@-4 -319@-4 = -1.0 -3.476106902277143e-38 g l"
#guard value "tan 1023486816507705@-53 -3660737097187281@-52 = 0.06234935532471508 -0.6759333243238724 l l"
#guard value "tanh -5@-3 -1187248963071775@-55 = -0.5550168818448519 -0.022817770641622027 g g"
#guard value "tanh 26@-100 -32@-97 = 2.0510383535746307e-29 -2.0194839173657902e-28 l g"
#guard value "tanh -441787757@-30 7074237752028440@-53 = -0.6766418512115464 0.7363123013973157 l g"
#guard value "tanh -3897307@-30 700550599@-40 = -0.0036296355234075976 0.0006371387503974068 g g"
#guard value "tanh -936@0 -8960494079240319068298790006392@-100 = -1.0 -2.0033640343315366e-813 l g"
#guard value "tan -12@0 -6@-9 = 0.6357373187495494 -0.016455182914193088 g l"
#guard value "tan 2830429505841693@-54 -3294198@-20 = 0.0011503441155312026 -0.9964536368358227 g l"
#guard value "tanh -6@-3 -6@-7 = -0.6359820237580104 -0.027960639040696067 g g"
#guard value "tan 693664123564409@-51 38@2 = 1.0897479547323674e-132 1.0 l g"
#guard value "tan 2470648@-20 2@-200 = -1.0000018954255487 2.4892108292537873e-60 l g"
#guard value "tan -209903521@-80 839068325472479@-235 = -1.736281230778173e-16 1.5196666961374581e-56 g l"
#guard value "tan 3@-40 -7@-38 = 2.7284841053187847e-12 -2.546585164964199e-11 g l"
#guard value "tan -385@-3 -1991220906497848681844175556976@-100 = -0.0812948248798749 -1.033556290136411 l g"
#guard value "tan -9@-1 632@-3 = -1.983919060100025e-69 1.0 g l"
#guard value "tan -2626679352053923@-131 7404765548563435@-309 = -9.648896061752916e-25 7.099743391897362e-78 g l"
#guard value "tanh -4@-200 6@-900 = -2.4892061111444567e-60 7.098313117000648e-271 l g"
#guard value "tan 34@-700 22@-700 = 6.463711325403543e-210 4.1824014458493516e-210 g l"
#guard value "tan 12@-5 -1@0 = 0.15168141302450097 -0.8070657711513083 l l"
#guard value "tan -5@-5 5@-11 = -0.15753314505021312 0.002501989275528203 l l"
#guard value "tanh -4117748@-20 -217@-2 = -1.0000888378456423 -0.0007713424225796017 l l"
#guard value "tan 5516101816684927@-50 2326048606880567@-134 = -5.288194184070571 3.0936620199501707e-24 l l"
#guard value "tanh 432@-2 3198529767598749@-307 = 1.0 7.641764123271502e-171 g g"
#guard value "tanh -7@-9 123@3 = -0.022663156301268392 0.8108930231285828 g l"
#guard value "tanh 8@1 3982441812995697363688351113952@-100 = 0.9999999999999747 -8.589776918954259e-45 g l"
#guard value "tan -995610453248924340922087778488@-100 -8042@-10 = -3.016844994568777e-7 -0.9999999999999545 l g"
#guard value "tanh -5032158657902439@-391 -5032158657902439@-391 = -9.977598429609975e-103 -9.977598429609975e-103 g l"
#guard value "tan -5@-4 3@-200 = -0.32308624435174554 2.0617808979659494e-60 l g"
#guard value "tan -4318447605250125@-145 8946616080811331@-53 = -4.108110800619238e-29 0.7587548719368215 g l"
#guard value "tan 6@-8 -2@-20 = 0.023441792477512314 -1.9083967545191716e-6 l l"
#guard value "tanh 5154333380700873@-266 5@-20 = 4.347040221278774e-65 4.76837158206739e-6 g g"
#guard value "tan 6@-20 -2197255157544273@-183 = 5.72204589849995e-6 -1.7922198621657362e-40 l g"
#guard value "tanh 9059046@-20 9059046@-20 = 1.000000000000035 -6.265565964805786e-8 l l"
#guard value "tan 10@0 -365@-4 = 2.7976217294472236e-20 -1.0 g l"
#guard value "tan 7964883625991394727376702227904@-100 -868@2 = -2.4635022627113602e-3046 -1.0 g l"
#guard (AzComplexBigExpFloat.tanPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN
