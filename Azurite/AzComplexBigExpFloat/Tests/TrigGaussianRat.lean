/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.TrigGaussianRat
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for the trigonometric and hyperbolic functions of a Gaussian rational

A sample of 480 results that all agreed, with their comparisons, with mpmath at 6,000 bits or more (2026-12-27).
-/

open Azurite

/-- `n/d` or `n/d@e`, which is `n/d · 2^e`. -/
private def q (s : String) : AzRat :=
  let (m, e) := match s.splitOn "@" with | [m, e] => (m, e.toInt!) | _ => (s, 0)
  let r : AzRat := match m.splitOn "/" with
    | [a, b] => .ofAzInts (AzInt.ofInt a.toInt!) (AzInt.ofInt b.toInt!)
    | _ => (AzInt.ofInt m.toInt!).toAzRat
  if e < 0 then r >>> e.natAbs else r <<< e.natAbs

private def tag : Ordering → String
  | .eq => "e" | .lt => "l" | .gt => "g"

private def run (fn a b : String) : AzComplexBigExpFloat.Rounded := match fn with
  | "sin" => AzComplexBigExpFloat.sinGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "cos" => AzComplexBigExpFloat.cosGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "sinh" => AzComplexBigExpFloat.sinhGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "cosh" => AzComplexBigExpFloat.coshGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | "tan" => AzComplexBigExpFloat.tanGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest
  | _ => AzComplexBigExpFloat.tanhGaussianRatPrecRound (.ofParts (q a) (q b)) 53 53 .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of the function at `a + bi` with 53 bits, to nearest, and the comparisons with the exact values
(`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

#guard value "sin 684458927/309448984 -229288205/906543747 = 0.8272301109410741 0.15288040395819813 g g"
#guard value "sin -53/7 0 = -0.9603467536818974 0.0 l e"
#guard value "sin 2201/21 2/1@-200 = -0.9073624356109946 -5.231678402521183e-61 g g"
#guard value "sin 1173211662646216081766506/922158572845197730298023 -292429421296599554859804/659932213575519262025525 = 1.0511439169168437 -0.1346451089497705 g g"
#guard value "sin -1861/28 10/33 = 0.49317518050238124 -0.27136272640415493 g g"
#guard value "sin 0 -7/7@-200 = 0.0 -6.223015277861142e-61 e g"
#guard value "sin -1223/14 -676337976232211938506452/402446949650540796997115 = 1.58529041032779 -2.1276135766748654 l l"
#guard value "sin -37/31 803929541/32792764 = -20617279450.37265 8169084010.372855 l l"
#guard value "sin 44/32 -1 = 1.5135970811171562 -0.22863269864932348 l l"
#guard value "cos 225332170598957558433802/1010755447388272528782285 55/17 = 12.411650275466375 -2.805053729949533 g g"
#guard value "cos 5/2 -1610/11 = -1.4709570917933852e63 1.0988377458509935e63 l g"
#guard value "cos 46/38 1360/17 = 9.766092799855057e33 -2.592461844628923e34 g g"
#guard value "cos -21/18 1874/9 = 5.288911083834034e89 1.2366815189238924e90 l g"
#guard value "cos -2/1@-60 0 = 1.0 0.0 g e"
#guard value "cos -8/1 -2912/5 = -6.236477488408197e251 -4.240624741815323e252 l l"
#guard value "cos 86129760083264317885634/673391829239494836986163 19/3@-200 = 0.9918313809563093 -5.0272886290654315e-61 g g"
#guard value "cos -566224662/110591798 40/2 = 96153155.03146914 -222712566.97085878 l l"
#guard value "cos 11/2 41/16 = 4.622408105383099 4.547590364531874 l g"
#guard value "sinh 50/28 -56/16 = -2.7139268937090204 1.0754164093508904 l g"
#guard value "sinh 939264337/759423265 921968246/891981589 = 0.8070516184495176 1.6044415939355092 l l"
#guard value "sinh 12/38 163137906261987658362535/195493103859113047938835 = 0.2156114826008125 0.7782103649700381 g g"
#guard value "sinh -465725615/778859419 2/7@-20 = -0.634234787682104 3.226601637577002e-7 g g"
#guard value "sinh -18/2 834083689/591427669 = -647.5151782629723 3999.4645707531213 g g"
#guard value "sinh 7 0 = 548.3161232732465 0.0 l e"
#guard value "sinh 7/1@-100 8/3@-100 = 5.5220263365470826e-30 2.1036290805893647e-30 l l"
#guard value "sinh -2643/3 17/2 = 1.2359862492205566e382 1.639368070599677e382 g l"
#guard value "sinh 2942/25 2365/26 = -6.341402065902027e50 9.237256821482641e49 l l"
#guard value "cosh -2604/6 58/12 = 1.837813564417188e187 1.5121366762865284e188 l g"
#guard value "cosh 5/1@-400 4/3@-400 = 1.0 9.997978759304207e-241 l g"
#guard value "cosh 12/5 -641075028/457349135 = 0.9350829713170478 -5.388283342874053 g l"
#guard value "cosh -704390416897975768129821/948103441464638420466495 -1659/29 = 1.019631325790799 0.49745131018451505 g g"
#guard value "cosh 59/8 -1/1@-200 = 797.7962286128737 -4.964694219148094e-58 l g"
#guard value "cosh 41506987336444722324698/1162192269077929050249401 -4/7 = 0.8416657080014712 -0.019319670219917193 g g"
#guard value "cosh -38/12 -19/1@-60 = 11.885201017857218 1.951720784229308e-16 g g"
#guard value "cosh -5 9/25 = 69.45285510965199 -26.139879112840582 g l"
#guard value "cosh 4/3@-200 24/39 = 0.8165514793701015 4.7898351385233586e-61 l g"
#guard value "tan -4/8 -18/3@-200 = -0.5463024898437905 -4.8481511096774586e-60 g g"
#guard value "tan 0 39/33 = 0.0 0.8280240652015368 e g"
#guard value "tan -26/20 -42/2 = -5.927773229122762e-19 -1.0 g g"
#guard value "tan 0 6/9 = 0.0 0.5827829453479101 e l"
#guard value "tan 0 -1643/11 = 0.0 -1.0 e l"
#guard value "tan 5/3@-400 3/1@-400 = 6.454319858082197e-121 1.1617775744547955e-120 g g"
#guard value "tan 8/1@-100 4/1@-100 = 6.3108872417680944e-30 3.1554436208840472e-30 l l"
#guard value "tan 879781549/894129066 -6 = 0.000011332220344786487 -1.0000047525657805 l l"
#guard value "tan 0 -17/2 = 0.0 -0.999999917201249 e g"
#guard value "tanh -921456550906276175641648/689329233961065280531673 51/3 = -1.1212162545733753 0.08226883336527945 l g"
#guard value "tanh -9/24 -324821413716193661385177/1111768926656721118274645 = -0.38628839976050083 -0.2591376553369667 g l"
#guard value "tanh 2172/21 3/1 = 1.0 -8.135135701720964e-91 g g"
#guard value "tanh -832182911/341956437 1834/21 = -0.9952345650482556 -0.014595442904442668 g l"
#guard value "tanh 44/11 -54/11 = 1.000619831958225 0.00025734821685639966 g l"
#guard value "tanh -34/30 -16/1@-20 = -0.8121570080258258 -5.194106970111608e-6 g l"
#guard value "tanh 6/1@-20 7/1@-20 = 5.722045898630054e-6 6.675720214724343e-6 g l"
#guard value "tanh -347569375/318639871 0 = -0.7971665185557543 0.0 l e"
#guard value "tanh -848773043169948558742473/741272678074125138860691 199332348/503872673 = -0.8586872406370418 0.12496230815450124 l l"

#guard (AzComplexBigExpFloat.sinGaussianRatPrecRound (.ofParts 1 1) 0 9 .Nearest .Nearest).1.re.isNaN
#guard AzComplexBigExpFloat.sinCosGaussianRatPrecRound (.ofParts (q "1/3") (q "2/7")) 30 40 .Floor .Ceiling
  == (AzComplexBigExpFloat.sinGaussianRatPrecRound (.ofParts (q "1/3") (q "2/7")) 30 40 .Floor .Ceiling,
    AzComplexBigExpFloat.cosGaussianRatPrecRound (.ofParts (q "1/3") (q "2/7")) 30 40 .Floor .Ceiling)
