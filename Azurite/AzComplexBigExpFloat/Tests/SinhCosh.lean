/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.SinhCosh
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `sinh z` and `cosh z` on `AzComplexBigExpFloat`

The directions for tiny arguments (a part is next to `a`, `b`, `1` or `ab`), and a sample of 500 results whose 1,000 parts and
comparisons all agreed with mpmath at 12,000 bits or more (2026-12-27).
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
  if fn == "sinh" then AzComplexBigExpFloat.sinhPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest
  else AzComplexBigExpFloat.coshPrecRound ⟨f a, f b⟩ p p .Nearest .Nearest

/-- `fn a b = x y c d`: the parts of `sinh (a + bi)` or `cosh (a + bi)` with 53 bits, to nearest, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] => let t := run fn a b 53; s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Tiny arguments: `a = m ε`, `b = n ε` with `ε = 2^(−10^22)` -/

/-- The parts of the function at `(m + ni) ε` are rounded to `m ε` and `n ε` (`sinh`), or `1` and `m n ε²` (`cosh`), with these
comparisons. -/
private def tiny (fn m n : String) (c : String) : Bool :=
  let a := f (m ++ "@-10000000000000000000000")
  let b := f (n ++ "@-10000000000000000000000")
  let t := run fn (m ++ "@-10000000000000000000000") (n ++ "@-10000000000000000000000") 20
  let (x, y) := if fn == "sinh" then (a, b) else (f "1", AzBigExpFloat.exactMul a b)
  t.1.re.eqIEEE x && t.1.im.eqIEEE y && s!"{tag t.2.1} {tag t.2.2}" == c

#guard tiny "sinh" "1" "1" "g l"
#guard tiny "sinh" "2" "1" "l l"
#guard tiny "sinh" "1" "2" "g g"
#guard tiny "sinh" "3" "2" "g l"
#guard tiny "sinh" "2" "3" "g l"
#guard tiny "sinh" "1" "3" "g g"
#guard tiny "cosh" "1" "1" "g g"
#guard tiny "cosh" "2" "1" "l l"
#guard tiny "cosh" "1" "2" "g g"
#guard tiny "cosh" "3" "2" "l l"
#guard tiny "cosh" "2" "3" "g g"
#guard tiny "cosh" "1" "3" "g g"

/-! ## A sample -/

#guard value "cosh 6@-200 -5211843609858275@-385 = 1.0 -2.4694211443176866e-160 l l"
#guard value "sinh -2626679352053923@-131 7404765548563435@-309 = -9.648896061752916e-25 7.099743391897362e-78 g l"
#guard value "sinh 551@0 551@0 = -3.386972398759345e238 -9.292765596506095e238 l l"
#guard value "cosh -652095764099361@-50 5@-9 = 1.1724085680026761 -0.005977496183626525 g l"
#guard value "sinh 3@-40 -7@-38 = 2.7284841053187847e-12 -2.546585164964199e-11 g l"
#guard value "sinh 1023486816507705@-53 -3660737097187281@-52 = 0.0782811960510162 -0.7309407916103399 l l"
#guard value "sinh 2830429505841693@-54 -3294198@-20 = -0.15776766595730382 -6.355985128417154e-7 l l"
#guard value "cosh -13@-2 -4@-200 = 12.914557062512392 3.2050477367640142e-59 l g"
#guard value "sinh -995610453248924340922087778488@-100 -8042@-10 = -0.00040480844927367847 -1.324608945423063 g g"
#guard value "sinh -385@-3 -1991220906497848681844175556976@-100 = -3.370600376522546e-11 -3.975501722185939e20 l l"
#guard value "sinh -12@0 -6@-9 = -81371.80802805627 -953.6195290381629 l l"
#guard value "sinh 7@-200 2@-200 = 4.356110694502799e-60 1.2446030555722283e-60 l l"
#guard value "cosh -200@-4 -6@1 = 113218.74075465983 -71991.26041741238 l g"
#guard value "cosh -5@-2 6@-1 = -1.869525468790527 -0.2260628335233076 l l"
#guard value "cosh -4117748@-20 -217@-2 = -16.889415966992647 -18.938916361842036 g l"
#guard value "sinh 6@-20 -2197255157544273@-183 = 5.722045898468725e-6 -1.792219862136396e-40 l g"
#guard value "sinh -209903521@-80 839068325472479@-235 = -1.736281230778173e-16 1.5196666961374581e-56 g l"
#guard value "sinh -5@-5 5@-11 = -0.15688609187289093 0.002471266799747874 l g"
#guard value "sinh 693664123564409@-51 38@2 = 0.11236072628440204 0.9779550929189782 l l"
#guard value "cosh -5@-3 -1187248963071775@-55 = 1.2011012685006843 0.02195879724821375 g l"
#guard value "cosh 2335459767587937@-51 8925908670486789@-49 = -1.5705445552382142 -0.18142638688001708 g l"
#guard value "sinh 6@-100 19@-100 = 4.733165431326071e-30 1.4988357199199224e-29 g g"
#guard value "cosh -936@0 -8960494079240319068298790006392@-100 = 1.1170948970797178e406 1.1170948970797178e406 g g"
#guard value "cosh -7@-9 123@3 = -0.7767016010898858 0.00861297849027049 l l"
#guard value "cosh -914594541@-30 5377920575839229@-54 = 1.3239663209490504 -0.281938540695721 l l"
#guard value "cosh 432@-2 3198529767598749@-307 = 4.0065821320002953e46 4.914912357807355e-31 l g"
#guard value "sinh 5516101816684927@-50 2326048606880567@-134 = 67.09301103673985 7.166793373811649e-24 g g"
#guard value "sinh 915@-3 -14@-4 = 1.5074998335386365e49 -1.8051129067463425e49 l g"
#guard value "cosh 26@-100 -32@-97 = 1.0 -4.142038968944376e-57 g l"
#guard value "cosh -3897307@-30 700550599@-40 = 1.0000063842072373 -2.312625734086993e-6 g g"
#guard value "cosh -4@-200 6@-900 = 1.0 -1.766916438965487e-330 l g"
#guard value "sinh -9@-1 632@-3 = 40.32139051029435 -19.991341028684094 l g"
#guard value "sinh -4318447605250125@-145 8946616080811331@-53 = -5.286047130751893e-29 0.8378178597206997 g l"
#guard value "cosh 5154333380700873@-266 5@-20 = 0.9999999999886313 2.0728303056542683e-70 l l"
#guard value "sinh -5@-4 3@-200 = -0.31761115611357726 1.9588062940112614e-60 g l"
#guard value "cosh 9059046@-20 9059046@-20 = -1997.5135593976381 1997.5146168869023 l g"
#guard value "cosh 8@1 3982441812995697363688351113952@-100 = -4443055.260253993 7.534024523016808e-25 l g"
#guard value "sinh 12@-5 -1@0 = 0.20739561710367385 -0.9013335224089803 g l"
#guard value "cosh 86@3 -6@-6 = 3.102145979772403e298 -2.916812215559259e297 l l"
#guard value "cosh -694@-4 -319@-4 = 1.596976764069377e18 3.046261308246888e18 g l"
#guard value "cosh -5032158657902439@-391 -5032158657902439@-391 = 1.0 9.955247042255543e-205 g l"
#guard value "sinh 7964883625991394727376702227904@-100 -868@2 = -229.63090469039656 137.68529455177665 g l"
#guard value "sinh 34@-700 22@-700 = 6.463711325403543e-210 4.1824014458493516e-210 g l"
#guard value "cosh -1@-200 -5@-200 = 1.0 1.936295957424659e-120 g g"
#guard value "sinh 433@0 8693094675366217@-48 = 4.829726844171943e187 -2.841835644918474e187 l g"
#guard value "cosh -6@-3 -6@-7 = 1.2932611635652669 0.038531982357991656 g g"
#guard value "sinh 10@0 -365@-4 = -7502.572119629679 8062.425843263632 g g"
#guard value "sinh 6@-8 -2@-20 = 0.023439645826105304 -1.9078725257408207e-6 l g"
#guard value "cosh -441787757@-30 7074237752028440@-53 = 0.7678084675715101 -0.2992153787399818 l l"
#guard value "sinh 2470648@-20 2@-200 = 5.2279668802447254 6.62470742282507e-60 g l"
#guard (AzComplexBigExpFloat.coshPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN
#guard (AzComplexBigExpFloat.sinhCoshPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling)
  == (AzComplexBigExpFloat.sinhPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling,
    AzComplexBigExpFloat.coshPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling)
