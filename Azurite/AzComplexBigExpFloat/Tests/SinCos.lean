/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.SinCos
import Azurite.AzComplexBigExpFloat.ToString

/-!
# Tests for `sin z` and `cos z` on `AzComplexBigExpFloat`

Values, arguments with extremely small parts (where a part is next to `a`, `1`, `ab` or `b`), special values, and a sample
of 600 results whose 1,200 parts and comparisons all agreed with mpmath at 9,000 bits (2026-12-26).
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

/-- `fn a b = x y c d`: the parts of `sin (a + bi)` or `cos (a + bi)` with 53 bits, to nearest, and the comparisons with the
exact values (`e`, `l` or `g`). -/
private def value (l : String) : Bool :=
  match l.splitOn " = " with
  | [z, r] =>
    match z.splitOn " " with
    | [fn, a, b] =>
      let t := if fn == "sin" then AzComplexBigExpFloat.sinPrecRound ⟨f a, f b⟩ 53 53 .Nearest .Nearest
        else AzComplexBigExpFloat.cosPrecRound ⟨f a, f b⟩ 53 53 .Nearest .Nearest
      s!"{t.1.re} {t.1.im} {tag t.2.1} {tag t.2.2}" == r
    | _ => false
  | _ => false

/-! ## Values -/

#guard value "cos -1@40 -30 = -4883740641373.814 2167778146671.3315 l g"
#guard value "cos -5@-3 7@-2 = 2.403847398457989 1.6326638360829366 g g"
#guard value "cos 0 0 = 1.0 0.0 e e"
#guard value "cos 0 3 = 10.067661995777765 0.0 l e"
#guard value "cos 1 1 = 0.833730025131149 -0.9888977057628651 l g"
#guard value "cos 1@-30 1@-30 = 1.0 -8.673617379884035e-19 g l"
#guard value "cos 3 0 = -0.9899924966004454 0.0 g e"
#guard value "sin 0 0 = 0.0 0.0 e e"
#guard value "sin 0 3 = 0.0 10.017874927409903 e g"
#guard value "sin 1 1 = 1.2984575814159773 0.6349639147847361 g g"
#guard value "sin 1000000 20 = -84902332.9365461 227239764.50257748 l l"
#guard value "sin 1@-30 1@-30 = 9.313225746154785e-10 9.313225746154785e-10 l g"
#guard value "sin 3 -2 = 0.5309210862485199 3.59056458998578 g l"
#guard value "sin 3 0 = 0.1411200080598672 0.0 l e"

/-! ## Extremely small parts -/

#guard value "cos -3@-10000000000000000000000 3@-10000000000000000000000 = 1.0 1.5008870816307042e-6020599913279623904274 g g"
#guard value "cos 1@-10000000000000000000000 1@-10000000000000000000000 = 1.0 -1.6676523129230047e-6020599913279623904275 g l"
#guard value "cos 1@-10000000000000000000000 2 = 3.7621956910836314 -1.481097318509149e-3010299956639811952137 l g"
#guard value "cos 2 1@-10000000000000000000000 = -0.4161468365471424 -3.713288710216036e-3010299956639811952138 l l"
#guard value "cos 3@-10000000000000000000000 -1@-10000000000000000000000 = 1.0 5.002956938769014e-6020599913279623904275 g g"
#guard value "sin 1@-10000000000000000000000 1@-10000000000000000000000 = 4.0836898914131625e-3010299956639811952138 4.0836898914131625e-3010299956639811952138 l g"
#guard value "sin 1@-10000000000000000000000 2 = 1.5363640513196382e-3010299956639811952137 3.6268604078470186 l l"
#guard value "sin 1@-10000000000000000000000 3@-10000000000000000000000 = 4.0836898914131625e-3010299956639811952138 1.2251069674239487e-3010299956639811952137 l l"
#guard value "sin 2 1@-10000000000000000000000 = 0.9092974268256817 -1.699414629751131e-3010299956639811952138 g l"
#guard value "sin 5@-10000000000000000000000 -5@-10000000000000000000000 = 2.0418449457065812e-3010299956639811952137 -2.0418449457065812e-3010299956639811952137 l l"

-- Between the two comparisons: `sin a cosh b` is above `a` for `3b² > a²` although `a > b`, and `cos a sinh b` is below `b`
-- for `b² < 3a²` although `b > a`.
#guard value "sin 3@-10000000000000000000000 2@-10000000000000000000000 = 1.2251069674239487e-3010299956639811952137 8.167379782826325e-3010299956639811952138 l g"
#guard value "sin 2@-10000000000000000000000 3@-10000000000000000000000 = 8.167379782826325e-3010299956639811952138 1.2251069674239487e-3010299956639811952137 l g"

/-! ## Special values -/

#guard value "cos 0 inf = Infinity 0.0 e e"
#guard value "cos 0 nan = NaN 0.0 e e"
#guard value "cos 1 -inf = Infinity Infinity e e"
#guard value "cos inf -inf = Infinity NaN e e"
#guard value "cos inf 0 = NaN 0.0 e e"
#guard value "cos nan 0 = NaN 0.0 e e"
#guard value "cos nan inf = Infinity NaN e e"
#guard value "sin 0 inf = 0.0 Infinity e e"
#guard value "sin 0 nan = 0.0 NaN e e"
#guard value "sin 1 inf = Infinity Infinity e e"
#guard value "sin 2 nan = NaN NaN e e"
#guard value "sin inf 0 = NaN 0.0 e e"
#guard value "sin inf inf = NaN Infinity e e"
#guard value "sin nan 0 = NaN 0.0 e e"
#guard value "sin nan inf = NaN Infinity e e"
#guard (AzComplexBigExpFloat.sinPrecRound ⟨f "1", f "1"⟩ 0 9 .Nearest .Nearest).1.re.isNaN
#guard (AzComplexBigExpFloat.sinCosPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling)
  == (AzComplexBigExpFloat.sinPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling,
    AzComplexBigExpFloat.cosPrecRound ⟨f "1", f "2"⟩ 30 30 .Floor .Ceiling)

/-! ## A sample -/

#guard value "cos -3@5 -4301857014228427@-51 = -0.622833864393263 -3.249688627957899 l g"
#guard value "cos -145@-20 -713764833@-60 = 0.999999990438937 -8.560980233522344e-14 l g"
#guard value "sin 997@-29 1@-60 = 1.8570572137821967e-6 8.67361737986908e-19 l g"
#guard value "sin -3@5 -4301857014228427@-51 = -3.395279227346038 0.5961265600555499 g g"
#guard value "sin 5@1 -33@-69 = -0.5440211108893698 4.690760119523279e-20 g l"
#guard value "sin -144893253@1 338711@-32 = 0.7236600439072467 0.000054427337652967576 l l"
#guard value "cos 11@-5 1@-1 = 1.0616569855989357 -0.1756195758246748 l l"
#guard value "sin 3@-20 -1@0 = 4.414789108695427e-6 -1.1752011936389917 g g"
#guard value "cos -141481822600703@5 3@-2 = -1.2203955974307157 -0.2745426430756883 l g"
#guard value "sin 3563003294332469@-72 29@-64 = 7.544952953687316e-7 1.572093150103534e-18 g g"
#guard value "sin -1166381673585737@-3 -8278688361038427@-952 = 0.2990081969652331 -2.0752387968591686e-271 l l"
#guard value "cos 722888047@-929 -1@-7 = 1.0000305177333457 1.2445132365585719e-273 l g"
#guard value "sin 21@-5 21@-5 = 0.7463183728736591 0.5580692381186945 g l"
#guard value "cos 31@1 31@1 = 2.8416468273191838e26 3.118735180487462e26 g g"
#guard value "sin -3@-3 -3@-900 = -0.36627252908604757 -3.3025172290446304e-271 l l"
#guard value "cos -1@-7 -559662351@-29 = 1.5943277144960244 -0.009701365578305234 g g"
#guard value "sin -905663387@-7 -905663387@-7 = -3.941202672284739e3072847 -1.6351221822830597e3072848 l g"
#guard value "cos 0 1@-200 = 1.0 0.0 l e"
#guard value "cos -1@0 5@-1 = 3.3132901461132245 5.091071522949698 g l"
#guard value "cos -3@-60 -524925089@-20 = 1.2884797773918872e217 -3.3527341772446156e199 g g"
#guard value "cos -27@1 -27@1 = -1.1737857744077732e23 7.908969729352185e22 g l"
#guard value "sin 23@-3 -301@0 = 6.955056384778827e129 2.546769831244935e130 l l"
#guard value "sin 19@0 -7@-60 = 0.14987720966295234 -6.0029518919128525e-18 g g"
#guard value "sin 1@-200 693@-69 = 6.223015277861142e-61 1.1739876648944603e-18 l l"
#guard value "cos 1049757647@-30 -1@-3 = 0.563334479651935 0.10391929803710365 l g"
#guard value "sin -7854309340948809@-112 -3@3 = -2.0034848261417818e-8 -13244561064.921736 g g"
#guard value "cos 77@-209 -1@1 = 3.7621956910836314 3.3943175685742775e-61 l g"
#guard value "sin 2579740239750259@-52 1@3 = 807.8425039892859 1252.5645343220253 g l"
#guard value "cos 3@-5 945@-4 = 2.226263257998824e25 -2.093257992474662e24 l g"
#guard value "sin 769644671@-89 5@-902 = 1.2434280281366278e-18 1.4788152327084684e-271 g g"
#guard value "cos 19@-11 462732415@-49 = 0.9999569657554712 -7.625662052176627e-9 l g"
#guard value "cos 867108167@-20 845@-4 = -3.3017807884301965e22 2.7806030190557947e22 l l"
#guard value "cos -1@3 8373748577922855@-1 = -7.954532421949766e1818336400118547 5.408852523045373e1818336400118548 l g"
#guard value "cos 1@-2 -1@-5 = 0.969385561981432 0.0077326321497578725 g g"
#guard value "sin -1647181756381491@-52 -1647181756381491@-52 = -0.38183714612506675 -0.3492221764506769 l l"
#guard value "cos -1@3 9@-64 = -0.14550003380861354 4.82698962159984e-19 l l"
#guard value "sin -3@-4 3@-2 = -0.24133323252676822 0.8079042440435916 g l"
#guard value "sin 773853135@-929 -3@0 = 1.7168059150285733e-270 -10.017874927409903 l l"
#guard value "sin -5@-5 -5@-5 = -0.157518457739969 -0.15497533344776207 l l"
#guard value "sin 1@-60 -1@0 = 1.3384091012695988e-18 -1.1752011936438014 l g"
#guard value "cos -1@-200 -1@-200 = 1.0 -3.8725919148493183e-121 g l"
#guard value "sin -1@-3 7@-22 = -0.12467473338540132 1.6559085060616797e-6 g l"
#guard value "sin -13@-1 1@0 = -0.33194748777999405 1.1476869434533392 g l"
#guard value "cos 5@-2 -844355555@-29 = 0.7926082125583254 2.188517155915151 g g"
#guard value "cos 3@-20 -1@0 = 1.5430806348089283 3.3622775849595973e-6 l g"
#guard value "cos -5274635912195309@-52 -651@3 = 1.2434510659311992e2261 -2.9443880222878165e2261 g l"
#guard value "cos -9@0 371@-200 = -0.9111302618846769 9.514738827108722e-59 g l"
#guard value "sin 7@-7 0 = 0.05466024488506646 0.0 l e"
