/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexBigExpFloat.Exp
import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.ToString

/-!
# Tests for `e^z` and `e^z − 1` on `AzComplexBigExpFloat`

Inputs are decimal spellings rounded to nearest at 53 bits; results are the decimal outputs of the two
parts with the two comparison tags.  The values were computed independently at 400 bits.
-/

open Azurite Azurite.AzComplexBigExpFloat

private def X (s : String) : AzBigExpFloat := (AzBigExpFloat.ofDecimalString s 53).get!
private def C (a b : String) : AzComplexBigExpFloat := ⟨X a, X b⟩
private def D (r : Rounded) : String × String × Ordering × Ordering :=
  (toString r.1.re, toString r.1.im, r.2.1, r.2.2)
private def E (z : AzComplexBigExpFloat) := D (expPrecRound z 53 53 .Nearest .Nearest)
private def M (z : AzComplexBigExpFloat) := D (expM1PrecRound z 53 53 .Nearest .Nearest)
private def inf : AzBigExpFloat := .infinity true
private def ninf : AzBigExpFloat := .infinity false
private def P2 (e : Int) : AzBigExpFloat := .powerOf2 (AzInt.ofInt e)

/-! ## Ordinary arguments -/

#guard E (C "1.1" "2.3") == ("-2.0016037856990585", "2.2402222623010695", .lt, .gt)
#guard M (C "1.1" "2.3") == ("-3.0016037856990585", "2.2402222623010695", .lt, .gt)
#guard E (C "0" "1e-5") == ("0.99999999995", "9.999999999833334e-6", .lt, .lt)
#guard M (C "0" "1e-5") == ("-4.999999999958334e-11", "9.999999999833334e-6", .lt, .lt)
#guard E (C "1e-3" "-2e-3") == ("1.0009984981663753", "-0.00200199966566635", .lt, .lt)
#guard M (C "1e-3" "-2e-3") == ("0.000998498166375342", "-0.00200199966566635", .gt, .lt)

/-! ## The parts are rounded independently -/

#guard D (expPrecRound (C "1.1" "2.3") 10 53 .Floor .Nearest)
  == ("-2.004", "2.2402222623010695", .lt, .gt)
#guard D (expPrecRound (C "1.1" "2.3") 10 53 .Ceiling .Floor)
  == ("-2.0", "2.240222262301069", .gt, .lt)

/-! ## Real arguments -/

#guard E (C "1" "0") == ("2.718281828459045", "0.0", .lt, .eq)
#guard M (C "1" "0") == ("1.7182818284590453", "0.0", .gt, .eq)
#guard E zero == ("1.0", "0.0", .eq, .eq)
#guard M zero == ("0.0", "0.0", .eq, .eq)

/-! ## Cancellation in the real part of `e^z − 1`

At `a = b²/2` the real part is `−b⁴/12 + …`; for `b = 2^(−10^9)` the parts of `e^z − 1` could never be
found from `e^a` and `cos b`. -/

#guard M (C "0.02" "0.2") == ("-0.0001347639709285072", "0.20268271749934028", .lt, .lt)
#guard
  let r := expM1PrecRound ⟨P2 (-2000000001), P2 (-1000000000)⟩ 53 53 .Nearest .Nearest
  (toString (r.1.re <<< AzInt.ofInt 4000000000), toString (r.1.im <<< AzInt.ofInt 1000000000),
    r.2.1, r.2.2) == ("-0.08333333333333333", "1.0", .gt, .lt)
#guard
  let r := expPrecRound ⟨P2 (-2000000001), P2 (-1000000000)⟩ 53 53 .Ceiling .Ceiling
  (toString r.1.re, r.2.1, r.2.2) == ("1.0", .gt, .gt)

/-! ## Far left: `e^a cos b − 1` is `−1` and a little more or less -/

#guard (D (expM1PrecRound (C "-1e30" "2") 53 53 .Floor .Nearest)).1 == "-1.0000000000000002"
#guard (D (expM1PrecRound (C "-1e30" "2") 53 53 .Ceiling .Nearest)).1 == "-1.0"
#guard (D (expM1PrecRound (C "-500" "2") 53 53 .Floor .Nearest)).1 == "-1.0000000000000002"
#guard (D (expM1PrecRound (C "-500" "2") 53 53 .Ceiling .Nearest)).1 == "-1.0"
#guard (D (expM1PrecRound (C "-500" "1") 53 53 .Floor .Nearest)).1 == "-1.0"
#guard (D (expM1PrecRound (C "-500" "1") 53 53 .Ceiling .Nearest)).1 == "-0.9999999999999999"

/-! ## Special values -/

#guard E ⟨.nan, .zero⟩ == ("NaN", "0.0", .eq, .eq)
#guard M ⟨.nan, .zero⟩ == ("NaN", "0.0", .eq, .eq)
#guard E ⟨inf, .zero⟩ == ("Infinity", "0.0", .eq, .eq)
#guard E ⟨ninf, X "1"⟩ == ("0.0", "0.0", .eq, .eq)
#guard E ⟨ninf, .nan⟩ == ("0.0", "0.0", .eq, .eq)
#guard M ⟨ninf, .nan⟩ == ("-1.0", "0.0", .eq, .eq)
#guard E ⟨inf, X "1"⟩ == ("Infinity", "Infinity", .eq, .eq)
#guard E ⟨inf, X "2"⟩ == ("-Infinity", "Infinity", .eq, .eq)
#guard M ⟨inf, X "4"⟩ == ("-Infinity", "-Infinity", .eq, .eq)
#guard E ⟨inf, X "-1"⟩ == ("Infinity", "-Infinity", .eq, .eq)
#guard E ⟨inf, .nan⟩ == ("Infinity", "NaN", .eq, .eq)
#guard E ⟨inf, inf⟩ == ("Infinity", "NaN", .eq, .eq)
#guard E ⟨X "1", inf⟩ == ("NaN", "NaN", .eq, .eq)
#guard E ⟨.nan, X "1"⟩ == ("NaN", "NaN", .eq, .eq)

/-! ## Results extremely close to a number with few bits

The precision that would separate them from it is about `10^22` bits, so these only finish because the
difference itself is enclosed. -/

/-- `2^(−10^22)`. -/
private def e : AzBigExpFloat := .powerOf2 (-AzInt.ofInt (10 ^ 22))
private def half (x : AzBigExpFloat) : AzBigExpFloat := x >>> AzInt.ofInt 1
private def ee : AzBigExpFloat := AzBigExpFloat.exactMul e e

-- `e^(ei) − 1 = −e²/2 + e⁴/24 + (e − e³/6)i`
#guard
  let r := expM1PrecRound ⟨.zero, e⟩ 10 10 .Nearest .Nearest
  r.1.re.eqIEEE (-half ee) && r.1.im.eqIEEE e && r.2 == (.lt, .gt)
#guard
  let r := expM1PrecRound ⟨.zero, e⟩ 10 10 .Ceiling .Floor
  AzBigExpFloat.lt (-half ee) r.1.re && AzBigExpFloat.lt r.1.im e && r.2 == (.gt, .lt)
-- `e^(e + ei) − 1 = e − e³/3 + (e + e²)i`
#guard
  let r := expM1PrecRound ⟨e, e⟩ 10 10 .Nearest .Nearest
  r.1.re.eqIEEE e && r.1.im.eqIEEE e && r.2 == (.gt, .lt)
-- `e` much smaller than the other part
#guard
  let r := expPrecRound ⟨P2 (-20), e⟩ 10 10 .Nearest .Nearest
  toString r.1.re == "1.0" && r.1.im.eqIEEE e && r.2 == (.lt, .lt)
#guard
  let r := expM1PrecRound ⟨e, P2 (-20)⟩ 10 53 .Nearest .Nearest
  toString r.1.im == "9.536743164061055e-7"
