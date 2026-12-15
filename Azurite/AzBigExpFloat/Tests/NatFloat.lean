/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.NatFloat
import Azurite.AzNat.ParseBase

namespace Azurite.AzNat

private def P (s : String) : AzNat := (AzNat.parse s).get!
private def R (x : Option (AzNat × Ordering)) : Option (String × Ordering) :=
  x.map fun r => (r.1.toString, r.2)

/-! `#guard` tests for `AzNat` ↔ `Float`/`Float32` and the scientific mantissa. -/

private def two53p1 : AzNat := P "9007199254740993"
private def two1024 : AzNat := P "179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216"
-- halfway between the largest finite `Float` and `2^1024`, and one below it
private def half : AzNat := P "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792"
private def halfM1 : AzNat := P "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791"
private def maxF : Float := 1.7976931348623157e308

-- `toFloatRound`: 2^53 + 1 in every mode
#guard toFloatRound two53p1 .Nearest == (9007199254740992.0, .lt)
#guard toFloatRound two53p1 .Floor == (9007199254740992.0, .lt)
#guard toFloatRound two53p1 .Down == (9007199254740992.0, .lt)
#guard toFloatRound two53p1 .Ceiling == (9007199254740994.0, .gt)
#guard toFloatRound two53p1 .Up == (9007199254740994.0, .gt)
#guard toFloatRound 0 .Nearest == (0.0, .eq) ∧ toFloatRound 1 .Floor == (1.0, .eq)
-- overflow: `2^1024` is `∞` under `Nearest`/`Ceiling`/`Up`, the largest finite value otherwise
#guard (toFloatRound two1024 .Nearest).1.isInf ∧ (toFloatRound two1024 .Nearest).2 == .gt
#guard (toFloatRound two1024 .Up).1.isInf ∧ (toFloatRound two1024 .Ceiling).1.isInf
#guard toFloatRound two1024 .Floor == (maxF, .lt) ∧ toFloatRound two1024 .Down == (maxF, .lt)
-- `Nearest` is `∞` from halfway between the largest finite value and `2^1024`
#guard (toFloatRound half .Nearest).1.isInf
#guard toFloatRound halfM1 .Nearest == (maxF, .lt)
-- exact conversion
#guard toFloat? (P "9007199254740992") == some 9007199254740992.0
#guard toFloat? two53p1 == none ∧ toFloat? two1024 == none ∧ toFloat? half == none
#guard convertibleToFloat (P "18446744073709551616") ∧ !convertibleToFloat two53p1

-- `Float32`: 2^24 + 1, overflow at 2^128 and from halfway
#guard toFloat32Round (P "16777217") .Nearest == (16777216.0, .lt)
#guard toFloat32Round (P "16777217") .Ceiling == (16777218.0, .gt)
#guard (toFloat32Round (P "340282366920938463463374607431768211456") .Nearest).1.isInf
#guard toFloat32Round (P "340282366920938463463374607431768211456") .Down ==
  (3.4028234663852886e38, .lt)
#guard (toFloat32Round (P "340282356779733661637539395458142568448") .Nearest).1.isInf
#guard toFloat32Round (P "340282356779733661637539395458142568447") .Nearest ==
  (3.4028234663852886e38, .lt)
#guard toFloat32? (P "16777217") == none ∧ toFloat32? (P "16777216") == some 16777216.0

-- `ofFloatRound`
#guard R (ofFloatRound 2.5 .Nearest) = some ("2", .lt)
#guard R (ofFloatRound 3.5 .Nearest) = some ("4", .gt)
#guard R (ofFloatRound 2.5 .Floor) = some ("2", .lt) ∧ R (ofFloatRound 2.5 .Ceiling) = some ("3", .gt)
#guard R (ofFloatRound 1e20 .Floor) = some ("100000000000000000000", .eq)
#guard R (ofFloatRound maxF .Down) = some ("179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858368", .eq)
-- negative inputs (also `−∞`): `0` (`gt`) under `Ceiling`/`Down`/`Nearest`, `none` otherwise
#guard R (ofFloatRound (-1.5) .Ceiling) = some ("0", .gt) ∧ R (ofFloatRound (-1.5) .Down) = some ("0", .gt)
#guard R (ofFloatRound (-1.5) .Nearest) = some ("0", .gt)
#guard ofFloatRound (-1.5) .Floor = none ∧ ofFloatRound (-1.5) .Up = none
#guard R (ofFloatRound (-1.0 / 0.0) .Down) = some ("0", .gt) ∧ ofFloatRound (-1.0 / 0.0) .Floor = none
-- `NaN`, `+∞`; zeros
#guard ofFloatRound (0.0 / 0.0) .Down = none ∧ ofFloatRound (1.0 / 0.0) .Down = none
#guard R (ofFloatRound (-0.0) .Floor) = some ("0", .eq)
-- exact conversion: nonnegative integers only
#guard (ofFloat? 3.0).map AzNat.toString = some "3" ∧ ofFloat? 3.5 = none ∧ ofFloat? (-3.0) = none
#guard (ofFloat? (-0.0)).map AzNat.toString = some "0"
#guard Float.convertibleToAzNat 1e300 ∧ !Float.convertibleToAzNat 0.5
#guard R (ofFloat32Round (2.5 : Float32) .Up) = some ("3", .gt)
#guard (ofFloat32? (16777216.0 : Float32)).map AzNat.toString = some "16777216"
#guard !Float32.convertibleToAzNat (-1.0 : Float32)

-- scientific mantissa and exponent: 3 = 1.5 · 2^1; 2^53 + 1 rounds; 2^54 − 1 carries to 2^54
#guard sciMantissaAndExponentRound (P "3") .Nearest == some (1.5, 1, .eq)
#guard sciMantissaAndExponentRound two53p1 .Ceiling == some (1.0000000000000002, 53, .gt)
#guard sciMantissaAndExponentRound two53p1 .Floor == some (1.0, 53, .lt)
#guard sciMantissaAndExponentRound (P "18014398509481983") .Nearest == some (1.0, 54, .gt)
#guard sciMantissaAndExponentRound 0 .Nearest == none
#guard sciMantissaAndExponentExact (P "3") == some (1.5, 1) ∧ sciMantissaAndExponentExact two53p1 == none
#guard sciMantissa (P "3") == some 1.5 ∧ sciExponent (P "18014398509481983") == some 54
#guard sciMantissaAndExponentRound (P "2") .Nearest == some (1.0, 1, .eq)
#guard sciMantissaAndExponentRound32 (P "16777217") .Up == some (1.0000001192092896, 24, .gt)
#guard sciExponent32 (P "33554431") == some 25
-- back from a mantissa in `[1, 2)`
#guard R (ofSciMantissaAndExponentRound 1.5 1 .Nearest) = some ("3", .eq)
#guard R (ofSciMantissaAndExponentRound 1.5 0 .Floor) = some ("1", .lt)
#guard R (ofSciMantissaAndExponentRound 1.5 0 .Nearest) = some ("2", .gt)
#guard R (ofSciMantissaAndExponentRound 1.25 1 .Nearest) = some ("2", .lt)
#guard ofSciMantissaAndExponentRound 2.0 1 .Nearest = none ∧ ofSciMantissaAndExponentRound 0.5 1 .Nearest = none
#guard ofSciMantissaAndExponentRound 0.0 1 .Nearest = none ∧ ofSciMantissaAndExponentRound (-1.5) 1 .Nearest = none
#guard ofSciMantissaAndExponentRound (1.0 / 0.0) 1 .Nearest = none
#guard (ofSciMantissaAndExponentExact 1.5 1).map AzNat.toString = some "3" ∧ ofSciMantissaAndExponentExact 1.5 0 = none
#guard (ofSciMantissaAndExponent 1.5 100).map AzNat.toString = some "1901475900342344102245054808064"
#guard R (ofSciMantissaAndExponentRound32 (1.5 : Float32) 1 .Nearest) = some ("3", .eq)

end Azurite.AzNat
