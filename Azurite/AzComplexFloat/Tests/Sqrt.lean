/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Sqrt
import Azurite.AzComplexFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for the square root on `AzComplexFloat`

At 9 bits for the real part and 60 for the imaginary part, in all rounding modes: a sample of 9420 cases that
all agree with Malachite's `ComplexFloat` (2026-12-25).
-/

open Azurite Azurite.AzComplexFloat

/-- A part by name; `m*k` is `m · 2^k`. -/
private def V (s : String) : AzFloat :=
  match s with
  | "0" => .posZero | "-0" => -.posZero | "inf" => .infinity true | "-inf" => .infinity false
  | "nan" => .nan
  | _ => match s.splitOn "*" with
    | [m, k] => .ofBig (AzBigExpFloat.ofAzInt (AzInt.ofInt m.toInt!) <<< AzInt.ofInt k.toInt!)
    | _ => .nan
private def C (a b : String) : AzComplexFloat := ⟨V a, V b⟩
private def Q (s : String) : AzGaussianRat := (AzGaussianRat.parse s).get!
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
/-- A part as `m e k`, the value `m · 2^k` with `1/2 ≤ |m| < 1`. -/
private def ds (x : AzFloat) : String := match x.exponent? with
  | some e => s!"{x.big >>> e}e{e.toInt}"
  | none => toString x
private def sd (r : Rounded) : String := s!"{ds r.1.re} {ds r.1.im} {o r.2.1} {o r.2.2}"

/-! ## Special values and signed zeros -/

#guard sd (sqrtPrecRound (C "0" "1*1073741822") 9 60 .Ceiling .Ceiling)
  == "0.709e536870911 0.707106781186547525e536870911 gt gt"
#guard sd (sqrtPrecRound (C "-0" "-1*-1000") 9 60 .Down .Down)
  == "0.707e-500 -0.707106781186547524e-500 lt gt"
#guard sd (sqrtPrecRound (C "1*-1000" "inf") 9 60 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sd (sqrtPrecRound (C "1*-1000" "0") 9 60 .Ceiling .Ceiling)
  == "0.5e-499 0.0 eq eq"
#guard sd (sqrtPrecRound (C "3*-536870912" "-inf") 9 60 .Ceiling .Ceiling)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "-4*0" "-0") 9 60 .Floor .Floor)
  == "0.0 -0.5e2 eq eq"
#guard sd (sqrtPrecRound (C "-1048575*-20" "-inf") 9 60 .Floor .Floor)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "1*1073741822" "-inf") 9 60 .Down .Down)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "-3*0" "-0") 9 60 .Nearest .Nearest)
  == "0.0 -0.866025403784438647e1 eq lt"
#guard sd (sqrtPrecRound (C "1048575*-20" "-0") 9 60 .Up .Up)
  == "0.5e1 -0.0 gt eq"
#guard sd (sqrtPrecRound (C "3*0" "inf") 9 60 .Ceiling .Ceiling)
  == "Infinity Infinity eq eq"
#guard sd (sqrtPrecRound (C "-1152921504606846977*-60" "inf") 9 60 .Floor .Floor)
  == "Infinity Infinity eq eq"
#guard sd (sqrtPrecRound (C "1*-1000" "0") 9 60 .Nearest .Nearest)
  == "0.5e-499 0.0 eq eq"
#guard sd (sqrtPrecRound (C "nan" "1048575*-20") 9 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sd (sqrtPrecRound (C "inf" "-7*-5") 9 60 .Ceiling .Ceiling)
  == "Infinity -0.0 eq eq"
#guard sd (sqrtPrecRound (C "-0" "4*0") 9 60 .Down .Down)
  == "0.707e1 0.707106781186547524e1 lt lt"
#guard sd (sqrtPrecRound (C "1*-1000000000" "-inf") 9 60 .Nearest .Nearest)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "-0" "1*-1000000000") 9 60 .Ceiling .Ceiling)
  == "0.709e-500000000 0.707106781186547525e-500000000 gt gt"
#guard sd (sqrtPrecRound (C "-0" "-inf") 9 60 .Up .Up)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "3*-536870912" "0") 9 60 .Nearest .Nearest)
  == "0.865e-268435455 0.0 lt eq"
#guard sd (sqrtPrecRound (C "nan" "-1*-40") 9 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sd (sqrtPrecRound (C "1*-1000" "-0") 9 60 .Nearest .Nearest)
  == "0.5e-499 -0.0 eq eq"
#guard sd (sqrtPrecRound (C "nan" "1*0") 9 60 .Ceiling .Ceiling)
  == "NaN NaN eq eq"
#guard sd (sqrtPrecRound (C "0" "3*-536870912") 9 60 .Ceiling .Ceiling)
  == "0.613e-268435455 0.612372435695794525e-268435455 gt gt"
#guard sd (sqrtPrecRound (C "-0" "-0") 9 60 .Nearest .Nearest)
  == "0.0 -0.0 eq eq"
#guard sd (sqrtPrecRound (C "-3*0" "0") 9 60 .Ceiling .Ceiling)
  == "0.0 0.866025403784438647e1 eq gt"
#guard sd (sqrtPrecRound (C "-inf" "nan") 9 60 .Up .Up)
  == "NaN Infinity eq eq"
#guard sd (sqrtPrecRound (C "0" "3*-536870912") 9 60 .Down .Down)
  == "0.611e-268435455 0.612372435695794524e-268435455 lt lt"
#guard sd (sqrtPrecRound (C "-7*-5" "-inf") 9 60 .Up .Up)
  == "Infinity -Infinity eq eq"
#guard sd (sqrtPrecRound (C "1*-1000" "-0") 9 60 .Ceiling .Ceiling)
  == "0.5e-499 -0.0 eq eq"
#guard sd (sqrtPrecRound (C "-1*0" "-0") 9 60 .Floor .Floor)
  == "0.0 -0.5e1 eq eq"
#guard sd (sqrtPrecRound (C "0" "-4*0") 9 60 .Ceiling .Ceiling)
  == "0.709e1 -0.707106781186547524e1 gt gt"
#guard sd (sqrtPrecRound (C "nan" "0") 9 60 .Ceiling .Ceiling)
  == "NaN NaN eq eq"
#guard sd (sqrtPrecRound (C "1152921504606846977*-60" "inf") 9 60 .Up .Up)
  == "Infinity Infinity eq eq"

/-! ## Exact roots -/

#guard sd (sqrtPrecRound (C "-290373*0" "-102836*0") 9 60 .Floor .Floor)
  == "0.734e7 -0.5341796875e10 eq eq"
#guard sd (sqrtPrecRound (C "-64680*0" "-96922*0") 9 60 .Ceiling .Ceiling)
  == "0.629e8 -0.587890625e9 eq eq"
#guard sd (sqrtPrecRound (C "215716*-20" "-67680*-20") 9 60 .Ceiling .Ceiling)
  == "0.918e-1 -0.5625e-3 eq eq"
#guard sd (sqrtPrecRound (C "-47120*0" "36498*0") 9 60 .Floor .Floor)
  == "0.617e7 0.90234375e8 eq eq"
#guard sd (sqrtPrecRound (C "203472*0" "-144704*0") 9 60 .Floor .Floor)
  == "0.93e9 -0.59375e8 eq eq"
#guard sd (sqrtPrecRound (C "-47120*0" "36498*0") 9 60 .Up .Up)
  == "0.617e7 0.90234375e8 eq eq"
#guard sd (sqrtPrecRound (C "-11904*-6" "-68680*-6") 9 60 .Up .Up)
  == "0.664e5 -0.7890625e5 eq eq"
#guard sd (sqrtPrecRound (C "112219*0" "-30420*0") 9 60 .Up .Up)
  == "0.66e9 -0.703125e6 eq eq"
#guard sd (sqrtPrecRound (C "-48737*-20" "31416*-20") 9 60 .Floor .Floor)
  == "0.531e-3 0.90234375e-2 eq eq"
#guard sd (sqrtPrecRound (C "252300*0" "-336400*0") 9 60 .Up .Up)
  == "0.566e10 -0.56640625e9 eq eq"
#guard sd (sqrtPrecRound (C "-115515*0" "-70092*0") 9 60 .Floor .Floor)
  == "0.773e7 -0.69140625e9 eq eq"
#guard sd (sqrtPrecRound (C "-160561*-20" "-89640*-20") 9 60 .Ceiling .Ceiling)
  == "0.844e-3 -0.810546875e-1 eq eq"
#guard sd (sqrtPrecRound (C "69373*0" "-65436*0") 9 60 .Up .Up)
  == "0.56e9 -0.890625e7 eq eq"
#guard sd (sqrtPrecRound (C "6195*-6" "-391588*-6") 9 60 .Down .Down)
  == "0.871e6 -0.857421875e6 eq eq"

/-! ## Other values -/

#guard sd (sqrtPrecRound (C "-1*-40" "1*-20") 9 60 .Ceiling .Ceiling)
  == "0.709e-10 0.707107118361416001e-10 gt gt"
#guard sd (sqrtPrecRound (C "-1048575*-20" "-1152921504606846977*-60") 9 60 .Down .Down)
  == "0.91e-1 -0.549341871509600481e1 lt gt"
#guard sd (sqrtPrecRound (C "1048575*-20" "-3*0") 9 60 .Nearest .Nearest)
  == "0.72e1 -0.5198892084214345585e1 lt gt"
#guard sd (sqrtPrecRound (C "-370425608979647685459967*-60" "15876*0") 9 60 .Floor .Floor)
  == "0.875e4 0.553710937499999999e10 lt lt"
#guard sd (sqrtPrecRound (C "1048575*-20" "1*-1000") 9 60 .Nearest .Nearest)
  == "0.5e1 0.500000238418749632e-1000 gt lt"
#guard sd (sqrtPrecRound (C "3*0" "1*-20") 9 60 .Down .Down)
  == "0.865e1 0.577350269189618471e-21 lt lt"
#guard sd (sqrtPrecRound (C "-1152921504606846977*-60" "4*0") 9 60 .Down .Down)
  == "0.623e1 0.800242590220120419e1 lt lt"
#guard sd (sqrtPrecRound (C "1048575*-20" "1*-1000000000") 9 60 .Down .Down)
  == "0.998e0 0.500000238418749632e-1000000000 lt lt"
#guard sd (sqrtPrecRound (C "-6880635539493662752767*-80" "278226*-20") 9 60 .Down .Down)
  == "0.72e-1 0.736328124999999999e-1 lt lt"
#guard sd (sqrtPrecRound (C "1*-1000" "4*0") 9 60 .Up .Up)
  == "0.709e1 0.707106781186547525e1 gt gt"
#guard sd (sqrtPrecRound (C "273325*0" "300828*0") 9 60 .Down .Down)
  == "0.568e10 0.50390625e9 lt eq"
#guard sd (sqrtPrecRound (C "-1*-1000" "-1048577*-20") 9 60 .Floor .Floor)
  == "0.707e0 -0.707107118361255223e0 lt lt"
#guard sd (sqrtPrecRound (C "-1048575*-20" "-1048577*-20") 9 60 .Up .Up)
  == "0.912e-1 -0.549341948232089518e1 gt lt"
#guard sd (sqrtPrecRound (C "-38063703474595052912639*-66" "-10672*-6") 9 60 .Up .Up)
  == "0.908e2 -0.71875e5 gt lt"
#guard sd (sqrtPrecRound (C "2*0" "5*-2") 9 60 .Up .Up)
  == "0.738e1 0.846752954543591721e-1 gt gt"
#guard sd (sqrtPrecRound (C "-1*0" "-3*0") 9 60 .Down .Down)
  == "0.52e1 -0.721307637226341459e1 lt gt"
#guard sd (sqrtPrecRound (C "1*-20" "-4*0") 9 60 .Down .Down)
  == "0.707e1 -0.707106696892855526e1 lt gt"
#guard sd (sqrtPrecRound (C "1*-20" "1*-1000000000") 9 60 .Up .Up)
  == "0.502e-9 0.5e-999999990 gt gt"
#guard sd (sqrtPrecRound (C "4*0" "2*0") 9 60 .Ceiling .Ceiling)
  == "0.516e2 0.971736543513291357e-1 gt gt"
#guard sd (sqrtPrecRound (C "-1152921504606846975*-60" "1*1001") 9 60 .Ceiling .Ceiling)
  == "0.5e501 0.500000000000000001e501 gt gt"
#guard sd (sqrtPrecRound (C "-1*0" "3*-536870912") 9 60 .Floor .Floor)
  == "0.748e-536870911 0.5e1 lt lt"
#guard sd (sqrtPrecRound (C "78029727431791403335681*-66" "-254782*-6") 9 60 .Down .Down)
  == "0.795e6 -0.611328124999999999e6 lt gt"
#guard sd (sqrtPrecRound (C "-3*0" "1*0") 9 60 .Down .Down)
  == "0.568e-1 0.877658650912213943e1 lt lt"
#guard sd (sqrtPrecRound (C "279733*-6" "-70356*-6") 9 60 .Nearest .Nearest)
  == "0.52e7 -0.515625e4 lt eq"
#guard sd (sqrtPrecRound (C "1152921504606846977*-60" "4*0") 9 60 .Ceiling .Ceiling)
  == "0.8e1 0.624810533843826587e1 gt gt"
#guard sd (sqrtPrecRound (C "-1048577*-20" "3*0") 9 60 .Ceiling .Ceiling)
  == "0.521e1 0.72130774599170947e1 gt gt"

/-! ## At the ends of the exponent range -/

#guard sd (sqrtPrecRound (C "-4*0" "-1*1073741822") 9 60 .Floor .Floor)
  == "0.707e536870911 -0.707106781186547525e536870911 lt lt"
#guard sd (sqrtPrecRound (C "-1*1073741822" "1048577*-20") 9 60 .Nearest .Nearest)
  == "0.5e-536870911 0.5e536870912 lt lt"
#guard sd (sqrtPrecRound (C "1*1073741822" "3*-536870912") 9 60 .Down .Down)
  == "0.5e536870912 0.749999999999999999e-1073741822 lt lt"
#guard sd (sqrtPrecRound (C "-1*1073741822" "1*0") 9 60 .Ceiling .Ceiling)
  == "0.5e-536870911 0.500000000000000001e536870912 gt gt"
#guard sd (sqrtPrecRound (C "-1152921504606846977*-60" "-1*1073741822") 9 60 .Down .Down)
  == "0.707e536870911 -0.707106781186547524e536870911 lt gt"
#guard sd (sqrtPrecRound (C "1048575*-20" "1*1073741822") 9 60 .Ceiling .Ceiling)
  == "0.709e536870911 0.707106781186547525e536870911 gt gt"
#guard sd (sqrtPrecRound (C "1048577*-20" "-1*-1073741824") 9 60 .Up .Up)
  == "0.502e1 -0.5e-1073741823 gt lt"
#guard sd (sqrtPrecRound (C "-1*1073741822" "1048577*-20") 9 60 .Up .Up)
  == "0.502e-536870911 0.500000000000000001e536870912 gt gt"
#guard sd (sqrtPrecRound (C "1*1073741822" "-3*0") 9 60 .Up .Up)
  == "0.502e536870912 -0.75e-536870910 gt lt"
#guard sd (sqrtPrecRound (C "1*0" "-1*1073741822") 9 60 .Floor .Floor)
  == "0.707e536870911 -0.707106781186547525e536870911 lt lt"
#guard sd (sqrtPrecRound (C "1*1073741822" "-1*0") 9 60 .Down .Down)
  == "0.5e536870912 -0.999999999999999999e-536870912 lt gt"
#guard sd (sqrtPrecRound (C "1*1073741822" "1152921504606846977*-60") 9 60 .Up .Up)
  == "0.502e536870912 0.500000000000000001e-536870911 gt gt"
#guard sd (sqrtPrecRound (C "1*-20" "-1*-1073741824") 9 60 .Floor .Floor)
  == "0.5e-9 -0.5e-1073741814 lt lt"
#guard sd (sqrtPrecRound (C "-1*-1073741824" "1*1073741822") 9 60 .Up .Up)
  == "0.709e536870911 0.707106781186547525e536870911 gt gt"
#guard sd (sqrtPrecRound (C "5*-2" "1*-1073741824") 9 60 .Ceiling .Ceiling)
  == "0.56e1 0.5e-1073741823 gt gt"
#guard sd (sqrtPrecRound (C "-1*-1073741824" "-1048577*-20") 9 60 .Down .Down)
  == "0.707e0 -0.7071071183612552226e0 lt gt"

/-! ## Gaussian rationals -/

#guard sd (sqrtGaussianRatPrecRound (Q "-5/7-i/3") 9 60 .Up .Up)
  == "0.77e-2 -0.866752908125477585e0 gt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "-i") 9 60 .Floor .Floor)
  == "0.707e0 -0.707106781186547525e0 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "2/3") 9 60 .Nearest .Nearest)
  == "0.816e0 0.0 lt eq"
#guard sd (sqrtGaussianRatPrecRound (Q "2/3") 9 60 .Ceiling .Ceiling)
  == "0.818e0 0.0 gt eq"
#guard sd (sqrtGaussianRatPrecRound (Q "-21/100-i/5") 9 60 .Nearest .Nearest)
  == "0.8e-2 -0.5e0 gt eq"
#guard sd (sqrtGaussianRatPrecRound (Q "-3/25+4i/25") 9 60 .Down .Down)
  == "0.799e-2 0.799999999999999999e-1 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "123456789/1000-i/7") 9 60 .Nearest .Nearest)
  == "0.686e9 -0.832672887106001819e-12 lt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "1/3+2i/7") 9 60 .Down .Down)
  == "0.621e0 0.919532895352518447e-2 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "3/25+4i/25") 9 60 .Floor .Floor)
  == "0.799e-1 0.799999999999999999e-2 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "123456789/1000-i/7") 9 60 .Ceiling .Ceiling)
  == "0.688e9 -0.832672887106001819e-12 gt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "-5/7-i/3") 9 60 .Floor .Floor)
  == "0.768e-2 -0.866752908125477585e0 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "-1/9") 9 60 .Floor .Floor)
  == "0.0 0.666666666666666666e-1 eq lt"
#guard sd (sqrtGaussianRatPrecRound (Q "-21/100-i/5") 9 60 .Up .Up)
  == "0.8e-2 -0.5e0 gt eq"
#guard sd (sqrtGaussianRatPrecRound (Q "-1/9") 9 60 .Up .Up)
  == "0.0 0.666666666666666667e-1 eq gt"
#guard sd (sqrtGaussianRatPrecRound (Q "i") 9 60 .Up .Up)
  == "0.709e0 0.707106781186547525e0 gt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "-1/9") 9 60 .Ceiling .Ceiling)
  == "0.0 0.666666666666666667e-1 eq gt"
#guard sd (sqrtGaussianRatPrecRound (Q "-i") 9 60 .Down .Down)
  == "0.707e0 -0.707106781186547524e0 lt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "-3/25+4i/25") 9 60 .Floor .Floor)
  == "0.799e-2 0.799999999999999999e-1 lt lt"
#guard sd (sqrtGaussianRatPrecRound (Q "i") 9 60 .Ceiling .Ceiling)
  == "0.709e0 0.707106781186547525e0 gt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "-5/7-i/3") 9 60 .Down .Down)
  == "0.768e-2 -0.866752908125477584e0 lt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "123456789/1000-i/7") 9 60 .Down .Down)
  == "0.686e9 -0.832672887106001819e-12 lt gt"
#guard sd (sqrtGaussianRatPrecRound (Q "2/3") 9 60 .Down .Down)
  == "0.816e0 0.0 lt eq"

/-! ## Without precisions -/

#guard toString (sqrt ((ofDecimalString "-3+4i" 53).get!)) == "1.0+2.0i"
#guard toString (sqrt ((ofDecimalString "-1" 53).get!)) == "1.0i"
#guard toString (sqrt ((ofDecimalString "-1-0.0i" 53).get!)) == "-1.0i"
