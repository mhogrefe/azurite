/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Polar
import Azurite.AzComplexFloat.ToString
import Azurite.AzRat.Parse
import Azurite.AzGaussianRat.Parse

/-!
# Tests for the absolute value, the argument and the polar form on `AzComplexFloat`

At 9 bits for the first result and 60 for the second, in all rounding modes: a sample of the cases that were
compared with Malachite's `ComplexFloat` (2026-12-25).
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
private def Q (s : String) : AzRat := (AzRat.parse s).get!
private def G (s : String) : AzGaussianRat := (AzGaussianRat.parse s).get!
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
/-- A part as `m e k`, the value `m · 2^k` with `1/2 ≤ |m| < 1`. -/
private def ds (x : AzFloat) : String := match x.exponent? with
  | some e => s!"{x.big >>> e}e{e.toInt}"
  | none => toString x
private def sc (r : Rounded) : String := s!"{ds r.1.re} {ds r.1.im} {o r.2.1} {o r.2.2}"
private def sp (r : RoundedPolar) : String := s!"{ds r.1} {ds r.2.1} {o r.2.2.1} {o r.2.2.2}"

/-! ## Special values, zeros and infinities -/

#guard sc (fromPolarFormWithPeriodPrecRound (V "-inf") (V "12345678901*-30") 0 9 60 .Nearest .Nearest)
  == "-Infinity NaN eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "3*-1073741824") (V "-6*0") 0 9 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "-1*-1073741824") (V "60*0") 0 9 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "3*-1073741824") (V "-0") 0 9 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormPiPrecRound (V "1267650600228229401496703205377*-100") (V "-90*0") 9 60 .Nearest .Nearest)
  == "0.5e1 -0.0 lt eq"
#guard sc (fromPolarFormPiPrecRound (V "nan") (V "-15844486810021428200902873733009559607736624219100127350764044995342247862058575192862350314310189092631966366654936672*-399") 9 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormPiPrecRound (V "511*1") (V "3*0") 9 60 .Ceiling .Ceiling)
  == "-0.998e10 0.0 eq eq"
#guard sc (fromPolarFormPiPrecRound (V "1*1073741822") (V "180*0") 9 60 .Nearest .Nearest)
  == "0.5e1073741823 0.0 eq eq"
#guard sc (fromPolarFormPrecRound (V "1*1073741822") (V "inf") 9 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormPrecRound (V "0") (V "60*0") 9 60 .Nearest .Nearest)
  == "-0.0 -0.0 eq eq"
#guard sc (fromPolarFormPrecRound (V "-7*1073741819") (V "-0") 9 60 .Nearest .Nearest)
  == "-0.875e1073741822 0.0 eq eq"
#guard sc (fromPolarFormPrecRound (V "-0") (V "1*-1") 9 60 .Down .Down)
  == "-0.0 -0.0 eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "0") (V "1*10") 2 9 60 .Floor .Floor)
  == "0.0 0.0 eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "-inf") (V "45*0") 7 9 60 .Up .Up)
  == "Infinity -Infinity eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "1*1073741822") (V "-90*0") 360 9 60 .Floor .Floor)
  == "0.0 -0.5e1073741823 eq eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "1267650600228229401496703205377*-100") (V "-90*0") 360 9 60 .Nearest .Nearest)
  == "0.0 -0.5e1 eq gt"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "-2/7") (Q "-1/6") 0 9 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "-1/6") (Q "5/12") 0 9 60 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "-1/6") (Q "1") 0 9 60 .Floor .Floor)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "-45") (Q "60") 0 9 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sc (fromPolarFormPiRatPrecRound (Q "5/12") (Q "-1") 9 60 .Nearest .Nearest)
  == "-0.834e-1 -0.0 lt eq"
#guard sc (fromPolarFormPiRatPrecRound (Q "-1") (Q "-1") 9 60 .Down .Down)
  == "0.5e1 0.0 eq eq"
#guard sc (fromPolarFormPiRatPrecRound (Q "1/12") (Q "5/2") 9 60 .Up .Up)
  == "0.0 0.666666666666666667e-3 eq gt"
#guard sc (fromPolarFormPiRatPrecRound (Q "1/3") (Q "5/2") 9 60 .Down .Down)
  == "0.0 0.666666666666666666e-1 eq lt"
#guard sc (fromPolarFormRatPrecRound (Q "1/12") (Q "0") 9 60 .Nearest .Nearest)
  == "0.666e-3 0.0 lt eq"
#guard sc (fromPolarFormRatPrecRound (Q "0") (Q "1/3") 9 60 .Ceiling .Ceiling)
  == "0.0 0.0 eq eq"
#guard sc (fromPolarFormRatPrecRound (Q "0") (Q "1") 9 60 .Ceiling .Ceiling)
  == "0.0 0.0 eq eq"
#guard sc (fromPolarFormRatPrecRound (Q "1/1000000007") (Q "0") 9 60 .Ceiling .Ceiling)
  == "0.537e-29 0.0 gt eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "5/2") (Q "0") 18446744073709551615 9 60 .Ceiling .Ceiling)
  == "0.625e2 0.0 eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "60") (Q "3/4") 3 9 60 .Up .Up)
  == "0.0 0.9375e6 eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "90") (Q "-45") 2 9 60 .Down .Down)
  == "-0.703e7 -0.0 eq eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "10000000000000000000001/3") (Q "60") 3 9 60 .Ceiling .Ceiling)
  == "0.707e72 0.0 gt eq"
#guard sp (polarFormWithPeriodPrecRound (C "1267650600228229401496703205377*-100" "-inf") 0 9 60 .Ceiling .Ceiling)
  == "Infinity -0.0 eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "5*-3" "0") 0 9 60 .Up .Up)
  == "0.625e0 0.0 eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "511*1" "1*1073741822") 0 9 60 .Floor .Floor)
  == "0.5e1073741823 0.0 lt eq"
#guard sp (polarFormWithPeriodPrecRound (C "3*-1073741824" "-inf") 0 9 60 .Up .Up)
  == "Infinity -0.0 eq eq"
#guard sp (polarFormPiPrecRound (C "nan" "3*5") 9 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sp (polarFormPiPrecRound (C "3*-1073741824" "-inf") 9 60 .Down .Down)
  == "Infinity -0.5e0 eq eq"
#guard sp (polarFormPiPrecRound (C "nan" "-1*-1073741824") 9 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sp (polarFormPiPrecRound (C "inf" "-1023*1") 9 60 .Up .Up)
  == "Infinity -0.0 eq eq"
#guard sp (polarFormPrecRound (C "nan" "-inf") 9 60 .Up .Up)
  == "Infinity NaN eq eq"
#guard sp (polarFormPrecRound (C "inf" "1*0") 9 60 .Down .Down)
  == "Infinity 0.0 eq eq"
#guard sp (polarFormPrecRound (C "1023*0" "nan") 9 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sp (polarFormPrecRound (C "inf" "-1023*1") 9 60 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "nan" "-inf") 18446744073709551615 9 60 .Ceiling .Ceiling)
  == "Infinity NaN eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "3*-1073741824" "nan") 360 9 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "-0" "-inf") 2 9 60 .Floor .Floor)
  == "Infinity -0.5e0 eq eq"
#guard sp (polarFormWithPeriodPrecRound (C "-inf" "3*-1073741824") 1 9 60 .Down .Down)
  == "Infinity 0.5e0 eq eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "60") 0 9 60 .Floor .Floor)
  == "0.938e6 0.0 eq eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "1/2-22i/7") 0 9 60 .Floor .Floor)
  == "0.795e2 -0.0 lt eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "-45-22i/7") 0 9 60 .Down .Down)
  == "0.703e6 -0.0 lt eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "1/12+i/12") 0 9 60 .Ceiling .Ceiling)
  == "0.943e-3 0.0 gt eq"
#guard sp (polarFormPiGaussianRatPrecRound (G "1/2") 9 60 .Floor .Floor)
  == "0.5e0 0.0 eq eq"
#guard sp (polarFormPiGaussianRatPrecRound (G "60") 9 60 .Nearest .Nearest)
  == "0.938e6 0.0 eq eq"
#guard sp (polarFormPiGaussianRatPrecRound (G "2305843009213693953/2305843009213693952") 9 60 .Nearest .Nearest)
  == "0.5e1 0.0 lt eq"
#guard sp (polarFormPiGaussianRatPrecRound (G "90") 9 60 .Floor .Floor)
  == "0.703e7 0.0 eq eq"
#guard sp (polarFormGaussianRatPrecRound (G "1/1000000007") 9 60 .Ceiling .Ceiling)
  == "0.537e-29 0.0 gt eq"
#guard sp (polarFormGaussianRatPrecRound (G "0") 9 60 .Floor .Floor)
  == "0.0 0.0 eq eq"
#guard sp (polarFormGaussianRatPrecRound (G "5/12") 9 60 .Down .Down)
  == "0.832e-1 0.0 lt eq"
#guard sp (polarFormGaussianRatPrecRound (G "60") 9 60 .Floor .Floor)
  == "0.938e6 0.0 eq eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "60") 2 9 60 .Ceiling .Ceiling)
  == "0.938e6 0.0 eq eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "1/3") 360 9 60 .Ceiling .Ceiling)
  == "0.668e-1 0.0 gt eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "1/1000000007") 3 9 60 .Down .Down)
  == "0.535e-29 0.0 lt eq"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "10000000000000000000001/3") 1 9 60 .Up .Up)
  == "0.707e72 0.0 gt eq"

/-! ## Finite values -/

#guard sc (fromPolarFormPiPrecRound (V "280888355649479939231*-80") (V "-15430*-80") 9 60 .Floor .Floor)
  == "0.951e-12 -0.703930687865880996e-76 lt lt"
#guard sc (fromPolarFormPiPrecRound (V "3*-1073741824") (V "5*-30000000") 9 60 .Up .Up)
  == "0.75e-1073741822 0.5e-1073741823 gt gt"
#guard sc (fromPolarFormPiPrecRound (V "-476593317841624403901*-46") (V "7*-15") 9 60 .Floor .Floor)
  == "-0.809e23 -0.554850714881558461e13 lt lt"
#guard sc (fromPolarFormPiPrecRound (V "511*1") (V "1*-3") 9 60 .Ceiling .Ceiling)
  == "0.924e10 0.763872007572503412e9 gt gt"
#guard sc (fromPolarFormPrecRound (V "-7*1073741819") (V "5*-30000000") 9 60 .Up .Up)
  == "-0.875e1073741822 -0.546875e1043741825 lt lt"
#guard sc (fromPolarFormPrecRound (V "1023*0") (V "-5*100") 9 60 .Down .Down)
  == "0.55e10 -0.83242667037030451e10 lt gt"
#guard sc (fromPolarFormPrecRound (V "1023*0") (V "-7*-60") 9 60 .Nearest .Nearest)
  == "0.998e10 -0.8741455078125e-47 lt lt"
#guard sc (fromPolarFormPrecRound (V "1023*0") (V "3*0") 9 60 .Up .Up)
  == "-0.99e10 0.563928782207985033e8 lt gt"
#guard sc (fromPolarFormWithPeriodPrecRound (V "3*5") (V "1*0") 12 9 60 .Down .Down)
  == "0.648e7 0.75e6 lt eq"
#guard sc (fromPolarFormWithPeriodPrecRound (V "3*-1073741824") (V "1*-1") 7 9 60 .Ceiling .Ceiling)
  == "0.676e-1073741822 0.6508256086763371815e-1073741823 gt gt"
#guard sc (fromPolarFormWithPeriodPrecRound (V "1023*0") (V "5*-30000000") 7 9 60 .Down .Down)
  == "0.998e10 0.560450837859646778e-29999987 lt lt"
#guard sc (fromPolarFormWithPeriodPrecRound (V "-1*-1073741824") (V "12345678901*-30") 2 9 60 .Up .Up)
  == "0.5e-1073741823 0.5e-1073741823 gt gt"
#guard sc (fromPolarFormPiRatPrecRound (Q "1/3") (Q "5/12") 9 60 .Up .Up)
  == "0.691e-3 0.643950550859378858e-1 gt gt"
#guard sc (fromPolarFormPiRatPrecRound (Q "-2/7") (Q "1/1000000007") 9 60 .Ceiling .Ceiling)
  == "-0.57e-1 -0.96378840071933969e-30 gt gt"
#guard sc (fromPolarFormPiRatPrecRound (Q "1") (Q "1/12") 9 60 .Down .Down)
  == "0.965e0 0.517638090205041524e-1 lt lt"
#guard sc (fromPolarFormPiRatPrecRound (Q "1/1000000007") (Q "1/2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376") 9 60 .Ceiling .Ceiling)
  == "0.537e-29 0.843314850629422231e-328 gt gt"
#guard sc (fromPolarFormRatPrecRound (Q "1/12") (Q "3/4") 9 60 .Up .Up)
  == "0.977e-4 0.9088516800311122225e-4 gt gt"
#guard sc (fromPolarFormRatPrecRound (Q "-1/6") (Q "1/3") 9 60 .Up .Up)
  == "-0.63e-2 -0.872519191456405985e-4 lt lt"
#guard sc (fromPolarFormRatPrecRound (Q "60") (Q "30") 9 60 .Floor .Floor)
  == "0.578e4 -0.9262796475870579286e6 lt lt"
#guard sc (fromPolarFormRatPrecRound (Q "10000000000000000000001/3") (Q "90") 9 60 .Up .Up)
  == "-0.633e71 0.631037190670909864e72 lt gt"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "30") (Q "-45") 7 9 60 .Ceiling .Ceiling)
  == "-0.844e5 -0.813532010845421476e4 gt gt"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "60") (Q "2305843009213693953/2305843009213693952") 18446744073709551615 9 60 .Nearest .Nearest)
  == "0.938e6 0.736310778185107791e-55 gt gt"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "5/2") (Q "-1") 12 9 60 .Ceiling .Ceiling)
  == "0.543e2 -0.625e1 gt eq"
#guard sc (fromPolarFormWithPeriodRatPrecRound (Q "5/12") (Q "1/3") 360 9 60 .Nearest .Nearest)
  == "0.834e-1 0.620558011199342289e-8 gt gt"
#guard sp (polarFormPiPrecRound (C "-7*1073741819" "5*-3") 9 60 .Floor .Floor)
  == "0.875e1073741822 0.999999999999999999e0 lt lt"
#guard sp (polarFormPiPrecRound (C "-1*0" "-1*-1073741824") 9 60 .Up .Up)
  == "0.502e1 -0.5e1 gt lt"
#guard sp (polarFormPiPrecRound (C "5*-3" "5*-3") 9 60 .Up .Up)
  == "0.885e0 0.5e-1 gt eq"
#guard sp (polarFormPiPrecRound (C "2*-67" "-399190599977045434900*-86") 9 60 .Ceiling .Ceiling)
  == "0.678e-17 -0.999999999999998328e-1 gt gt"
#guard sp (polarFormPrecRound (C "-7*1073741819" "-0") 9 60 .Floor .Floor)
  == "0.875e1073741822 -0.78539816339744831e2 eq lt"
#guard sp (polarFormPrecRound (C "-1023*1" "-7*1073741819") 9 60 .Ceiling .Ceiling)
  == "0.877e1073741822 -0.785398163397448309e1 gt gt"
#guard sp (polarFormPrecRound (C "1*0" "3*-1073741824") 9 60 .Up .Up)
  == "0.502e1 0.75e-1073741822 gt gt"
#guard sp (polarFormPrecRound (C "-1152921504606846977*-60" "5*-3") 9 60 .Floor .Floor)
  == "0.588e1 0.6457483345615577e2 lt lt"
#guard sp (polarFormWithPeriodPrecRound (C "-1152921504606846977*-60" "1267650600228229401496703205377*-100") 7 9 60 .Floor .Floor)
  == "0.707e1 0.65625e2 lt lt"
#guard sp (polarFormWithPeriodPrecRound (C "-707699048400139286206*-9" "-609238383747526712835*-4") 360 9 60 .Nearest .Nearest)
  == "0.516e66 -0.719366771201223366e7 lt lt"
#guard sp (polarFormWithPeriodPrecRound (C "-1023*1" "1267650600228229401496703205377*-100") 12 9 60 .Nearest .Nearest)
  == "0.5e12 0.749883317499693065e3 gt lt"
#guard sp (polarFormWithPeriodPrecRound (C "-1023*1" "-0") 2 9 60 .Down .Down)
  == "0.998e11 -0.5e1 lt eq"
#guard sp (polarFormPiGaussianRatPrecRound (G "5/2+60i") 9 60 .Down .Down)
  == "0.938e6 0.973489510773457636e-1 lt lt"
#guard sp (polarFormPiGaussianRatPrecRound (G "1+i/2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376") 9 60 .Nearest .Nearest)
  == "0.5e1 0.636619772367581343e-301 lt gt"
#guard sp (polarFormPiGaussianRatPrecRound (G "1/2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376+i/2") 9 60 .Up .Up)
  == "0.502e0 0.5e0 gt gt"
#guard sp (polarFormPiGaussianRatPrecRound (G "-1/6-i") 9 60 .Up .Up)
  == "0.508e1 -0.552568456711253431e0 gt lt"
#guard sp (polarFormGaussianRatPrecRound (G "-45+30i") 9 60 .Nearest .Nearest)
  == "0.846e6 0.638397512510556422e2 gt gt"
#guard sp (polarFormGaussianRatPrecRound (G "10000000000000000000001/3+3i/4") 9 60 .Up .Up)
  == "0.707e72 0.531266229322835087e-71 gt gt"
#guard sp (polarFormGaussianRatPrecRound (G "2305843009213693953/2305843009213693952-i/6") 9 60 .Nearest .Nearest)
  == "0.508e1 -0.660594709658507353e-2 gt lt"
#guard sp (polarFormGaussianRatPrecRound (G "1/12-45i") 9 60 .Up .Up)
  == "0.705e6 -0.7844722385299631945e1 gt lt"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "3/4+i/2") 18446744073709551615 9 60 .Floor .Floor)
  == "0.9e0 0.748668167243995264e61 lt lt"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "-45+i/2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376") 1 9 60 .Up .Up)
  == "0.705e6 0.5e0 gt gt"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "-22/7-45i") 18446744073709551615 9 60 .Nearest .Nearest)
  == "0.705e6 -0.522195125659041187e63 gt gt"
#guard sp (polarFormWithPeriodGaussianRatPrecRound (G "2305843009213693953/2305843009213693952-45i") 12 9 60 .Ceiling .Ceiling)
  == "0.705e6 -0.739391416499527407e2 gt gt"

/-! ## The versions without precisions -/

-- `|3 − 4i| = 5`, rounded to the 2 bits of `3`
#guard toString (AzComplexFloat.abs (C "3*0" "-4*0")) == "4.0"
#guard toString (arg ⟨V "-1*0", V "-0"⟩) == "-4.0"
#guard polarForm (C "3*0" "4*0") == (AzComplexFloat.abs (C "3*0" "4*0"), arg (C "3*0" "4*0"))
#guard toString (fromPolarForm (V "2*0") (V "0")) == "2.0"
