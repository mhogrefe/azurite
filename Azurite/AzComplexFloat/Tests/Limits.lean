/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Exp
import Azurite.AzGaussianRat.Parse

/-!
# Tests at the ends of the exponent range of `AzComplexFloat`

Overflow, underflow, and exponentials of huge and tiny numbers, in all rounding modes at 10 bits.  A
sample of 34910 cases that all agree with Malachite's `ComplexFloat` (2026-12-25).
-/

open Azurite Azurite.AzComplexFloat

private def P (k : Int) : AzFloat := .ofBig (.powerOf2 (AzInt.ofInt k))
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
/-- `3 · 2^k`. -/
private def T3 (k : Int) : AzFloat :=
  .ofBig (AzBigExpFloat.exactMul (.powerOf2 (AzInt.ofInt k)) (.ofAzNat (AzNat.ofNat 3)))
/-- A part by name: `H` and `L` are at the ends of the exponent range, and a number is an exponent. -/
private def V : String → AzFloat
  | "0" => .posZero | "-0" => -.posZero | "1" => P 0 | "H" => P 1073741822 | "-H" => -P 1073741822
  | "L" => P (-1073741824) | "-L" => -P (-1073741824) | "3l" => T3 (-1073741824)
  | "s" => P (-536870912) | "-3s" => -T3 (-536870912) | _ => .nan
private def C (a b : String) : AzComplexFloat := ⟨V a, V b⟩
/-- A part as `m e k`, the value `m · 2^k` with `1/2 ≤ |m| < 1`. -/
private def ds (x : AzFloat) : String := match x.exponent? with
  | some e => s!"{x.big >>> e}e{e.toInt}"
  | none => toString x
private def sd (r : Rounded) : String := s!"{ds r.1.re} {ds r.1.im} {o r.2.1} {o r.2.2}"

/-! ## Products, squares and quotients -/

#guard sd (mulPrecRound (C "L" "-3s") (C "H" "0") 10 10 .Nearest .Nearest)
  == "0.5e-1 -0.75e536870912 eq eq"
#guard sd (mulPrecRound (C "0" "s") (C "H" "-L") 10 10 .Floor .Floor)
  == "0.0 0.5e536870911 lt eq"
#guard sd (mulPrecRound (C "1" "-H") (C "-H" "L") 10 10 .Floor .Floor)
  == "-0.5e1073741823 0.999e1073741823 lt lt"
#guard sd (mulPrecRound (C "1" "3l") (C "H" "-L") 10 10 .Floor .Floor)
  == "0.5e1073741823 0.749e0 lt lt"
#guard sd (mulPrecRound (C "-H" "1") (C "-3s" "0") 10 10 .Floor .Floor)
  == "0.75e536870912 -0.75e-536870910 eq eq"
#guard sd (mulPrecRound (C "-3s" "-L") (C "0" "-L") 10 10 .Floor .Floor)
  == "-0.5e-1073741823 0.0 lt lt"
#guard sd (mulPrecRound (C "0" "-3s") (C "3l" "1") 10 10 .Ceiling .Ceiling)
  == "0.75e-536870910 -0.0 eq gt"
#guard sd (mulPrecRound (C "1" "-3s") (C "L" "-0") 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 -0.0 eq gt"
#guard sd (mulPrecRound (C "-H" "-L") (C "0" "-3s") 10 10 .Ceiling .Ceiling)
  == "-0.0 0.75e536870912 gt eq"
#guard sd (mulPrecRound (C "-H" "3l") (C "H" "-L") 10 10 .Ceiling .Ceiling)
  == "-0.999e1073741823 0.5e1 gt eq"
#guard sd (mulPrecRound (C "s" "1") (C "L" "3l") 10 10 .Ceiling .Ceiling)
  == "-0.749e-1073741822 0.501e-1073741823 gt gt"
#guard sd (mulPrecRound (C "s" "-H") (C "-3s" "H") 10 10 .Ceiling .Ceiling)
  == "Infinity 0.5e536870913 gt eq"
#guard sd (mulPrecRound (C "1" "L") (C "H" "-L") 10 10 .Down .Down)
  == "0.5e1073741823 0.999e-2 lt lt"
#guard sd (mulPrecRound (C "-H" "s") (C "-H" "s") 10 10 .Down .Down)
  == "0.999e1073741823 -0.5e536870912 lt eq"
#guard sd (mulPrecRound (C "-H" "-3s") (C "-L" "H") 10 10 .Down .Down)
  == "0.75e536870912 -0.999e1073741823 lt gt"
#guard sd (mulPrecRound (C "-L" "1") (C "0" "H") 10 10 .Down .Down)
  == "-0.5e1073741823 -0.5e-1 eq eq"
#guard sd (mulPrecRound (C "0" "1") (C "1" "3l") 10 10 .Up .Up)
  == "-0.75e-1073741822 0.5e1 eq eq"
#guard sd (mulPrecRound (C "1" "H") (C "-3s" "0") 10 10 .Up .Up)
  == "-0.75e-536870910 -0.75e536870912 eq eq"
#guard sd (mulPrecRound (C "1" "3l") (C "-H" "L") 10 10 .Up .Up)
  == "-0.501e1073741823 -0.75e0 lt lt"
#guard sd (mulPrecRound (C "L" "-0") (C "-0" "L") 10 10 .Up .Up)
  == "0.0 0.5e-1073741823 eq gt"
#guard sd (mulPrecRound (C "L" "H") (C "-3s" "H") 10 10 .Up .Up)
  == "-Infinity -0.75e536870912 lt lt"
#guard sd (mulPrecRound (C "-L" "-L") (C "1" "-0") 10 10 .Up .Up)
  == "-0.5e-1073741823 -0.5e-1073741823 eq eq"
#guard sd (mulPrecRound (C "s" "1") (C "L" "3l") 10 10 .Up .Up)
  == "-0.75e-1073741822 0.501e-1073741823 lt gt"
#guard sd (mulPrecRound (C "s" "s") (C "0" "-L") 10 10 .Up .Up)
  == "0.5e-1073741823 -0.5e-1073741823 gt lt"
#guard sd (sqrPrecRound (C "1" "-3s") 10 10 .Nearest .Nearest)
  == "0.5e1 -0.75e-536870909 gt eq"
#guard sd (sqrPrecRound (C "-0" "3l") 10 10 .Floor .Floor)
  == "-0.5e-1073741823 -0.0 lt eq"
#guard sd (sqrPrecRound (C "H" "-3s") 10 10 .Floor .Floor)
  == "0.999e1073741823 -0.75e536870913 lt eq"
#guard sd (sqrPrecRound (C "s" "-3s") 10 10 .Floor .Floor)
  == "-0.5e-1073741820 -0.75e-1073741821 eq eq"
#guard sd (sqrPrecRound (C "s" "-3s") 10 10 .Down .Down)
  == "-0.5e-1073741820 -0.75e-1073741821 eq eq"
#guard sd (sqrPrecRound (C "0" "-3s") 10 10 .Up .Up)
  == "-0.5625e-1073741820 -0.0 eq eq"
#guard sd (sqrPrecRound (C "-H" "-0") 10 10 .Up .Up)
  == "Infinity 0.0 gt eq"
#guard sd (sqrPrecRound (C "s" "H") 10 10 .Up .Up)
  == "-Infinity 0.5e536870912 lt eq"
#guard sd (divPrecRound (C "1" "s") (C "-L" "H") 10 10 .Nearest .Nearest)
  == "0.0 -0.5e-1073741821 lt gt"
#guard sd (divPrecRound (C "H" "1") (C "1" "3l") 10 10 .Nearest .Nearest)
  == "0.5e1073741823 0.5e-1 lt gt"
#guard sd (divPrecRound (C "-H" "0") (C "-3s" "-L") 10 10 .Nearest .Nearest)
  == "Infinity -0.889e1073741819 gt gt"
#guard sd (divPrecRound (C "s" "-L") (C "s" "-0") 10 10 .Nearest .Nearest)
  == "0.5e1 -0.5e-536870911 eq eq"
#guard sd (divPrecRound (C "0" "-L") (C "-3s" "0") 10 10 .Floor .Floor)
  == "-0.0 0.666e-536870913 eq lt"
#guard sd (divPrecRound (C "1" "3l") (C "-0" "L") 10 10 .Floor .Floor)
  == "0.75e2 -Infinity eq lt"
#guard sd (divPrecRound (C "H" "L") (C "3l" "L") 10 10 .Floor .Floor)
  == "0.999e1073741823 -Infinity lt lt"
#guard sd (divPrecRound (C "H" "L") (C "-3s" "0") 10 10 .Floor .Floor)
  == "-Infinity -0.667e-536870913 lt lt"
#guard sd (divPrecRound (C "H" "-L") (C "1" "3l") 10 10 .Floor .Floor)
  == "0.999e1073741822 -0.751e0 lt lt"
#guard sd (divPrecRound (C "-H" "H") (C "1" "3l") 10 10 .Floor .Floor)
  == "-0.5e1073741823 0.5e1073741823 lt lt"
#guard sd (divPrecRound (C "L" "-3s") (C "-L" "-L") 10 10 .Floor .Floor)
  == "0.749e536870913 0.75e536870913 lt lt"
#guard sd (divPrecRound (C "-L" "-H") (C "1" "-0") 10 10 .Floor .Floor)
  == "-0.5e-1073741823 -0.5e1073741823 eq eq"
#guard sd (divPrecRound (C "1" "H") (C "3l" "1") 10 10 .Ceiling .Ceiling)
  == "0.501e1073741823 -0.999e-2 gt gt"
#guard sd (divPrecRound (C "s" "H") (C "1" "-0") 10 10 .Ceiling .Ceiling)
  == "0.5e-536870911 0.5e1073741823 eq eq"
#guard sd (divPrecRound (C "-3s" "s") (C "L" "3l") 10 10 .Ceiling .Ceiling)
  == "0.0 0.5e536870913 eq eq"
#guard sd (divPrecRound (C "1" "1") (C "H" "-L") 10 10 .Down .Down)
  == "0.999e-1073741822 0.5e-1073741821 lt lt"
#guard sd (divPrecRound (C "1" "L") (C "L" "-H") 10 10 .Down .Down)
  == "-0.0 0.5e-1073741821 gt lt"
#guard sd (divPrecRound (C "H" "-0") (C "1" "-H") 10 10 .Down .Down)
  == "0.999e-1073741822 0.999e0 lt lt"
#guard sd (divPrecRound (C "s" "H") (C "-L" "0") 10 10 .Down .Down)
  == "-0.5e536870913 -0.999e1073741823 eq gt"
#guard sd (divPrecRound (C "H" "L") (C "0" "H") 10 10 .Up .Up)
  == "0.5e-1073741823 -0.5e1 gt eq"
#guard sd (divPrecRound (C "H" "s") (C "L" "3l") 10 10 .Up .Up)
  == "Infinity -Infinity gt lt"
#guard sd (divPrecRound (C "-H" "-3s") (C "-0" "s") 10 10 .Up .Up)
  == "-0.75e2 Infinity eq gt"
#guard sd (divPrecRound (C "-L" "-3s") (C "0" "H") 10 10 .Up .Up)
  == "-0.5e-1073741823 0.5e-1073741823 lt gt"
#guard sd (divPrecRound (C "s" "-L") (C "-H" "1") 10 10 .Up .Up)
  == "-0.5e-1073741823 0.5e-1073741823 lt gt"

/-! ## Exponentials with huge and tiny parts -/

#guard sd (expPrecRound ⟨P 50, P 0⟩ 10 10 .Nearest .Nearest)
  == "Infinity Infinity gt gt"
#guard sd (expPrecRound ⟨P 29, P (-1000000)⟩ 10 10 .Nearest .Nearest)
  == "0.633e774541003 0.633e773541003 lt lt"
#guard sd (expPrecRound ⟨-P 30, P 1⟩ 10 10 .Nearest .Nearest)
  == "-0.0 0.0 gt lt"
#guard sd (expPrecRound ⟨P 0, P (-1000000)⟩ 10 10 .Nearest .Nearest)
  == "0.68e2 0.68e-999998 gt gt"
#guard sd (expPrecRound ⟨P 0, -P (-1073741824)⟩ 10 10 .Nearest .Nearest)
  == "0.68e2 -0.68e-1073741822 gt lt"
#guard sd (expPrecRound ⟨P 1073741822, -P (-1073741824)⟩ 10 10 .Nearest .Nearest)
  == "Infinity -Infinity gt lt"
#guard sd (expPrecRound ⟨-P 1073741822, -P 2⟩ 10 10 .Nearest .Nearest)
  == "-0.0 0.0 gt lt"
#guard sd (expPrecRound ⟨P (-1073741824), P (-1073741824)⟩ 10 10 .Nearest .Nearest)
  == "0.5e1 0.5e-1073741823 lt lt"
#guard sd (expPrecRound ⟨.posZero, -P 2⟩ 10 10 .Nearest .Nearest)
  == "-0.653e0 0.757e0 gt gt"
#guard sd (expPrecRound ⟨-P 29, -P (-1073741824)⟩ 10 10 .Floor .Floor)
  == "0.79e-774541002 -0.5e-1073741823 lt lt"
#guard sd (expPrecRound ⟨P 0, -P 2⟩ 10 10 .Floor .Floor)
  == "-0.889e1 0.514e2 lt lt"
#guard sd (expPrecRound ⟨P (-1073741824), -P 2⟩ 10 10 .Floor .Floor)
  == "-0.654e0 0.756e0 lt lt"
#guard sd (expPrecRound ⟨.posZero, -P 2⟩ 10 10 .Floor .Floor)
  == "-0.654e0 0.756e0 lt lt"
#guard sd (expPrecRound ⟨.posZero, P (-1000000)⟩ 10 10 .Floor .Floor)
  == "0.999e0 0.999e-1000000 lt lt"
#guard sd (expPrecRound ⟨P 50, P 0⟩ 10 10 .Ceiling .Ceiling)
  == "Infinity Infinity gt gt"
#guard sd (expPrecRound ⟨-P 50, P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 0.5e-1073741823 gt gt"
#guard sd (expPrecRound ⟨P 29, P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "0.634e774541003 0.634e-299200821 gt gt"
#guard sd (expPrecRound ⟨-P 29, P (-1000000)⟩ 10 10 .Ceiling .Ceiling)
  == "0.791e-774541002 0.791e-775541002 gt gt"
#guard sd (expPrecRound ⟨-P 29, P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "0.791e-774541002 0.5e-1073741823 gt gt"
#guard sd (expPrecRound ⟨-P 30, P 0⟩ 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 0.5e-1073741823 gt gt"
#guard sd (expPrecRound ⟨-P 30, -P 2⟩ 10 10 .Ceiling .Ceiling)
  == "-0.0 0.5e-1073741823 gt gt"
#guard sd (expPrecRound ⟨-P 30, P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 0.5e-1073741823 gt gt"
#guard sd (expPrecRound ⟨-P 30, -P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 -0.0 gt gt"
#guard sd (expPrecRound ⟨P 0, P 0⟩ 10 10 .Ceiling .Ceiling)
  == "0.734e1 0.572e2 gt gt"
#guard sd (expPrecRound ⟨P 1073741822, P (-1000000)⟩ 10 10 .Ceiling .Ceiling)
  == "Infinity Infinity gt gt"
#guard sd (expPrecRound ⟨P 1073741822, -P (-1073741824)⟩ 10 10 .Ceiling .Ceiling)
  == "Infinity -0.999e1073741823 gt gt"

/-! ## The same for Gaussian rationals -/

private def Q (s : String) : AzGaussianRat := (AzGaussianRat.parse s).get!

#guard sd (expGaussianRatPrecRound (Q "10000000000000+i") 10 10 .Nearest .Nearest)
  == "Infinity Infinity gt gt"
#guard sd (expGaussianRatPrecRound (Q "500000000-2i") 10 10 .Nearest .Nearest)
  == "-0.566e721347520 -0.619e721347521 lt lt"
#guard sd (expGaussianRatPrecRound (Q "-10000000000000") 10 10 .Nearest .Nearest)
  == "0.0 0.0 lt eq"
#guard sd (expGaussianRatPrecRound (Q "10000000000000+i") 10 10 .Floor .Floor)
  == "0.999e1073741823 0.999e1073741823 lt lt"
#guard sd (expGaussianRatPrecRound (Q "500000000-2i") 10 10 .Floor .Floor)
  == "-0.566e721347520 -0.619e721347521 lt lt"
#guard sd (expGaussianRatPrecRound (Q "1/3+i/7") 10 10 .Floor .Floor)
  == "0.69e1 0.794e-2 lt lt"
#guard sd (expGaussianRatPrecRound (Q "-10000000000000") 10 10 .Floor .Floor)
  == "0.0 0.0 lt eq"
#guard sd (expGaussianRatPrecRound (Q "10000000000000+i") 10 10 .Ceiling .Ceiling)
  == "Infinity Infinity gt gt"
#guard sd (expGaussianRatPrecRound (Q "1/3+i/7") 10 10 .Ceiling .Ceiling)
  == "0.691e1 0.795e-2 gt gt"
#guard sd (expGaussianRatPrecRound (Q "-10000000000000") 10 10 .Ceiling .Ceiling)
  == "0.5e-1073741823 0.0 gt eq"
#guard sd (expGaussianRatPrecRound (Q "10000000000000+i") 10 10 .Down .Down)
  == "0.999e1073741823 0.999e1073741823 lt lt"
#guard sd (expGaussianRatPrecRound (Q "-10000000000000") 10 10 .Down .Down)
  == "0.0 0.0 lt eq"
#guard sd (expGaussianRatPrecRound (Q "-10000000000000+i") 10 10 .Up .Up)
  == "0.5e-1073741823 0.5e-1073741823 gt gt"
#guard sd (expGaussianRatPrecRound (Q "1/3+i/7") 10 10 .Up .Up)
  == "0.691e1 0.795e-2 gt gt"

/-! ## `e^z` and `e^z − 1` with one or two tiny parts

The real part at 10 bits, the imaginary part at 60: a sample of 14440 cases that all agree with
Malachite's `ComplexFloat` (2026-12-25). -/

#guard sd (expM1PrecRound ⟨P (-1000), -P (-40)⟩ 10 60 .Ceiling .Ceiling)
  == "-0.999e-81 -0.999999999999999999e-40 gt gt"
#guard sd (expPrecRound ⟨-P (3), -P (-1000000001)⟩ 10 60 .Floor .Floor)
  == "0.687e-11 -0.687027461944344246e-1000000012 lt lt"
#guard sd (expM1PrecRound ⟨P (-1073741824), -P (29)⟩ 10 60 .Ceiling .Ceiling)
  == "-0.972e1 -0.653135326037126674e-1 gt gt"
#guard sd (expM1PrecRound ⟨-P (-1000000000), P (-1073741824)⟩ 10 60 .Up .Up)
  == "-0.5e-999999999 0.5e-1073741823 lt gt"
#guard sd (expPrecRound ⟨P (-1000), -P (1)⟩ 10 60 .Nearest .Nearest)
  == "-0.832e-1 -0.9092974268256816955e0 gt lt"
#guard sd (expPrecRound ⟨P (-500000000), P (50)⟩ 10 60 .Nearest .Nearest)
  == "0.868e0 0.9927930304178816815e-1 gt lt"
#guard sd (expPrecRound ⟨P (-1073741824), -P (-1000)⟩ 10 60 .Down .Down)
  == "0.999e0 -0.999999999999999999e-1000 lt gt"
#guard sd (expPrecRound ⟨P (-1000000000), P (-2001)⟩ 10 60 .Nearest .Nearest)
  == "0.5e1 0.5e-2000 gt gt"
#guard sd (expPrecRound ⟨P (-1000000000), P (-40)⟩ 10 60 .Ceiling .Ceiling)
  == "0.5e1 0.5e-39 gt gt"
#guard sd (expM1PrecRound ⟨-P (-20), -P (-1000000001)⟩ 10 60 .Up .Up)
  == "-0.5e-19 -0.999999046326138341e-1000000001 lt lt"
#guard sd (expPrecRound ⟨-P (-1000), -P (-20)⟩ 10 60 .Nearest .Nearest)
  == "0.5e1 -0.999999999999848417e-20 gt gt"
#guard sd (expM1PrecRound ⟨-P (-1000000000), -P (29)⟩ 10 60 .Down .Down)
  == "-0.972e1 -0.653135326037126674e-1 gt gt"
#guard sd (expM1PrecRound ⟨P (-500000000), P (-2001)⟩ 10 60 .Floor .Floor)
  == "-0.5e-4002 0.999999999999999999e-2001 lt lt"
#guard sd (expPrecRound ⟨P (-40), -P (-500000000)⟩ 10 60 .Nearest .Nearest)
  == "0.5e1 -0.500000000000454747e-499999999 lt gt"
#guard sd (expM1PrecRound ⟨-P (-500000000), P (-2001)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-4002 0.5e-2000 lt gt"
#guard sd (expM1PrecRound ⟨P (-1), P (-1000000001)⟩ 10 60 .Down .Down)
  == "0.648e0 0.824360635350064073e-1000000000 lt lt"
#guard sd (expPrecRound ⟨-P (29), P (-500000000)⟩ 10 60 .Down .Down)
  == "0.79e-774541002 0.0 lt lt"
#guard sd (expM1PrecRound ⟨-P (-2001), P (-1000)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-1999 0.5e-999 lt gt"
#guard sd (expPrecRound ⟨-P (-1000000000), -P (-1000000001)⟩ 10 60 .Floor .Floor)
  == "0.999e0 -0.5e-1000000000 lt lt"
#guard sd (expPrecRound ⟨P (-1000000000), P (-1)⟩ 10 60 .Nearest .Nearest)
  == "0.878e0 0.958851077208406e-1 gt lt"
#guard sd (expM1PrecRound ⟨-P (50), -P (-1000000001)⟩ 10 60 .Up .Up)
  == "-0.5e1 -0.5e-1073741823 lt lt"
#guard sd (expPrecRound ⟨-P (3), P (-1073741824)⟩ 10 60 .Down .Down)
  == "0.687e-11 0.0 lt lt"
#guard sd (expM1PrecRound ⟨-P (-1000), P (-1000)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-999 0.5e-999 lt gt"
#guard sd (expM1PrecRound ⟨-P (1), P (-1000000001)⟩ 10 60 .Up .Up)
  == "-0.865e0 0.541341132946450768e-1000000003 lt gt"
#guard sd (expM1PrecRound ⟨P (-1073741824), P (-20)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-40 0.999999999999848417e-20 lt lt"
#guard sd (expM1PrecRound ⟨-P (-500000000), P (-500000000)⟩ 10 60 .Floor .Floor)
  == "-0.5e-499999999 0.999999999999999999e-500000000 lt lt"
#guard sd (expM1PrecRound ⟨-P (-500000000), -P (-20)⟩ 10 60 .Up .Up)
  == "-0.5e-40 -0.999999999999848418e-20 lt lt"
#guard sd (expPrecRound ⟨-P (-500000000), P (50)⟩ 10 60 .Up .Up)
  == "0.868e0 0.992793030417881682e-1 gt gt"
#guard sd (expPrecRound ⟨-P (-20), -P (-1000000001)⟩ 10 60 .Up .Up)
  == "0.5e1 -0.999999046326138341e-1000000001 gt lt"
#guard sd (expM1PrecRound ⟨-P (-1000), -P (-1000000001)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-999 -0.5e-1000000000 lt lt"
#guard sd (expPrecRound ⟨-P (-3), -P (-500000000)⟩ 10 60 .Up .Up)
  == "0.883e0 -0.882496902584595403e-500000000 gt lt"
#guard sd (expM1PrecRound ⟨P (-40), P (-1073741824)⟩ 10 60 .Up .Up)
  == "0.501e-39 0.500000000000454748e-1073741823 gt gt"
#guard sd (expPrecRound ⟨P (-1073741824), -P (-1)⟩ 10 60 .Ceiling .Ceiling)
  == "0.878e0 -0.958851077208406e-1 gt gt"
#guard sd (expM1PrecRound ⟨P (-1000), P (-20)⟩ 10 60 .Nearest .Nearest)
  == "-0.5e-40 0.999999999999848417e-20 lt lt"
#guard sd (expPrecRound ⟨-P (-500000000), -P (-40)⟩ 10 60 .Floor .Floor)
  == "0.999e0 -0.5e-39 lt lt"
#guard sd (expPrecRound ⟨P (-1000), P (50)⟩ 10 60 .Nearest .Nearest)
  == "0.868e0 0.9927930304178816815e-1 gt lt"
