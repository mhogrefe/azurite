/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzComplexFloat.Ln
import Azurite.AzComplexFloat.ToString
import Azurite.AzGaussianRat.Parse

/-!
# Tests for `ln z` and `ln(1 + z)` on `AzComplexFloat`

At 12 bits for the real part and 60 for the imaginary part, in all rounding modes.  The finite values are a
sample of 4724 cases computed independently at 9000 bits; the special values and signs of zeros are a
sample of cases that agree with MPC's `log` (2026-12-25), except that `ln(1 + z) = z` for the four zeros.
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
private def o : Ordering → String | .lt => "lt" | .eq => "eq" | .gt => "gt"
/-- A part as `m e k`, the value `m · 2^k` with `1/2 ≤ |m| < 1`. -/
private def ds (x : AzFloat) : String := match x.exponent? with
  | some e => s!"{x.big >>> e}e{e.toInt}"
  | none => toString x
private def sd (r : Rounded) : String := s!"{ds r.1.re} {ds r.1.im} {o r.2.1} {o r.2.2}"

/-! ## `ln z`: values -/

#guard sd (lnPrecRound (C "-1152921504606846975*-60" "1*1000") 12 60 .Floor .Floor)
  == "0.6768e10 0.785398163397448309e1 lt lt"
#guard sd (lnPrecRound (C "-1*-20" "-1152921504606846977*-60") 12 60 .Up .Up)
  == "0.5002e-40 -0.785398640234606513e1 gt lt"
#guard sd (lnPrecRound (C "-2097151*-20" "5*-2") 12 60 .Up .Up)
  == "0.8582e0 0.6457482809843305424e2 gt gt"
#guard sd (lnPrecRound (C "-1152921504606846975*-60" "1*-1000") 12 60 .Up .Up)
  == "-0.5002e-59 0.78539816339744831e2 lt gt"
#guard sd (lnPrecRound (C "1*-1" "1*-20") 12 60 .Down .Down)
  == "-0.693e0 0.99999999999878734e-19 gt lt"
#guard sd (lnPrecRound (C "-1*1000" "-1*0") 12 60 .Nearest .Nearest)
  == "0.677e10 -0.785398163397448309e2 gt gt"
#guard sd (lnPrecRound (C "-1048575*-20" "-1*-20") 12 60 .Floor .Floor)
  == "-0.5e-19 -0.785397924978641835e2 lt lt"
#guard sd (lnPrecRound (C "1048575*-20" "-1*-41") 12 60 .Down .Down)
  == "-0.5e-19 -0.5000004768376129505e-40 gt gt"
#guard sd (lnPrecRound (C "1*-1" "1152921504606846977*-60") 12 60 .Ceiling .Ceiling)
  == "0.8926e-3 0.553574358897045252e1 gt gt"
#guard sd (lnPrecRound (C "1*0" "-1048575*-20") 12 60 .Up .Up)
  == "0.6934e-1 -0.785397686560062733e0 gt lt"
#guard sd (lnPrecRound (C "-1*-41" "-1048577*-20") 12 60 .Up .Up)
  == "0.5e-19 -0.785398163397675684e1 gt lt"
#guard sd (lnPrecRound (C "1*-2001" "1152921504606846975*-60") 12 60 .Up .Up)
  == "-0.5002e-59 0.78539816339744831e1 lt gt"
#guard sd (lnPrecRound (C "1048575*-20" "-1048575*-20") 12 60 .Ceiling .Ceiling)
  == "0.6934e-1 -0.785398163397448309e0 gt gt"
#guard sd (lnPrecRound (C "1*-1000" "1*1000") 12 60 .Ceiling .Ceiling)
  == "0.677e10 0.78539816339744831e1 gt gt"
#guard sd (lnPrecRound (C "1152921504606846975*-60" "-1*1000") 12 60 .Floor .Floor)
  == "0.6768e10 -0.78539816339744831e1 lt lt"
#guard sd (lnPrecRound (C "5*-2" "1152921504606846975*-60") 12 60 .Up .Up)
  == "0.9412e-1 0.674740942223552663e0 gt gt"
#guard sd (lnPrecRound (C "1*-2001" "1152921504606846977*-60") 12 60 .Up .Up)
  == "0.5e-59 0.78539816339744831e1 gt gt"
#guard sd (lnPrecRound (C "1*-1000" "3*-1") 12 60 .Up .Up)
  == "0.811e-1 0.78539816339744831e1 gt gt"
#guard sd (lnPrecRound (C "5*-2" "-1*-41") 12 60 .Up .Up)
  == "0.8926e-2 -0.8e-41 gt lt"
#guard sd (lnPrecRound (C "-2097153*-20" "-1*1") 12 60 .Down .Down)
  == "0.5198e1 -0.589048682152716796e2 lt gt"
#guard sd (lnPrecRound (C "1048577*-20" "1*-1") 12 60 .Up .Up)
  == "0.8928e-3 0.927294455062741184e-1 gt gt"
#guard sd (lnPrecRound (C "1*-1" "-2097151*-20") 12 60 .Ceiling .Ceiling)
  == "0.7236e0 -0.662908775735501855e1 gt gt"
#guard sd (lnPrecRound (C "-1*1000" "-1048575*-20") 12 60 .Down .Down)
  == "0.6768e10 -0.785398163397448309e2 lt gt"
#guard sd (lnPrecRound (C "-1*-41" "-1152921504606846975*-60") 12 60 .Floor .Floor)
  == "-0.5e-59 -0.785398163397675684e1 lt lt"
#guard sd (lnPrecRound (C "-1152921504606846975*-60" "1*1000") 12 60 .Up .Up)
  == "0.677e10 0.78539816339744831e1 gt gt"
#guard sd (lnPrecRound (C "1048575*-20" "-1*1000") 12 60 .Floor .Floor)
  == "0.6768e10 -0.78539816339744831e1 lt lt"

/-! ## `ln(1 + z)`: values -/

#guard sd (lnP1PrecRound (C "-1*-2001" "-3*-1") 12 60 .Down .Down)
  == "0.589e0 -0.982793723247329068e0 lt gt"
#guard sd (lnP1PrecRound (C "1048575*-20" "1*-1") 12 60 .Down .Down)
  == "0.7234e0 0.97991510129557163e-2 lt lt"
#guard sd (lnP1PrecRound (C "-1*-41" "-1*-1000") 12 60 .Down .Down)
  == "-0.5e-40 -0.500000000000227374e-999 gt gt"
#guard sd (lnP1PrecRound (C "-1*-41" "-1*0") 12 60 .Nearest .Nearest)
  == "0.693e-1 -0.785398163397675683e0 lt gt"
#guard sd (lnP1PrecRound (C "-1*0" "-1048577*-20") 12 60 .Floor .Floor)
  == "0.9998e-20 -0.78539816339744831e1 lt lt"
#guard sd (lnP1PrecRound (C "-1*1" "-1048575*-20") 12 60 .Ceiling .Ceiling)
  == "0.6934e-1 -0.589048741757432626e2 gt gt"
#guard sd (lnP1PrecRound (C "-1*1" "-2097151*-20") 12 60 .Floor .Floor)
  == "0.8047e0 -0.5086110316326596945e2 lt lt"
#guard sd (lnP1PrecRound (C "-1*1" "1*-2001") 12 60 .Up .Up)
  == "0.5e-4002 0.78539816339744831e2 gt gt"
#guard sd (lnP1PrecRound (C "1*-1" "-1*0") 12 60 .Up .Up)
  == "0.5894e0 -0.588002603547567552e0 gt lt"
#guard sd (lnP1PrecRound (C "-1048575*-20" "1*-1") 12 60 .Up .Up)
  == "-0.6934e0 0.785397209723131905e1 lt gt"
#guard sd (lnP1PrecRound (C "1*0" "-1152921504606846975*-60") 12 60 .Floor .Floor)
  == "0.8047e0 -0.927295218001612232e-1 lt lt"
#guard sd (lnP1PrecRound (C "3*-501" "-1*-1") 12 60 .Down .Down)
  == "0.8923e-3 -0.927295218001612232e-1 lt gt"
#guard sd (lnP1PrecRound (C "-3*-1" "-1*-41") 12 60 .Nearest .Nearest)
  == "-0.693e0 -0.785398163397220936e2 gt gt"
#guard sd (lnP1PrecRound (C "-2097151*-20" "1*-20") 12 60 .Ceiling .Ceiling)
  == "-0.9998e-20 0.785397924978641835e2 gt gt"
#guard sd (lnP1PrecRound (C "1*-1000" "-1*-1") 12 60 .Nearest .Nearest)
  == "0.8926e-3 -0.927295218001612232e-1 gt gt"
#guard sd (lnP1PrecRound (C "1152921504606846975*-60" "1*0") 12 60 .Up .Up)
  == "0.805e0 0.927295218001612233e-1 gt gt"
#guard sd (lnP1PrecRound (C "-1*1000" "-1*-20") 12 60 .Floor .Floor)
  == "0.6768e10 -0.78539816339744831e2 lt lt"
#guard sd (lnP1PrecRound (C "-1048575*-20" "-1048577*-20") 12 60 .Up .Up)
  == "0.5e-19 -0.785397686560744854e1 gt lt"
#guard sd (lnP1PrecRound (C "-1*-1" "1152921504606846977*-60") 12 60 .Nearest .Nearest)
  == "0.8926e-3 0.553574358897045251e1 gt lt"
#guard sd (lnP1PrecRound (C "-2097151*-20" "-1*-41") 12 60 .Floor .Floor)
  == "-0.5002e-19 -0.785398163397334623e2 lt lt"
#guard sd (lnP1PrecRound (C "1048577*-20" "-2097153*-20") 12 60 .Ceiling .Ceiling)
  == "0.52e1 -0.785398163397448309e0 gt gt"
#guard sd (lnP1PrecRound (C "-1*1" "-1048575*-20") 12 60 .Down .Down)
  == "0.693e-1 -0.589048741757432626e2 lt gt"
#guard sd (lnP1PrecRound (C "-3*-1" "1048575*-20") 12 60 .Floor .Floor)
  == "0.8923e-3 0.508611079316430083e2 lt lt"
#guard sd (lnP1PrecRound (C "1*0" "-1*-2001") 12 60 .Up .Up)
  == "0.6934e0 -0.5e-2001 gt lt"
#guard sd (lnP1PrecRound (C "-1048575*-20" "1*-1000") 12 60 .Down .Down)
  == "-0.8662e4 0.999999999999999999e-980 gt lt"
#guard sd (lnP1PrecRound (C "-1*-20" "-1*-20") 12 60 .Nearest .Nearest)
  == "-0.5e-19 -0.500000476837461368e-19 lt gt"
#guard sd (lnP1PrecRound (C "-2097153*-20" "1*1000") 12 60 .Down .Down)
  == "0.6768e10 0.785398163397448309e1 lt lt"
#guard sd (lnP1PrecRound (C "1048575*-20" "1*-2001") 12 60 .Down .Down)
  == "0.693e0 0.500000238418692788e-2001 lt lt"
#guard sd (lnP1PrecRound (C "-1*-1" "-3*-1") 12 60 .Nearest .Nearest)
  == "0.9163e-1 -0.624522886199127213e1 lt lt"
#guard sd (lnP1PrecRound (C "-1048577*-20" "-1*1") 12 60 .Up .Up)
  == "0.6934e0 -0.785398401816027412e1 gt lt"
#guard sd (lnP1PrecRound (C "-1*-20" "3*-1") 12 60 .Nearest .Nearest)
  == "0.5894e0 0.98279416340483503e0 gt gt"
#guard sd (lnP1PrecRound (C "-1*-20" "1*-1") 12 60 .Down .Down)
  == "0.8923e-3 0.927295980941647434e-1 lt lt"
#guard sd (lnP1PrecRound (C "3*-1" "5*-2") 12 60 .Up .Up)
  == "0.5142e1 0.927295218001612233e-1 gt gt"
#guard sd (lnP1PrecRound (C "-1*-20" "1*0") 12 60 .Floor .Floor)
  == "0.693e-1 0.785398640234833886e0 lt lt"

/-! ## `ln z`: special values and signed zeros -/

#guard sd (lnPrecRound (C "-1152921504606846977*-60" "inf") 12 60 .Floor .Floor)
  == "Infinity 0.785398163397448309e1 eq lt"
#guard sd (lnPrecRound (C "0" "1048577*-20") 12 60 .Nearest .Nearest)
  == "0.5e-19 0.785398163397448309e1 gt lt"
#guard sd (lnPrecRound (C "-0" "-1*-1000") 12 60 .Down .Down)
  == "-0.6768e10 -0.785398163397448309e1 gt gt"
#guard sd (lnPrecRound (C "-0" "-inf") 12 60 .Nearest .Nearest)
  == "Infinity -0.785398163397448309e1 eq gt"
#guard sd (lnPrecRound (C "inf" "3*-501") 12 60 .Up .Up)
  == "Infinity 0.0 eq eq"
#guard sd (lnPrecRound (C "inf" "1*1000") 12 60 .Down .Down)
  == "Infinity 0.0 eq eq"
#guard sd (lnPrecRound (C "nan" "0") 12 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sd (lnPrecRound (C "1*-1" "nan") 12 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sd (lnPrecRound (C "nan" "0") 12 60 .Nearest .Nearest)
  == "NaN NaN eq eq"
#guard sd (lnPrecRound (C "-0" "3*-501") 12 60 .Nearest .Nearest)
  == "-0.676e9 0.785398163397448309e1 gt lt"
#guard sd (lnPrecRound (C "-1*0" "inf") 12 60 .Floor .Floor)
  == "Infinity 0.785398163397448309e1 eq lt"
#guard sd (lnPrecRound (C "inf" "1*-1000") 12 60 .Down .Down)
  == "Infinity 0.0 eq eq"
#guard sd (lnPrecRound (C "0" "1*-2001") 12 60 .Ceiling .Ceiling)
  == "-0.677e11 0.78539816339744831e1 gt gt"
#guard sd (lnPrecRound (C "-1*1000" "0") 12 60 .Down .Down)
  == "0.6768e10 0.785398163397448309e2 lt lt"
#guard sd (lnPrecRound (C "0" "0") 12 60 .Down .Down)
  == "-Infinity 0.0 eq eq"
#guard sd (lnPrecRound (C "-1048577*-20" "inf") 12 60 .Floor .Floor)
  == "Infinity 0.785398163397448309e1 eq lt"
#guard sd (lnPrecRound (C "1048577*-20" "inf") 12 60 .Ceiling .Ceiling)
  == "Infinity 0.78539816339744831e1 eq gt"
#guard sd (lnPrecRound (C "-0" "-2097153*-20") 12 60 .Ceiling .Ceiling)
  == "0.6934e0 -0.785398163397448309e1 gt gt"
#guard sd (lnPrecRound (C "1152921504606846977*-60" "0") 12 60 .Nearest .Nearest)
  == "0.5e-59 0.0 gt eq"
#guard sd (lnPrecRound (C "nan" "1048575*-20") 12 60 .Down .Down)
  == "NaN NaN eq eq"
#guard sd (lnPrecRound (C "-1048577*-20" "0") 12 60 .Nearest .Nearest)
  == "0.5e-19 0.785398163397448309e2 gt lt"
#guard sd (lnPrecRound (C "-3*-1" "nan") 12 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sd (lnPrecRound (C "-1*-20" "-inf") 12 60 .Nearest .Nearest)
  == "Infinity -0.785398163397448309e1 eq gt"
#guard sd (lnPrecRound (C "inf" "1048577*-20") 12 60 .Ceiling .Ceiling)
  == "Infinity 0.0 eq eq"

/-! ## `ln(1 + z)`: special values and signed zeros -/

#guard sd (lnP1PrecRound (C "inf" "1*1000") 12 60 .Floor .Floor)
  == "Infinity 0.0 eq eq"
#guard sd (lnP1PrecRound (C "nan" "-1152921504606846975*-60") 12 60 .Ceiling .Ceiling)
  == "NaN NaN eq eq"
#guard sd (lnP1PrecRound (C "1*-2001" "0") 12 60 .Ceiling .Ceiling)
  == "0.5e-2000 0.0 gt eq"
#guard sd (lnP1PrecRound (C "1*-1000" "-inf") 12 60 .Up .Up)
  == "Infinity -0.78539816339744831e1 eq lt"
#guard sd (lnP1PrecRound (C "0" "1048577*-20") 12 60 .Ceiling .Ceiling)
  == "0.6934e-1 0.78539864023437914e0 gt gt"
#guard sd (lnP1PrecRound (C "-inf" "-1*0") 12 60 .Down .Down)
  == "Infinity -0.785398163397448309e2 eq gt"
#guard sd (lnP1PrecRound (C "-inf" "-1*0") 12 60 .Floor .Floor)
  == "Infinity -0.78539816339744831e2 eq lt"
#guard sd (lnP1PrecRound (C "inf" "-3*-1") 12 60 .Ceiling .Ceiling)
  == "Infinity -0.0 eq eq"
#guard sd (lnP1PrecRound (C "-inf" "-0") 12 60 .Up .Up)
  == "Infinity -0.78539816339744831e2 eq lt"
#guard sd (lnP1PrecRound (C "0" "-1*1000") 12 60 .Up .Up)
  == "0.677e10 -0.78539816339744831e1 gt lt"
#guard sd (lnP1PrecRound (C "-1*-1" "nan") 12 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sd (lnP1PrecRound (C "nan" "-1*-1") 12 60 .Ceiling .Ceiling)
  == "NaN NaN eq eq"
#guard sd (lnP1PrecRound (C "nan" "-1152921504606846975*-60") 12 60 .Up .Up)
  == "NaN NaN eq eq"
#guard sd (lnP1PrecRound (C "-2097153*-20" "nan") 12 60 .Ceiling .Ceiling)
  == "NaN NaN eq eq"
#guard sd (lnP1PrecRound (C "1048577*-20" "-inf") 12 60 .Ceiling .Ceiling)
  == "Infinity -0.785398163397448309e1 eq gt"
#guard sd (lnP1PrecRound (C "-inf" "1048577*-20") 12 60 .Nearest .Nearest)
  == "Infinity 0.785398163397448309e2 eq lt"
#guard sd (lnP1PrecRound (C "0" "1*-20") 12 60 .Ceiling .Ceiling)
  == "0.5e-40 0.999999999999696835e-20 gt gt"
#guard sd (lnP1PrecRound (C "inf" "-1*0") 12 60 .Floor .Floor)
  == "Infinity -0.0 eq eq"
#guard sd (lnP1PrecRound (C "-1048577*-20" "-inf") 12 60 .Ceiling .Ceiling)
  == "Infinity -0.785398163397448309e1 eq gt"
#guard sd (lnP1PrecRound (C "-1152921504606846975*-60" "0") 12 60 .Nearest .Nearest)
  == "-0.65e6 0.0 lt eq"
#guard sd (lnP1PrecRound (C "1*-1000" "0") 12 60 .Down .Down)
  == "0.9998e-1000 0.0 lt eq"
#guard sd (lnP1PrecRound (C "1*1000" "inf") 12 60 .Down .Down)
  == "Infinity 0.785398163397448309e1 eq lt"
#guard sd (lnP1PrecRound (C "inf" "-3*-1") 12 60 .Up .Up)
  == "Infinity -0.0 eq eq"
#guard sd (lnP1PrecRound (C "1*1000" "-inf") 12 60 .Nearest .Nearest)
  == "Infinity -0.785398163397448309e1 eq gt"
#guard sd (lnP1PrecRound (C "0" "0") 12 60 .Nearest .Nearest) == "0.0 0.0 eq eq"
#guard sd (lnP1PrecRound (C "-0" "-0") 12 60 .Nearest .Nearest) == "-0.0 -0.0 eq eq"
#guard sd (lnP1PrecRound (C "-1*0" "0") 12 60 .Nearest .Nearest) == "-Infinity 0.0 eq eq"
#guard sd (lnP1PrecRound (C "-1*0" "-0") 12 60 .Nearest .Nearest) == "-Infinity -0.0 eq eq"
#guard sd (lnP1PrecRound (C "-inf" "-0") 12 60 .Nearest .Nearest)
  == "Infinity -0.785398163397448309e2 eq gt"

/-! ## At the ends of the exponent range -/

private def L : AzFloat := .ofBig (.powerOf2 (AzInt.ofInt (-1073741824)))
-- the real part, `2^(−2^31 − 1)`, underflows
#guard sd (lnP1PrecRound ⟨.posZero, L⟩ 12 60 .Nearest .Nearest) == "0.0 0.5e-1073741823 lt gt"
#guard sd (lnP1PrecRound ⟨.posZero, L⟩ 12 60 .Ceiling .Floor) == "0.5e-1073741823 0.0 gt lt"
#guard sd (lnP1PrecRound ⟨L, -L⟩ 12 60 .Floor .Nearest) == "0.0 -0.5e-1073741823 lt lt"
#guard toString (lnPrecRound ⟨L, L⟩ 12 12 .Nearest .Nearest).1 == "-7.442e8+0.7854i"

/-! ## Without precisions, and Gaussian rationals -/

-- at one bit
#guard toString (ln (.ofBig ⟨.two, .two⟩)) == "1.0+1.0i"
#guard toString (lnGaussianRatPrecRound ((AzGaussianRat.parse "3/5+4i/5").get!) 53 53 .Nearest .Nearest).1
  == "0.9272952180016122i"
#guard toString (lnP1GaussianRatPrecRound ((AzGaussianRat.parse "1/3-2i/7").get!) 53 53 .Nearest .Nearest).1
  == "0.3101297324057264-0.21109333322274654i"
#guard toString (lnGaussianRatPrecRound ((AzGaussianRat.parse "-5/7").get!) 53 53 .Nearest .Nearest).1
  == "-0.33647223662121295+3.141592653589793i"
