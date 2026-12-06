/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzBigExpFloat.OfString
import Azurite.AzBigExpFloat.TanhRat
import Azurite.AzBigExpFloat.Tanh
import Azurite.AzBigExpFloat.ToString
import Azurite.AzRat.Parse

/-!
# Tests for `tanh q` of a rational

The special values (`0`, `p = 0`), the correctly rounded 53-bit values at exact rationals from
`10^(−30)/3` to `700/3` in three modes, the transition to `±1`, 1-, 2-, 20-, 113- and 200-bit
results, agreement with the float `tanh` at representable arguments, oddness, 200-bit strings,
tiny rationals `±2^(−5000)`, `±1/(3·2^5000)` (just inside `q`, at no cost), and large rationals
`±10^6/3`, `±2^5000/3` (just inside `±1`, at no cost).  References: an independent 6000-bit
fixed-point evaluation of `(e^(2q) − 1)/(e^(2q) + 1)` rounded with exact rationals.
-/

open Azurite Azurite.AzBigExpFloat

private def Q (s : String) : AzRat := (AzRat.parse s).get!
/-- A float input from its decimal spelling, rounded to nearest at `p` bits. -/
private def X (s : String) (p : Nat) : AzBigExpFloat := (ofDecimalString s p).get!
private def h (x : AzBigExpFloat) (k : Int) : AzBigExpFloat := x <<< AzInt.ofInt k
private def dn : AzBigExpFloat := X "0.9999999999999999" 53
private def T (q : String) (p : Nat) (m : RoundingMode := .Nearest) :=
  tanhRatPrecRound (Q q) p m
/-- A result as its decimal output and its comparison tag. -/
private def D (r : AzBigExpFloat × Ordering) : String × Ordering := (toString r.1, r.2)

-- special values
#guard D (T "0" 53) == ("0.0", .eq)
#guard D (T "0" 0) == ("0.0", .eq)
#guard D (T "1/3" 0) == ("NaN", .eq)

-- correctly rounded values at exact rationals
#guard D (T "1" 53) == ("0.7615941559557649", .lt)
#guard D (T "-1" 53) == ("-0.7615941559557649", .gt)
#guard D (T "1/3" 53) == ("0.32151273753163434", .lt)
#guard D (T "-2/7" 53) == ("-0.27818549032570244", .lt)
#guard D (T "22/7" 53) == ("0.9962814746419252", .lt)
#guard D (T "355/113" 53) == ("0.9962720782059952", .lt)
#guard D (T "-7/5" 53) == ("-0.8853516482022625", .lt)
#guard D (T "10" 53) == ("0.9999999958776927", .lt)
#guard D (T "-100/3" 53) == ("-1.0", .lt)
#guard D (T "1/1000" 53) == ("0.0009999996666668", .gt)
#guard D (T "-1/1000000007" 53) == ("-9.99999993e-10", .lt)
#guard D (T "3/1125899906842624" 53) == ("2.6645352591003757e-15", .gt)
#guard D (T "1/3000000000000000000000000000000" 53) == ("3.3333333333333333e-31", .lt)
#guard D (T "700/3" 53) == ("1.0", .gt)
#guard D (T "1/3" 53 .Floor) == ("0.32151273753163434", .lt)
#guard D (T "-2/7" 53 .Floor) == ("-0.27818549032570244", .lt)
#guard D (T "22/7" 53 .Floor) == ("0.9962814746419252", .lt)
#guard D (T "-100/3" 53 .Floor) == ("-1.0", .lt)
#guard D (T "1/1000000007" 53 .Floor) == ("9.999999929999998e-10", .lt)
#guard D (T "1/3" 53 .Ceiling) == ("0.3215127375316344", .gt)
#guard D (T "-2/7" 53 .Ceiling) == ("-0.2781854903257024", .gt)
#guard D (T "22/7" 53 .Ceiling) == ("0.9962814746419253", .gt)
#guard D (T "-100/3" 53 .Ceiling) == ("-0.9999999999999999", .gt)
#guard D (T "1/1000000007" 53 .Ceiling) == ("9.99999993e-10", .gt)
#guard D (T "1/3" 20) == ("0.3215127", .lt)
#guard D (T "1/3" 1) == ("0.2", .lt)
#guard D (T "-22/7" 2) == ("-1.0", .lt)
#guard D (T "1/3" 113) == ("0.32151273753163434471940622242520647", .gt)
#guard D (T "-7/5" 200) == ("-0.8853516482022625075834176520255739294556771042910727915014155", .gt)

-- the transition to `±1`
#guard D (T "55/3" 53) == ("0.9999999999999998", .gt)
#guard D (T "55/3" 53 .Floor) == ("0.9999999999999997", .lt)
#guard D (T "55/3" 53 .Ceiling) == ("0.9999999999999998", .gt)
#guard D (T "-58/3" 53) == ("-1.0", .lt)
#guard D (T "-58/3" 53 .Floor) == ("-1.0", .lt)
#guard D (T "-58/3" 53 .Ceiling) == ("-0.9999999999999999", .gt)
#guard D (T "61/3" 53) == ("1.0", .gt)
#guard D (T "61/3" 53 .Floor) == ("0.9999999999999999", .lt)
#guard D (T "61/3" 53 .Ceiling) == ("1.0", .gt)

-- agreement with the float `tanh` at representable arguments, oddness
#guard T "3/2" 53 == tanhPrecRound (X "1.5" 53) 53 .Nearest
#guard T "-5/1024" 53 .Floor == tanhPrecRound (X "-0.0048828125" 53) 53 .Floor
#guard T "100" 20 .Ceiling == tanhPrecRound (X "100" 53) 20 .Ceiling
#guard tanhRat (Q "1/3") 53 == (T "1/3" 53).1
private def odd (q : AzRat) (p : Nat) (m : RoundingMode) : Bool :=
  let r := tanhRatPrecRound q p (-m)
  tanhRatPrecRound (-q) p m == (-r.1, r.2.swap)
#guard odd (Q "1/3") 53 .Nearest && odd (Q "22/7") 53 .Floor
#guard odd (Q "1/1000000007") 20 .Ceiling && odd (Q "1000000/3") 53 .Floor
#guard toString (tanhRat (Q "1/3") 200) == "0.32151273753163434471940622242520646600529200250208351\
  1679805"
#guard toString (tanhRat (Q "-22/7") 200) == "-0.99628147464192520836125220785430942659848830893950\
  6626792741"

-- tiny rationals: just inside `q`
private def pw (k : Nat) : AzRat := AzRat.ofAzNats (AzNat.ofNat 1) ((AzNat.ofNat 1) <<< k)
#guard D (tanhRatPrecRound (pw 5000) 53 .Nearest) == ("7.079811261048173e-1506", .gt)
#guard D (tanhRatPrecRound (pw 5000) 53 .Ceiling) == ("7.079811261048173e-1506", .gt)
#guard D (tanhRatPrecRound (pw 5000) 53 .Floor) == ("7.079811261048172e-1506", .lt)
#guard D (tanhRatPrecRound (-(pw 5000)) 53 .Nearest) == ("-7.079811261048173e-1506", .lt)
#guard D (tanhRatPrecRound (-(pw 5000)) 53 .Ceiling) == ("-7.079811261048172e-1506", .gt)
#guard D (tanhRatPrecRound (Q "1/3" * pw 5000) 53 .Nearest) == ("2.3599370870160575e-1506", .lt)
#guard D (tanhRatPrecRound (Q "1/3" * pw 5000) 53 .Ceiling) == ("2.359937087016058e-1506", .gt)

-- large rationals: just inside `±1`
private def bigOk (q : AzRat) : Bool :=
  tanhRatPrecRound q 53 .Nearest == (X "1" 53, .gt)
    && tanhRatPrecRound q 53 .Ceiling == (X "1" 53, .gt)
    && tanhRatPrecRound q 53 .Floor == (dn, .lt)
    && tanhRatPrecRound (-q) 53 .Nearest == (X "-1" 53, .lt)
    && tanhRatPrecRound (-q) 53 .Ceiling == (-dn, .gt)
    && tanhRatPrecRound q 200 .Nearest == (X "1" 200, .gt)
#guard bigOk (Q "1000000/3")
#guard bigOk (Q "1/3" * (pw 5000)⁻¹)
#guard bigOk (Q "700/3")
