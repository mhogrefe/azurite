/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Trig
public import Azurite.AzBigExpFloat.Acosh
public import Azurite.AzBigExpFloat.AcoshRat
public import Azurite.AzBigExpFloat.Acoth
public import Azurite.AzBigExpFloat.AcothRat
public import Azurite.AzBigExpFloat.Acsch
public import Azurite.AzBigExpFloat.AcschRat
public import Azurite.AzBigExpFloat.Asech
public import Azurite.AzBigExpFloat.AsechRat
public import Azurite.AzBigExpFloat.Asinh
public import Azurite.AzBigExpFloat.AsinhRat
public import Azurite.AzBigExpFloat.Atanh
public import Azurite.AzBigExpFloat.AtanhRat
public import Azurite.AzBigExpFloat.Cosh
public import Azurite.AzBigExpFloat.CoshRat
public import Azurite.AzBigExpFloat.Coth
public import Azurite.AzBigExpFloat.CothRat
public import Azurite.AzBigExpFloat.Csch
public import Azurite.AzBigExpFloat.CschRat
public import Azurite.AzBigExpFloat.Gd
public import Azurite.AzBigExpFloat.GdInv
public import Azurite.AzBigExpFloat.GdInvRat
public import Azurite.AzBigExpFloat.GdRat
public import Azurite.AzBigExpFloat.Sech
public import Azurite.AzBigExpFloat.SechRat
public import Azurite.AzBigExpFloat.Sinh
public import Azurite.AzBigExpFloat.SinhCosh
public import Azurite.AzBigExpFloat.SinhCoshRat
public import Azurite.AzBigExpFloat.SinhRat
public import Azurite.AzBigExpFloat.Tanh
public import Azurite.AzBigExpFloat.TanhRat

@[expose] public section

/-!
# Hyperbolic functions on `AzFloat`

Each function is the `AzBigExpFloat` function followed by `fitRange`, with Malachite's signed
zeros: the odd functions (`sinh`, `tanh`, `asinh`, `atanh`, `csch`, `acsch`, `acoth`, the
Gudermannian `gd` and its inverse, and the `sinh` of `sinhCosh`) give a zero the sign of the
argument, which covers `f(±0) = ±0` and `csch(±∞) = acsch(±∞) = acoth(±∞) = ±0`;
`csch(±0) = coth(±0) = acsch(±0) = ±∞`, so at `−0` these are the reflection of `+0`
(`reflectNeg`); the zeros of the even and positive functions (`acosh 1`, `asech 1`, `sech(±∞)`)
are `+0`. A rational argument has no signed zero, so the rational variants use its sign.
-/

namespace Azurite.AzFloat

/-- `sinh(x)`, rounded to precision `p` with `mode` (Malachite's `sinh_prec_round`). -/
def sinhPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinhPrecRound x.big p mode) p mode x.signBit

/-- `sinh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sinh_rational_prec_round`). -/
def sinhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sinhRatPrecRound q p mode) p mode q.sign

/-- `cosh(x)`, rounded to precision `p` with `mode` (Malachite's `cosh_prec_round`). -/
def coshPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.coshPrecRound x.big p mode) p mode true

/-- `cosh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`cosh_rational_prec_round`). -/
def coshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.coshRatPrecRound q p mode) p mode true

/-- `tanh(x)`, rounded to precision `p` with `mode` (Malachite's `tanh_prec_round`). -/
def tanhPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.tanhPrecRound x.big p mode) p mode x.signBit

/-- `tanh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`tanh_rational_prec_round`). -/
def tanhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.tanhRatPrecRound q p mode) p mode q.sign

/-- `sech(x)`, rounded to precision `p` with `mode` (Malachite's `sech_prec_round`). -/
def sechPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sechPrecRound x.big p mode) p mode true

/-- `sech(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`sech_rational_prec_round`). -/
def sechRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sechRatPrecRound q p mode) p mode true

/-- `csch(x)`, rounded to precision `p` with `mode` (Malachite's `csch_prec_round`). -/
def cschPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.cschLimPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.cschLimPrecRound x.big p mode) p mode x.signBit

/-- `csch(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`csch_rational_prec_round`). -/
def cschRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cschRatLimPrecRound q p mode) p mode q.sign

/-- `coth(x)`, rounded to precision `p` with `mode` (Malachite's `coth_prec_round`). -/
def cothPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.cothLimPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.cothLimPrecRound x.big p mode) p mode true

/-- `coth(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`coth_rational_prec_round`). -/
def cothRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cothRatLimPrecRound q p mode) p mode true

/-- `asinh(x)`, rounded to precision `p` with `mode` (Malachite's `asinh_prec_round`). -/
def asinhPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinhPrecRound x.big p mode) p mode x.signBit

/-- `asinh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`asinh_rational_prec_round`). -/
def asinhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asinhRatPrecRound q p mode) p mode q.sign

/-- `acosh(x)`, rounded to precision `p` with `mode` (Malachite's `acosh_prec_round`). -/
def acoshPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acoshPrecRound x.big p mode) p mode true

/-- `acosh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acosh_rational_prec_round`). -/
def acoshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acoshRatPrecRound q p mode) p mode true

/-- `atanh(x)`, rounded to precision `p` with `mode` (Malachite's `atanh_prec_round`). -/
def atanhPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanhPrecRound x.big p mode) p mode x.signBit

/-- `atanh(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`atanh_rational_prec_round`). -/
def atanhRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.atanhRatPrecRound q p mode) p mode q.sign

/-- `asech(x)`, rounded to precision `p` with `mode` (Malachite's `asech_prec_round`). -/
def asechPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asechPrecRound x.big p mode) p mode true

/-- `asech(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`asech_rational_prec_round`). -/
def asechRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.asechRatPrecRound q p mode) p mode true

/-- `acsch(x)`, rounded to precision `p` with `mode` (Malachite's `acsch_prec_round`). -/
def acschPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if x.negZero then reflectNeg (fun m => fitRange (AzBigExpFloat.acschLimPrecRound .zero p m)
      p m true) mode
  else fitRange (AzBigExpFloat.acschLimPrecRound x.big p mode) p mode x.signBit

/-- `acsch(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acsch_rational_prec_round`). -/
def acschRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acschRatLimPrecRound q p mode) p mode q.sign

/-- `acoth(x)`, rounded to precision `p` with `mode` (Malachite's `acoth_prec_round`). -/
def acothPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acothPrecRound x.big p mode) p mode x.signBit

/-- `acoth(q)` of a rational, rounded to precision `p` with `mode` (Malachite's
`acoth_rational_prec_round`). -/
def acothRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.acothRatPrecRound q p mode) p mode q.sign

/-- The Gudermannian `gd(x) = atan(sinh x)`, rounded to precision `p` with `mode` (Malachite's
`gudermannian_prec_round`). -/
def gdPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gdPrecRound x.big p mode) p mode x.signBit

/-- The inverse Gudermannian `gd⁻¹(x) = asinh(tan x)`, rounded to precision `p` with `mode`
(Malachite's `inverse_gudermannian_prec_round`). -/
def gdInvPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gdInvPrecRound x.big p mode) p mode x.signBit

/-- The Gudermannian `gd(q) = atan(sinh q)` of a rational, rounded to precision `p` with `mode`
(Malachite's `gudermannian_rational_prec_round`). -/
def gdRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gdRatPrecRound q p mode) p mode q.sign

/-- The inverse Gudermannian `gd⁻¹(q) = asinh(tan q)` of a rational, rounded to precision `p` with
`mode` (Malachite's `inverse_gudermannian_rational_prec_round`). -/
def gdInvRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gdInvRatPrecRound q p mode) p mode q.sign


/-- `(sinh x, cosh x)` (Malachite's `sinh_cosh_prec_round`). -/
def sinhCoshPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinhCoshPrecRound x.big p mode
  (fitRange r.1 p mode x.signBit, fitRange r.2 p mode true)

/-- `(sinh q, cosh q)` of a rational (Malachite's `sinh_cosh_rational_prec_round`). -/
def sinhCoshRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) :
    (AzFloat × Ordering) × (AzFloat × Ordering) :=
  let r := AzBigExpFloat.sinhCoshRatPrecRound q p mode
  (fitRange r.1 p mode q.sign, fitRange r.2 p mode true)

end Azurite.AzFloat
