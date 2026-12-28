/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.DigitConstants
public import Azurite.AzFloat.Trig
public import Azurite.AzBigExpFloat.AddMul
public import Azurite.AzBigExpFloat.AddMulRat
public import Azurite.AzBigExpFloat.AddSubRat
public import Azurite.AzBigExpFloat.Atan2
public import Azurite.AzBigExpFloat.Catalan
public import Azurite.AzBigExpFloat.Constants
public import Azurite.AzBigExpFloat.DivRat
public import Azurite.AzBigExpFloat.Dottie
public import Azurite.AzBigExpFloat.EulerGamma
public import Azurite.AzBigExpFloat.ExpConstants
public import Azurite.AzBigExpFloat.GammaConstants
public import Azurite.AzBigExpFloat.GaussConstant
public import Azurite.AzBigExpFloat.Gelfond
public import Azurite.AzBigExpFloat.GelfondSchneider
public import Azurite.AzBigExpFloat.GlaisherKinkelin
public import Azurite.AzBigExpFloat.Lemniscate
public import Azurite.AzBigExpFloat.Ln2
public import Azurite.AzBigExpFloat.MulAddMul
public import Azurite.AzBigExpFloat.MulAddMulRat
public import Azurite.AzBigExpFloat.MulRat
public import Azurite.AzBigExpFloat.OmegaConstant
public import Azurite.AzBigExpFloat.Phi
public import Azurite.AzBigExpFloat.Pi
public import Azurite.AzBigExpFloat.PiConstants
public import Azurite.AzBigExpFloat.Precision
public import Azurite.AzBigExpFloat.PrimeConstant
public import Azurite.AzBigExpFloat.Product
public import Azurite.AzBigExpFloat.ProuhetThueMorse
public import Azurite.AzBigExpFloat.Ramanujan
public import Azurite.AzBigExpFloat.RatPow
public import Azurite.AzBigExpFloat.RatPowRat
public import Azurite.AzBigExpFloat.Rem
public import Azurite.AzBigExpFloat.RoundToInteger
public import Azurite.AzBigExpFloat.SqrtRat
public import Azurite.AzBigExpFloat.Sum

@[expose] public section

/-!
# Constants and the remaining arithmetic on `AzFloat`

Each function is the `AzBigExpFloat` function followed by `fitRange`. The constants never vanish.
The signs of exact zeros follow Malachite's documentation: a rational zero leaves a float term
exactly as it is (`x + 0 = x`, `0 − x = −x`), so `±0 ± 0` keeps the float's sign; sums of two
terms (`addMul`, `mulAddMul`, …) keep the sign of two zero terms of the same sign and are `+0`
otherwise, `−0` in `Floor` mode (`fusedZeroSign`), and the same rule applies to list sums
(`sumZeroSign`); products and quotients by rationals take the exclusive-or of the signs (a
rational is positive when it is at least `0`), list products the parity of the negative factors
(`productZeroSign`); `q / (−0)` is the reflection of `q / (+0)`; the remainder, the roundings to
integers and `setPrecRound` give a zero the sign of `x`.
-/

namespace Azurite.AzFloat

/-! ### Helpers for signed zeros -/

/-- The sign of an exact zero of a sum of two terms (`true` for `+0`), given whether each term is
a zero and its sign: two zeros of the same sign keep it; otherwise (zeros of different signs, or
an exact cancellation of nonzero terms) `+0`, except `−0` in `Floor` mode. -/
def fusedZeroSign (z₁ s₁ z₂ s₂ : Bool) (mode : RoundingMode) : Bool :=
  if z₁ && z₂ && s₁ == s₂ then s₁ else mode != .Floor

/-- The sign of an exact zero sum of a list: the empty sum is `+0`; zeros all of one sign keep
it; otherwise `+0`, except `−0` in `Floor` mode (Malachite's `sum_prec_round`). -/
def sumZeroSign (xs : List AzFloat) (mode : RoundingMode) : Bool :=
  if xs.all (·.isZero) then
    if xs.all (!·.negZero) then true
    else if xs.all (·.negZero) then false
    else mode != .Floor
  else mode != .Floor

/-- The sign of a zero product: negative exactly when an odd number of factors are negative
(Malachite's `product_prec_round`). -/
def productZeroSign (xs : List AzFloat) : Bool :=
  (xs.filter (!·.signBit)).length % 2 == 0

/-! ### Constants with a fuel bound -/

/-- Euler's constant `γ`, correctly rounded to precision `p` with `mode` (Malachite's
`euler_gamma_prec_round`); `NaN` if `AzBigExpFloat.eulerGammaPrecRound` runs out of fuel. -/
def eulerGammaPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.eulerGammaPrecRound p mode) p mode true

/-- The Glaisher–Kinkelin constant `A`, correctly rounded to precision `p` with `mode`; `NaN` if
`AzBigExpFloat.glaisherKinkelinPrecRound` runs out of fuel. -/
def glaisherKinkelinPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.glaisherKinkelinPrecRound p mode) p mode true

/-! ### Rounding, sums and products -/

/-- `x` rounded to precision `p` with `mode` (Malachite's `set_prec_round`); zeros keep their
sign. -/
def setPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.setPrecRound x.big p mode) p mode x.signBit

/-- `x` rounded to an integer with `mode`, at precision `p`, with the comparison and whether `x`
was already an integer (`AzBigExpFloat.roundToIntegerPrecRound`); a zero result has the sign of
`x` (`−0.3` rounds to `−0`). -/
def roundToIntegerPrecRound (x : AzFloat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering × Bool :=
  let r := AzBigExpFloat.roundToIntegerPrecRound x.big p mode
  let f := fitRange (r.1, r.2.1) p mode x.signBit
  (f.1, f.2, r.2.2)

/-- `x` rounded to an integer with `irm`, then to precision `p` with `rm` (Malachite's
`round_to_integer_then_prec_round`); a zero result has the sign of `x`. -/
def roundToIntegerThenPrecRound (x : AzFloat) (irm : RoundingMode) (p : Nat)
    (rm : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.roundToIntegerThenPrecRound x.big irm p rm) p rm x.signBit

/-- The sum of a list, rounded once to precision `p` with `mode` (Malachite's
`sum_prec_round`). -/
def sumPrecRound (xs : List AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sumPrecRound (xs.map (·.big)) p mode) p mode (sumZeroSign xs mode)

/-- The product of a list, rounded once to precision `p` with `mode` (Malachite's
`product_prec_round`). -/
def productPrecRound (xs : List AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.productPrecRound (xs.map (·.big)) p mode) p mode (productZeroSign xs)

/-- The constant `catalanConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.catalanConstantPrecRound` in range; Malachite's `catalans_constant_prec_round` where
it has one). -/
def catalanConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.catalanConstantPrecRound p mode) p mode true

/-- The constant `cbrt2`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.cbrt2PrecRound` in range; Malachite's `cbrt_2_prec_round` where it has one). -/
def cbrt2PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.cbrt2PrecRound p mode) p mode true

/-- The constant `champernowneConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.champernowneConstantPrecRound` in range; Malachite's
`champernowne_constant_prec_round`). -/
def champernowneConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.champernowneConstantPrecRound p mode) p mode true

/-- The constant `champernowneConstantBase` for the base `b`, correctly rounded to precision `p`
with `mode`; `NaN` for `b < 2` (`AzBigExpFloat.champernowneConstantBasePrecRound` in range;
Malachite's `champernowne_constant_base_prec_round`). -/
def champernowneConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.champernowneConstantBasePrecRound b p mode) p mode true

/-- The constant `copelandErdosConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.copelandErdosConstantPrecRound` in range; Malachite's
`copeland_erdos_constant_prec_round`). -/
def copelandErdosConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.copelandErdosConstantPrecRound p mode) p mode true

/-- The constant `copelandErdosConstantBase` for the base `b`, correctly rounded to precision `p`
with `mode`; `NaN` for `b < 2` (`AzBigExpFloat.copelandErdosConstantBasePrecRound` in range;
Malachite's `copeland_erdos_constant_base_prec_round`). -/
def copelandErdosConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.copelandErdosConstantBasePrecRound b p mode) p mode true

/-- The constant `dottie`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.dottiePrecRound` in range; Malachite's `dottie_number_prec_round` where it has
one). -/
def dottiePrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.dottiePrecRound p mode) p mode true

/-- The constant `e`, correctly rounded to precision `p` with `mode` (`AzBigExpFloat.ePrecRound` in
range; Malachite's `e_prec_round` where it has one). -/
def ePrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ePrecRound p mode) p mode true

/-- The constant `gammaOneQuarter`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.gammaOneQuarterPrecRound` in range; Malachite has no
counterpart). -/
def gammaOneQuarterPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gammaOneQuarterPrecRound p mode) p mode true

/-- The constant `gammaOneThird`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.gammaOneThirdPrecRound` in range; Malachite has no
counterpart). -/
def gammaOneThirdPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gammaOneThirdPrecRound p mode) p mode true

/-- The constant `gaussConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.gaussConstantPrecRound` in range; Malachite's `gauss_constant_prec_round` where it
has one). -/
def gaussConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gaussConstantPrecRound p mode) p mode true

/-- The constant `gelfond`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.gelfondPrecRound` in range; Malachite's `gelfonds_constant_prec_round` where it
has one). -/
def gelfondPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gelfondPrecRound p mode) p mode true

/-- The constant `gelfondSchneider`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.gelfondSchneiderPrecRound` in range; Malachite's
`gelfond_schneider_constant_prec_round` where it has one). -/
def gelfondSchneiderPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.gelfondSchneiderPrecRound p mode) p mode true

/-- The constant `lemniscateConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.lemniscateConstantPrecRound` in range; Malachite's `lemniscate_constant_prec_round`
where it has one). -/
def lemniscateConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.lemniscateConstantPrecRound p mode) p mode true

/-- The constant `liouvilleConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.liouvilleConstantPrecRound` in range; Malachite's `liouvilles_constant_prec_round`).
-/
def liouvilleConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.liouvilleConstantPrecRound p mode) p mode true

/-- The constant `liouvilleConstantBase` for the base `b`, correctly rounded to precision `p` with
`mode`; `NaN` for `b < 2` (`AzBigExpFloat.liouvilleConstantBasePrecRound` in range; Malachite's
`liouvilles_constant_base_prec_round`). -/
def liouvilleConstantBasePrecRound (b : UInt64) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.liouvilleConstantBasePrecRound b p mode) p mode true

/-- The constant `ln10`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.ln10PrecRound` in range; Malachite's `ln_10_prec_round` where it has one). -/
def ln10PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ln10PrecRound p mode) p mode true

/-- The constant `ln2`, correctly rounded to precision `p` with `mode` (`AzBigExpFloat.ln2PrecRound`
in range; Malachite's `ln_2_prec_round` where it has one). -/
def ln2PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ln2PrecRound p mode) p mode true

/-- The constant `log10E`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.log10EPrecRound` in range; Malachite's `log_10_e_prec_round` where it has one). -/
def log10EPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log10EPrecRound p mode) p mode true

/-- The constant `log10Two`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.log10TwoPrecRound` in range; Malachite's `log_10_2_prec_round` where it has one).
-/
def log10TwoPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log10TwoPrecRound p mode) p mode true

/-- The constant `log2E`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.log2EPrecRound` in range; Malachite's `log_2_e_prec_round` where it has one). -/
def log2EPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log2EPrecRound p mode) p mode true

/-- The constant `log2Ten`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.log2TenPrecRound` in range; Malachite's `log_2_10_prec_round` where it has one). -/
def log2TenPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.log2TenPrecRound p mode) p mode true

/-- The constant `omegaConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.omegaConstantPrecRound` in range; Malachite has no
counterpart). -/
def omegaConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.omegaConstantPrecRound p mode) p mode true

/-- The constant `oneDivPi`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.oneDivPiPrecRound` in range; Malachite's `one_over_pi_prec_round` where it has one).
-/
def oneDivPiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.oneDivPiPrecRound p mode) p mode true

/-- The constant `oneDivSqrtPi`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.oneDivSqrtPiPrecRound` in range; Malachite's `one_over_sqrt_pi_prec_round` where it
has one). -/
def oneDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.oneDivSqrtPiPrecRound p mode) p mode true

/-- The constant `oneDivSqrtTau`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.oneDivSqrtTauPrecRound` in range; Malachite's `one_over_sqrt_tau_prec_round`
where it has one). -/
def oneDivSqrtTauPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.oneDivSqrtTauPrecRound p mode) p mode true

/-- The constant `phi`, correctly rounded to precision `p` with `mode` (`AzBigExpFloat.phiPrecRound`
in range; Malachite's `phi_prec_round` where it has one). -/
def phiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.phiPrecRound p mode) p mode true

/-- The constant `piDiv2`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piDiv2PrecRound` in range; Malachite's `pi_over_2_prec_round` where it has one). -/
def piDiv2PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piDiv2PrecRound p mode) p mode true

/-- The constant `piDiv3`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piDiv3PrecRound` in range; Malachite's `pi_over_3_prec_round` where it has one). -/
def piDiv3PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piDiv3PrecRound p mode) p mode true

/-- The constant `piDiv4`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piDiv4PrecRound` in range; Malachite's `pi_over_4_prec_round` where it has one). -/
def piDiv4PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piDiv4PrecRound p mode) p mode true

/-- The constant `piDiv6`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piDiv6PrecRound` in range; Malachite's `pi_over_6_prec_round` where it has one). -/
def piDiv6PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piDiv6PrecRound p mode) p mode true

/-- The constant `piDiv8`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piDiv8PrecRound` in range; Malachite's `pi_over_8_prec_round` where it has one). -/
def piDiv8PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piDiv8PrecRound p mode) p mode true

/-- The constant `pi`, correctly rounded to precision `p` with `mode` (`AzBigExpFloat.piPrecRound`
in range; Malachite's `pi_prec_round` where it has one). -/
def piPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piPrecRound p mode) p mode true

/-- The constant `piThreeQuarters`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.piThreeQuartersPrecRound` in range; Malachite has no
counterpart). -/
def piThreeQuartersPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.piThreeQuartersPrecRound p mode) p mode true

/-- The constant `primeConstant`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.primeConstantPrecRound` in range; Malachite's `prime_constant_prec_round` where it
has one). -/
def primeConstantPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.primeConstantPrecRound p mode) p mode true

/-- The constant `prouhetThueMorse`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.prouhetThueMorsePrecRound` in range; Malachite's
`prouhet_thue_morse_constant_prec_round` where it has one). -/
def prouhetThueMorsePrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.prouhetThueMorsePrecRound p mode) p mode true

/-- The constant `ramanujan`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.ramanujanPrecRound` in range; Malachite's `ramanujans_constant_prec_round` where
it has one). -/
def ramanujanPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ramanujanPrecRound p mode) p mode true

/-- The constant `sqrt2Over2`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt2Over2PrecRound` in range; Malachite's `sqrt_2_over_2_prec_round` where it has
one). -/
def sqrt2Over2PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt2Over2PrecRound p mode) p mode true

/-- The constant `sqrt2`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt2PrecRound` in range; Malachite's `sqrt_2_prec_round` where it has one). -/
def sqrt2PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt2PrecRound p mode) p mode true

/-- The constant `sqrt3Over3`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt3Over3PrecRound` in range; Malachite's `sqrt_3_over_3_prec_round` where it has
one). -/
def sqrt3Over3PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt3Over3PrecRound p mode) p mode true

/-- The constant `sqrt3`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt3PrecRound` in range; Malachite's `sqrt_3_prec_round` where it has one). -/
def sqrt3PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt3PrecRound p mode) p mode true

/-- The constant `sqrt5Over5`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt5Over5PrecRound` in range; Malachite's `sqrt_5_over_5_prec_round` where it has
one). -/
def sqrt5Over5PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt5Over5PrecRound p mode) p mode true

/-- The constant `sqrt5`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrt5PrecRound` in range; Malachite's `sqrt_5_prec_round` where it has one). -/
def sqrt5PrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrt5PrecRound p mode) p mode true

/-- The constant `sqrtPi`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.sqrtPiPrecRound` in range; Malachite's `sqrt_pi_prec_round` where it has one). -/
def sqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrtPiPrecRound p mode) p mode true

/-- The constant `tau`, correctly rounded to precision `p` with `mode` (`AzBigExpFloat.tauPrecRound`
in range; Malachite's `tau_prec_round` where it has one). -/
def tauPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.tauPrecRound p mode) p mode true

/-- The constant `twoDivPi`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.twoDivPiPrecRound` in range; Malachite's `two_over_pi_prec_round` where it has one).
-/
def twoDivPiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.twoDivPiPrecRound p mode) p mode true

/-- The constant `twoDivSqrtPi`, correctly rounded to precision `p` with `mode`
(`AzBigExpFloat.twoDivSqrtPiPrecRound` in range; Malachite's `two_over_sqrt_pi_prec_round` where it
has one). -/
def twoDivSqrtPiPrecRound (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.twoDivSqrtPiPrecRound p mode) p mode true

/-- `x + y z`, rounded to precision `p` with `mode` (Malachite's `add_mul_prec_round`). -/
def addMulPrecRound (x y z : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.addMulPrecRound x.big y.big z.big p mode)
      p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.isZero) (y.signBit == z.signBit) mode)

/-- `x + y z`, rounded to precision `p` with `mode` (Malachite's `add_mul_rational_prec_round`). -/
def addMulRatPrecRound (x y : AzFloat) (z : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.addMulRatPrecRound x.big y.big z p mode)
      p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.num == 0) (y.signBit == z.sign) mode)

/-- `x + q`, rounded to precision `p` with `mode` (Malachite's `add_rational_prec_round`). -/
def addRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.addRatPrecRound x.big q p mode)
      p mode (if x.isZero && q.num == 0 then x.signBit else mode != .Floor)

/-- `x / q`, rounded to precision `p` with `mode` (Malachite's `div_rational_prec_round`).
Division by the rational `0` is `NaN` for a `NaN` or zero `x` and otherwise the infinity with the
sign of `x` (`±∞ / 0 = ±∞`, as in MPFR). -/
def divRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if q.num == 0 then
    if x.isNaN || x.isZero then (nan, .eq) else (infinity x.signBit, .eq)
  else fitRange (AzBigExpFloat.divRatPrecRound x.big q p mode) p mode (x.signBit == q.sign)

/-- `x y + z w`, rounded to precision `p` with `mode` (Malachite's
`mul_add_mul_rational_prec_round`). -/
def mulAddMulRatPrecRound (x y z : AzFloat) (w : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.mulAddMulRatPrecRound x.big y.big z.big w p mode)
      p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit)
      (z.isZero || w.num == 0) (z.signBit == w.sign) mode)

/-- `x · q`, rounded to precision `p` with `mode` (Malachite's `mul_rational_prec_round`). -/
def mulRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.mulRatPrecRound x.big q p mode) p mode (x.signBit == q.sign)

/-- `x y − z w`, rounded to precision `p` with `mode` (Malachite's
`mul_sub_mul_rational_prec_round`). -/
def mulSubMulRatPrecRound (x y z : AzFloat) (w : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.mulSubMulRatPrecRound x.big y.big z.big w p mode)
      p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit)
      (z.isZero || w.num == 0) (z.signBit != w.sign) mode)

/-- `q / x`, rounded to precision `p` with `mode` (Malachite's `rational_div_float_prec_round`). -/
def ratDivPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  if x.isZero then
    if q.num == 0 then (nan, .eq) else (infinity (q.sign == x.signBit), .eq)
  else fitRange (AzBigExpFloat.ratDivPrecRound q x.big p mode) p mode (q.sign == x.signBit)

/-- `q^y`, rounded to precision `p` with `mode` (Malachite's `rational_pow_prec_round`). -/
def ratPowPrecRound (q : AzRat) (y : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ratPowLimPrecRound q y.big p mode) p mode true

/-- `q^r`, rounded to precision `p` with `mode` (Malachite's `rational_pow_rational_prec_round`). -/
def ratPowRatPrecRound (q r : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ratPowRatLimPrecRound q r p mode) p mode true

/-- `q − x`, rounded to precision `p` with `mode`. Malachite has no `_prec_round` form of
`q − x`; its `Rational − Float` operator (`Sub<Float> for Rational`) computes `−(x − q)` with
`sub_rational`. -/
def ratSubPrecRound (q : AzRat) (x : AzFloat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.ratSubPrecRound q x.big p mode)
      p mode (if x.isZero && q.num == 0 then !x.signBit else mode != .Floor)

/-- `x − y · trunc(x / y)`, rounded to precision `p` with `mode` (Malachite's `rem_prec_round`). -/
def remPrecRound (x y : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.remPrecRound x.big y.big p mode) p mode x.signBit

/-- `1/√q`, rounded to precision `p` with `mode` (Malachite's
`reciprocal_sqrt_rational_prec_round`). -/
def rsqrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.rsqrtRatPrecRound q p mode) p mode true

/-- `√q`, rounded to precision `p` with `mode` (Malachite's `sqrt_rational_prec_round`). -/
def sqrtRatPrecRound (q : AzRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.sqrtRatPrecRound q p mode) p mode true

/-- `x − y z`, rounded to precision `p` with `mode` (Malachite's `sub_mul_prec_round`). -/
def subMulPrecRound (x y z : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.subMulPrecRound x.big y.big z.big p mode)
      p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.isZero) (y.signBit != z.signBit) mode)

/-- `x − y z`, rounded to precision `p` with `mode` (Malachite's `sub_mul_rational_prec_round`). -/
def subMulRatPrecRound (x y : AzFloat) (z : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.subMulRatPrecRound x.big y.big z p mode)
      p mode (fusedZeroSign x.isZero x.signBit (y.isZero || z.num == 0) (y.signBit != z.sign) mode)

/-- `x − q`, rounded to precision `p` with `mode` (Malachite's `sub_rational_prec_round`). -/
def subRatPrecRound (x : AzFloat) (q : AzRat) (p : Nat) (mode : RoundingMode)
    : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.subRatPrecRound x.big q p mode)
      p mode (if x.isZero && q.num == 0 then x.signBit else mode != .Floor)

/-- `x y + z w`, rounded to precision `p` with `mode` (Malachite's `mul_add_mul_prec_round`). -/
def mulAddMulPrecRound (x y z w : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.mulAddMulPrecRound x.big y.big z.big w.big p mode)
      p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit) (z.isZero || w.isZero)
      (z.signBit == w.signBit) mode)

/-- `x y − z w`, rounded to precision `p` with `mode` (Malachite's `mul_sub_mul_prec_round`). -/
def mulSubMulPrecRound (x y z w : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  fitRange (AzBigExpFloat.mulSubMulPrecRound x.big y.big z.big w.big p mode)
      p mode (fusedZeroSign (x.isZero || y.isZero) (x.signBit == y.signBit) (z.isZero || w.isZero)
      (z.signBit != w.signBit) mode)

end Azurite.AzFloat
