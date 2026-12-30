/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Gamma
public import Azurite.AzBigExpFloat.Equiv.GammaExtremumCertificate

@[expose] public section

/-!
## The local extrema of the Gamma function

`gammaExtremumPrecRound n p mode` is `Γ(xₙ)`, the value of `Γ` at the `n`-th real zero `xₙ` of
`ψ = Γ′/Γ` (`AzBigExpFloat/PsiZero.lean`; DLMF §5.4(iii)), rounded to precision `p` in `mode`, with
the comparison against the exact value; `gammaExtremum n p` rounds to nearest.

* `Γ(x₀) = 0.8856…` is the minimum of `Γ` on `(0, ∞)`, at `x₀ = 1.4616…`.
* For `n ≥ 1`, `Γ(xₙ)` is the extremum of `Γ` between the poles `−n` and `−n + 1`: a local
  maximum (negative) for odd `n`, a local minimum (positive) for even `n`.
  `Γ(x₁) = −3.5446…`, `Γ(x₂) = 2.3024…`, `Γ(x₃) = −0.8881…`.

**Method.**  `Γ` at one float `c` near `xₙ`:

* `psiZeroPoint n V` is a float `c` with `|ψ(c)| ≤ 2^(−V)` and `|c − xₙ| ≤ 2^(−V)`, from the
  first of the Ziv levels `V, 2V, 4V, …` that confirms one.  The search has a certificate
  (`searchCertified`, `psiZeroPointAt_exists`), no fuel.
* The derivative of `ln |Γ|` is `ψ`, which is increasing and `0` at `xₙ`, so
  `0 ≤ ln |Γ(c)| − ln |Γ(xₙ)| ≤ |ψ(c)| |c − xₙ| ≤ 2^(−2V)` (`gamma_near_psiZeroAt`,
  `Theory/Transcendental/PsiZero.lean`).  So the zero is needed to half the working precision
  only.
* `gammaExtremumCore`: `Γ(c)` by `gammaPrecRound`, which is correctly rounded at every float,
  and a relative margin of `2^(−w)` on both sides.
* Ziv's loop with fuel on `gammaApproxOf`: nothing is known about the arithmetic nature of
  the extrema.

**Contract** (`Equiv/GammaExtremum.lean`): `gammaExtremumPrecRoundFuel_zivSpec` — sound at
every fuel, complete in the limit of the fuel wherever the value is no rounding boundary.
-/

namespace Azurite.AzBigExpFloat

/-- A float `c` with `|ψ(c)| ≤ 2^(−V)` and `|c − xₙ| ≤ 2^(−V)`: the point of `psiZeroPointAt` at
the first of the levels `max 40 V · 2^f` that gives one. -/
def psiZeroPoint (n V : Nat) : AzBigExpFloat :=
  searchCertified (psiZeroPointAt n V) (max 40 V)
    (psiZeroPointAt_exists n V _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 40 V)))

/-- `(neg, b)`: the sign of `Γ(xₙ)` and a positive enclosure `b` of `|Γ(xₙ)|` at Ziv level
`w`: `y (1 ± 2^(−w))` with `y` the rounding of `|Γ(c)|` at a float `c` within about `2^(−w/2)`
of `xₙ`. -/
def gammaExtremumCore (n w : Nat) : Bool × Encl :=
  let y := (gammaPrecRound (psiZeroPoint n ((w + 3) / 2)) (w + 3) .Floor).1
  let a := y.abs
  let d := a <<< AzInt.ofInt (-(w : Int))
  (lt y zero, ((subPrecRound a d (w + 4) .Floor).1, (addPrecRound a d (w + 4) .Ceiling).1))

/-- The bracket of `Γ(xₙ)` as a pair of `Roundable`s. -/
def gammaExtremumApprox (n w : Nat) : Roundable × Roundable :=
  gammaApproxOf (some (gammaExtremumCore n w)) w

/-- `Γ(xₙ)` rounded to precision `p` with `mode`, and the comparison with the exact value
(`(nan, .eq)` for `p = 0`, or if the fuel runs out), with the fuel of the Ziv loop
explicit. -/
def gammaExtremumPrecRoundFuel (fuel n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (nan, .eq)
  else zivLoop (gammaExtremumApprox n) p mode fuel (max 64 (p + 32))

/-- `Γ(xₙ)` rounded to precision `p` with `mode`, and the comparison with the exact value:
`gammaExtremumPrecRoundFuel` at the fuel `gammaFuel p`. -/
def gammaExtremumPrecRound (n p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  gammaExtremumPrecRoundFuel (gammaFuel p) n p mode

/-- `Γ(xₙ)`, the `n`-th local extremum of `Γ`, rounded to nearest at precision `p`. -/
def gammaExtremum (n p : Nat) : AzBigExpFloat := (gammaExtremumPrecRound n p .Nearest).1

end Azurite.AzBigExpFloat
