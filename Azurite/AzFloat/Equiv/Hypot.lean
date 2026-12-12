/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Hypot
public import Azurite.AzFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.Hypot
public import Azurite.AzBigExpFloat.Equiv.HypotRat

@[expose] public section

/-!
# Correctness of the `AzFloat` hypotenuse

`hypotPrecRound_eq`: the lift of `Spec.hypot`, fitted into the exponent range; likewise
`hypotRatPrecRound_eq`, `hypotFloatRatPrecRound_eq`, `hypotRatFloatPrecRound_eq`.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

theorem hypotPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotPrecRound x y p mode
      = fitRange (liftVal₂ Spec.hypot x.big y.big p mode) p mode true := by
  rw [hypotPrecRound, hypotPrecRound_eq_liftVal₂]

theorem hypotRatPrecRound_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypotRatPrecRound a b p mode
      = fitRange (roundVal p mode
          (Spec.hypot ((AzRat.toRat a : ℝ) : EReal) ((AzRat.toRat b : ℝ) : EReal))) p mode
          true := by
  rw [hypotRatPrecRound, AzBigExpFloat.hypotRatPrecRound_eq]

theorem hypotFloatRatPrecRound_eq (x : AzFloat) (q : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    hypotFloatRatPrecRound x q p mode
      = fitRange (liftVal (fun v => Spec.hypot v ((AzRat.toRat q : ℝ) : EReal)) x.big p mode) p
          mode true := by
  rw [hypotFloatRatPrecRound, AzBigExpFloat.hypotFloatRatPrecRound_eq]

theorem hypotRatFloatPrecRound_eq (q : AzRat) (x : AzFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    hypotRatFloatPrecRound q x p mode
      = fitRange (liftVal (fun v => Spec.hypot ((AzRat.toRat q : ℝ) : EReal) v) x.big p mode) p
          mode true := by
  rw [hypotRatFloatPrecRound, AzBigExpFloat.hypotRatFloatPrecRound_eq]

end Azurite.AzFloat
