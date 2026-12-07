/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.Basic
public import Azurite.Algorithm.Named

@[expose] public section

/-!
# `AzGaussianInt`: computable Gaussian integers

A Gaussian integer `re + im·i` with `re`, `im` integers, stored as a pair of `AzInt`s. Every
pair is a distinct Gaussian integer, so there is no invariant and equality is componentwise.

The bridge to Mathlib's `GaussianInt` (`ℤ√−1`) is in `AzGaussianInt/Equiv/Basic.lean`.
-/

namespace Azurite

/-- A computable Gaussian integer `re + im·i`. -/
structure AzGaussianInt where
  /-- The real part. -/
  re : AzInt
  /-- The imaginary part. -/
  im : AzInt
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzGaussianInt := ⟨"AzGaussianInt"⟩

namespace AzGaussianInt

@[ext] theorem ext {z w : AzGaussianInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

/-- `0`. -/
instance : OfNat AzGaussianInt 0 := ⟨⟨0, 0⟩⟩

/-- `1`. -/
instance : OfNat AzGaussianInt 1 := ⟨⟨1, 0⟩⟩

instance : Inhabited AzGaussianInt := ⟨0⟩

/-- The imaginary unit `i`. -/
def i : AzGaussianInt := ⟨0, 1⟩

/-- An integer as a Gaussian integer (imaginary part `0`). -/
def ofAzInt (a : AzInt) : AzGaussianInt := ⟨a, 0⟩

end AzGaussianInt

end Azurite
