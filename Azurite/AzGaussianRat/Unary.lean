/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Construct
public import Azurite.AzGaussianInt.Unary
public import Azurite.AzRat.Construct

@[expose] public section

/-!
# Negation, conjugation and the squared absolute value of Gaussian rationals

For `z = (a + bi)/d`:

* `neg z = (−a − bi)/d` (the `Neg` instance) and `conj z = (a − bi)/d`: the numerator changes
  sign in place, and no reduction is needed since `|a|`, `|b|` and `d` are unchanged;
* `absSquared z = |z|² = (a² + b²)/d²`, a reduced `AzRat` (the `AbsSquared AzGaussianRat AzRat`
  instance): the two squarings of `AzGaussianInt.absSquared` and one of `d`, then one gcd, since
  `a² + b²` and `d²` can have a common factor (`|(1 + i)/2|² = 2/4 = 1/2`).

Their specifications against Mathlib's `ℚ(i)` are in `AzGaussianRat/Equiv/Unary.lean`.
-/

namespace Azurite.AzGaussianRat

theorem abs_neg_azInt (r : AzInt) : (-r).abs = r.abs := abs_mkNorm _ _

/-- Negation: `−((a + bi)/d) = (−a − bi)/d`. -/
def neg (z : AzGaussianRat) : AzGaussianRat :=
  ⟨-z.num, z.den, z.den_nz, by
    show AzNat.coprime (AzNat.gcd (-z.num.re).abs (-z.num.im).abs) z.den = true
    rw [abs_neg_azInt, abs_neg_azInt]
    exact z.reduced⟩

instance : Neg AzGaussianRat := ⟨neg⟩

@[simp] theorem neg_num (z : AzGaussianRat) : (-z).num = -z.num := rfl

@[simp] theorem neg_den (z : AzGaussianRat) : (-z).den = z.den := rfl

/-- The complex conjugate: `conj ((a + bi)/d) = (a − bi)/d`. -/
def conj (z : AzGaussianRat) : AzGaussianRat :=
  ⟨z.num.conj, z.den, z.den_nz, by
    show AzNat.coprime (AzNat.gcd z.num.re.abs (-z.num.im).abs) z.den = true
    rw [abs_neg_azInt]
    exact z.reduced⟩

@[simp] theorem conj_num (z : AzGaussianRat) : z.conj.num = z.num.conj := rfl

@[simp] theorem conj_den (z : AzGaussianRat) : z.conj.den = z.den := rfl

/-- The squared absolute value `|(a + bi)/d|² = (a² + b²)/d²`, reduced. -/
def absSquared (z : AzGaussianRat) : AzRat :=
  AzRat.ofAzNats (AbsSquared.absSquared z.num) (AbsSquared.absSquared z.den)

instance : AbsSquared AzGaussianRat AzRat := ⟨absSquared⟩

end Azurite.AzGaussianRat
