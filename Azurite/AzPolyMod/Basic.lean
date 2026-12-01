/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzPolynomial.DivModByMonic
public import Azurite.AzPolynomial.FastMul
public import Azurite.AzPolynomial.Equiv.ModByMonicInv
public import Azurite.AzPolynomial.Monomial
public import Azurite.AzPolynomial.ToString
public import Azurite.Algorithm.SlidingWindowPow
public import Azurite.Algorithm.SlidingWindowPowAzNat
public import Azurite.AzZMod.Instances
public import Azurite.AzMvPolynomial.ParsableCoeff.AzZMod
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
public import Azurite.Algorithm.Named

@[expose] public section

/-!
# `AzPolyMod f` — the quotient ring `R[x] / (f)` for a monic `f`

`AzPolyMod f` is the computational analogue of [`AzZMod`](../AzZMod/Basic.lean)
(= `ℤ / m`), with the modulus a **monic** polynomial `f : AzPolynomial R` in place
of an `AzNat`.  An element is a polynomial `val` reduced modulo `f`, i.e. of
degree strictly below `deg f`.

The reduction primitive is
[`modByMonic`](../AzPolynomial/DivModByMonic.lean), the field-free division-by-a-
monic-polynomial algorithm (the polynomial `AzNat.mod`).  Because that primitive
always returns a remainder of size below `f` (for any nonzero `f`), the reduced
invariant `isReduced` is establishable without a monic hypothesis — exactly as
`AzZMod`'s `isLt` uses `Nat.mod_lt` — so the operations are total in `f` and are
correct when `f` is monic.

## Phase status

This is **Phase 1**: the type, the reduction constructor `ofPoly`, and the ring
*operations* (`Zero`/`One`/`Neg`/`Add`/`Sub`/`Mul`/`Pow`) as **data only**, with
`#guard` tests over `AzInt` and `AzZMod`.  The `CommRing` **laws** and the ring
isomorphism `AzPolyMod f ≃+* AdjoinRoot f` (`Polynomial R ⧸ span {f}`), which need
the monic hypothesis, are deferred to Phase 2, mirroring how `AzZMod` was built.
-/

namespace Azurite

variable {R : Type _} [CommRing R] [DecidableEq R]

/-- An element of `R[x] / (f)`: a representative polynomial `val` reduced modulo
the (intended monic) polynomial `f`.

`isReduced` records that `val` has size — hence degree — below `f`, except in the
degenerate `f = 0` case (where no nonzero degree bound exists); the disjunct keeps
the type total in `f` while pinning the canonical reduced representative for every
nonzero `f`. -/
structure AzPolyMod (f : AzPolynomial R) where
  /-- The reduced representative polynomial. -/
  val : AzPolynomial R
  /-- Canonicity: `val` is reduced modulo `f` (degree below `deg f`), or `f = 0`. -/
  isReduced : val.coeffs.size < f.coeffs.size ∨ f.coeffs.size = 0
deriving DecidableEq

/-- Malachite's `Named`. -/
instance (f : AzPolynomial R) : Named (AzPolyMod f) := ⟨"AzPolyMod"⟩

namespace AzPolyMod

variable {f : AzPolynomial R}

omit [DecidableEq R] in
@[ext] theorem ext {a b : AzPolyMod f} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

open Azurite.AzPolynomial in
/-- The canonical `isReduced` witness for the reduction `modByMonic p f`, for any
`f` (monic or not). -/
theorem modByMonic_isReduced (p : AzPolynomial R) :
    (AzPolynomial.modByMonic p f).coeffs.size < f.coeffs.size ∨ f.coeffs.size = 0 := by
  by_cases hf : f.coeffs.size = 0
  · exact Or.inr hf
  · exact Or.inl (AzPolynomial.modByMonic_coeffs_size_lt p f (Nat.pos_of_ne_zero hf))

omit [DecidableEq R] in
/-- `0` (as a reduced polynomial) is reduced modulo any `f`. -/
theorem zero_isReduced :
    (0 : AzPolynomial R).coeffs.size < f.coeffs.size ∨ f.coeffs.size = 0 := by
  by_cases hf : f.coeffs.size = 0
  · exact Or.inr hf
  · exact Or.inl (by rw [AzPolynomial.coeffs_zero, Array.size_empty]; exact Nat.pos_of_ne_zero hf)

/-- Reduce an arbitrary polynomial `p` into `R[x] / (f)` (the class of `p`). -/
def ofPoly (p : AzPolynomial R) : AzPolyMod f :=
  ⟨AzPolynomial.modByMonic p f, modByMonic_isReduced p⟩

/-- The representative polynomial of a class. -/
def toPoly (a : AzPolyMod f) : AzPolynomial R := a.val

/-- The image of a coefficient `c : R` in `R[x] / (f)` (the class of the constant
polynomial `C c`). -/
def ofCoeff (c : R) : AzPolyMod f := ofPoly (AzPolynomial.C c)

instance : Zero (AzPolyMod f) := ⟨⟨0, zero_isReduced⟩⟩
instance : One (AzPolyMod f) := ⟨ofPoly 1⟩
instance : Inhabited (AzPolyMod f) := ⟨0⟩

/-- **Negation** in `R[x] / (f)`: negate the representative (degree unchanged, so
still reduced — routed through `ofPoly`, which short-circuits for an already
reduced input). -/
def neg (a : AzPolyMod f) : AzPolyMod f := ofPoly (-a.val)

instance : Neg (AzPolyMod f) := ⟨neg⟩

/-- **Addition** in `R[x] / (f)`: add representatives (degrees do not grow). -/
def add (a b : AzPolyMod f) : AzPolyMod f := ofPoly (a.val + b.val)

instance : Add (AzPolyMod f) := ⟨add⟩

/-- **Subtraction** in `R[x] / (f)`. -/
def sub (a b : AzPolyMod f) : AzPolyMod f := ofPoly (a.val - b.val)

instance : Sub (AzPolyMod f) := ⟨sub⟩

/-- **Multiplication** in `R[x] / (f)`: multiply representatives, then reduce the
(possibly higher-degree) product back modulo `f`. -/
def mul [AzPolynomial.AzPolynomialMulConfig R] (a b : AzPolyMod f) : AzPolyMod f :=
  ofPoly (a.val * b.val)

instance [AzPolynomial.AzPolynomialMulConfig R] : Mul (AzPolyMod f) := ⟨mul⟩

/-- **Exponentiation** in `R[x] / (f)` via sliding-window exponentiation over the
quotient-ring operations, so `a ^ n` costs `O(log n)` reduced multiplications. -/
def pow [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : ℕ) : AzPolyMod f :=
  Azurite.slidingWindowPow a n

/-- **Exponentiation with an `AzNat` exponent** in `R[x] / (f)`.  The exponent is read at the
limb level (never through `AzNat.toNat`), so huge exponents like `p^k` (used in factorization)
stay limb-level.  Coexists with the `ℕ`-exponent `pow`; the `Monoid`/`CommRing` `npow` remains
`ℕ`-indexed. -/
def powAzNat [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : AzNat) : AzPolyMod f :=
  Azurite.slidingWindowPowAzNat a n

/-! ### Powers with the reduction by a precomputed inverse

A power does many multiplications modulo the same `f`.  For monic `f` the inverse of the
reversed `f` is computed once (`AzPolynomial.invRev`), and each product is then reduced by two
polynomial products (`AzPolynomial.modByMonicInv`) instead of the quadratic division.  The
fast powers are equal to `pow` and `powAzNat` for every `f`, and the compiler uses them in
their place (`@[csimp]`). -/

/-- The product of two classes, reduced with the inverse `g` of the reversed `f`. -/
def mulInv [AzPolynomial.AzPolynomialMulConfig R] (g : AzPolynomial R) (a b : AzPolyMod f) :
    AzPolyMod f :=
  let r := AzPolynomial.modByMonicInv f g (a.val * b.val)
  if h : r.coeffs.size < f.coeffs.size ∨ f.coeffs.size = 0 then ⟨r, h⟩ else ofPoly r

theorem mulInv_invRev [AzPolynomial.AzPolynomialMulConfig R] (hmon : f.leadingCoeff = 1)
    (a b : AzPolyMod f) : mulInv (AzPolynomial.invRev f) a b = a * b := by
  unfold mulInv
  simp only [AzPolynomial.modByMonicInv_eq f _ hmon]
  rw [dite_eq_left_of_eq_true (eq_true (modByMonic_isReduced _))]
  rfl

/-- Powers reduce by the precomputed inverse: `f` is monic and has at least as many
coefficients as the multiplication config of `R` asks for (`invThreshold`; never for a
quadratic product). -/
def useInv [AzPolynomial.AzPolynomialMulConfig R] (f : AzPolynomial R) : Bool :=
  decide (f.leadingCoeff = 1) &&
    (AzPolynomial.AzPolynomialMulConfig.invThreshold (R := R)).any fun t =>
      decide (t ≤ f.coeffs.size)

theorem leadingCoeff_of_useInv [AzPolynomial.AzPolynomialMulConfig R] {f : AzPolynomial R}
    (h : useInv f = true) : f.leadingCoeff = 1 := by
  unfold useInv at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- `powAzNat` with the reduction by the precomputed inverse when `useInv f`. -/
def powAzNatFast [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : AzNat) :
    AzPolyMod f :=
  if useInv f then
    let g := AzPolynomial.invRev f
    letI : Mul (AzPolyMod f) := ⟨mulInv g⟩
    Azurite.slidingWindowPowAzNat a n
  else Azurite.slidingWindowPowAzNat a n

theorem powAzNatFast_eq [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : AzNat) :
    powAzNatFast a n = powAzNat a n := by
  unfold powAzNatFast powAzNat
  split
  · next h =>
    have hm : (⟨mulInv (AzPolynomial.invRev f)⟩ : Mul (AzPolyMod f)) = ⟨mul⟩ := by
      congr 1
      funext a b
      exact mulInv_invRev (leadingCoeff_of_useInv h) a b
    dsimp only
    rw [hm]
  · rfl

@[csimp] theorem powAzNat_eq_powAzNatFast : @powAzNat = @powAzNatFast := by
  funext R _ _ f _ a n
  exact (powAzNatFast_eq a n).symm

/-- `pow` with the reduction by the precomputed inverse. -/
def powFast [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : ℕ) : AzPolyMod f :=
  if useInv f then
    let g := AzPolynomial.invRev f
    letI : Mul (AzPolyMod f) := ⟨mulInv g⟩
    Azurite.slidingWindowPow a n
  else Azurite.slidingWindowPow a n

theorem powFast_eq [AzPolynomial.AzPolynomialMulConfig R] (a : AzPolyMod f) (n : ℕ) :
    powFast a n = pow a n := by
  unfold powFast pow
  split
  · next h =>
    have hm : (⟨mulInv (AzPolynomial.invRev f)⟩ : Mul (AzPolyMod f)) = ⟨mul⟩ := by
      congr 1
      funext a b
      exact mulInv_invRev (leadingCoeff_of_useInv h) a b
    dsimp only
    rw [hm]
  · rfl

@[csimp] theorem pow_eq_powFast : @pow = @powFast := by
  funext R _ _ f _ a n
  exact (powFast_eq a n).symm

-- The `Pow` instances come after the `@[csimp]` theorems, so that they compile to the fast
-- powers.
instance [AzPolynomial.AzPolynomialMulConfig R] : Pow (AzPolyMod f) ℕ := ⟨pow⟩

instance [AzPolynomial.AzPolynomialMulConfig R] : Pow (AzPolyMod f) AzNat := ⟨powAzNat⟩

/-- Polynomials over `R[x] / (f)` (towers): the schoolbook product. -/
instance [Semiring (AzPolyMod f)] : AzPolynomial.AzPolynomialMulConfig (AzPolyMod f) := .basecase

/-- Render the reduced representative of a class as a string (for tests). -/
def render {R : Type _} [CommRing R] [DecidableEq R] [NeZero (1 : R)]
    [ParsableCoeff R] {f : AzPolynomial R} (a : AzPolyMod f) : String :=
  AzPolynomial.toChars a.val

end AzPolyMod

end Azurite
