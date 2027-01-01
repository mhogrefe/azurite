/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Deep/Gauss/Core.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Analysis.Normed.Ring.Lemmas

set_option linter.all false -- as in the upstream build

/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

include hv in
/-- The valuation associated to a nonarchimedean absolute value. -/
def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b

theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))

variable {L : Type*} [Field L]

/-- A nonnegative-real-valued valuation as an absolute value. -/
def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ where
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))

theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)

variable (L) [Algebra A L] [IsFractionRing A L]

/-- Extend a nonarchimedean absolute value to the fraction field. -/
def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)

theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _

@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)

end Fractions

section Polynomial

variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)

theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i

variable (hv : IsNonarchimedean v)

/-- Bundled Gauss norm (nonarchimedean). -/
def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)

theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one

end Polynomial
end Gauss

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

/-- The Gauss absolute value of a rational function. -/
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)

theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _

@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _

@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]

@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

end

variable {Ω : Type*} [NormedField Ω]

/-- Says evaluation at `x` realizes the unit Gauss norm over `ι`. -/
structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

/-- Absolute value induced by a normed-field embedding. -/
def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ where
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  add_le' a b := by simpa using norm_add_le (ι a) (ι b)

@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl

variable [IsUltrametricDist Ω]

theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)

theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this

/-- Rational evaluation at a Gauss variable. -/
def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective

@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _

@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]

@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]

variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']

omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩

theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx

variable [IsUltrametricDist Ω]

theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩

end IsGauss

theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i

theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX

theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X

end OAI.NumberTheory.Transcendence
