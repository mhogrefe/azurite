/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.AgmWidth
public import Azurite.AzBigExpFloat.Equiv.Ln2Bracket
public import Azurite.Theory.Schneider.Theorem

@[expose] public section

/-!
# The Ziv certificates of the arithmetic–geometric mean

The values of floats and of `AzRat`s are rational, and the AGM of two distinct positive
rationals is irrational (`Azurite.Schneider.irrational_AGM`), so it is no rounding boundary; the
brackets converge (`Equiv/AgmWidth.lean`).  Hence the Ziv loops of `agm`, `agmRat` and
`agmFloatRat` terminate (`agmApprox_cert`, `agmRatApprox_cert`, `agmFloatRatApprox_cert`).  The
certificates take the negated branch conditions of the three functions as hypotheses; these give
finite, positive, distinct values (`agm_vals`, `agmRat_vals`, `agmFloatRat_vals`).
-/

namespace Azurite.AzBigExpFloat

open Azurite.BZ

/-- **The AGM of the values of two distinct positive floats or rationals is irrational.** -/
theorem irrational_AGM_of_isDyadic {a b : ℝ} (hda : ∃ q : ℚ, a = q) (hdb : ∃ q : ℚ, b = q)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : Irrational (AGM a b) := by
  obtain ⟨qa, rfl⟩ := hda
  obtain ⟨qb, rfl⟩ := hdb
  exact Schneider.irrational_AGM (by exact_mod_cast ha) (by exact_mod_cast hb)
    (fun h => hab (by rw [h]))

/-! ### Floats -/

/-- Past the special cases: finite, positive, distinct values. -/
theorem agm_vals {x y : AzBigExpFloat} (h1 : ¬ (x.isNaN || y.isNaN) = true)
    (h2 : ¬ (x.isNegative || y.isNegative) = true) (h3 : ¬ (x.isZero || y.isZero) = true)
    (h4 : ¬ (x.isInfinite || y.isInfinite) = true) (h5 : ¬ eqIEEE x y = true) :
    ∃ a b : ℝ, x.toVal = some (a : EReal) ∧ y.toVal = some (b : EReal) ∧ 0 < a ∧ 0 < b ∧
      a ≠ b := by
  cases x with
  | nan => simp [isNaN] at h1
  | infinity s => simp [isInfinite] at h4
  | zero => simp [isZero] at h3
  | finite s e q m hv =>
    cases y with
    | nan => simp [isNaN] at h1
    | infinity t => simp [isInfinite] at h4
    | zero => simp [isZero] at h3
    | finite t e' q' m' hv' =>
      cases s with
      | false => simp [isNegative] at h2
      | true =>
        cases t with
        | false => simp [isNegative] at h2
        | true =>
          refine ⟨finiteVal true e m, finiteVal true e' m', rfl, rfl, finiteVal_true_pos e hv,
            finiteVal_true_pos e' hv', fun hab => h5 ?_⟩
          exact (eqIEEE_iff _ _).mpr ⟨_, rfl, by rw [toVal_finite, hab]⟩

/-- **The Ziv certificate of `AGM(x, y)`.** -/
theorem agmApprox_cert {x y : AzBigExpFloat} (h1 : ¬ (x.isNaN || y.isNaN) = true)
    (h2 : ¬ (x.isNegative || y.isNegative) = true) (h3 : ¬ (x.isZero || y.isZero) = true)
    (h4 : ¬ (x.isInfinite || y.isInfinite) = true) (h5 : ¬ eqIEEE x y = true) (p : ℕ)
    [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (agmApprox x y (w₀ * 2 ^ f)).1 (agmApprox x y (w₀ * 2 ^ f)).2 p
      mode).isSome = true := by
  obtain ⟨a, b, hx, hy, ha, hb, hab⟩ := agm_vals h1 h2 h3 h4 h5
  have hirr := irrational_AGM_of_isDyadic (exists_rat_of_toVal hx) (exists_rat_of_toVal hy)
    ha hb hab
  exact (agmApprox_bracketConv hx hy ha hb).exists_isSome hirr.ne_zero p
    (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

/-! ### Rationals -/

theorem agmRat_vals {q₁ q₂ : AzRat} (h1 : ¬ (q₁ < 0 ∨ q₂ < 0)) (h2 : ¬ (q₁ = 0 ∨ q₂ = 0))
    (h3 : ¬ q₁ = q₂) :
    0 < (AzRat.toRat q₁ : ℝ) ∧ 0 < (AzRat.toRat q₂ : ℝ) ∧
      (AzRat.toRat q₁ : ℝ) ≠ AzRat.toRat q₂ := by
  obtain ⟨hq₁, hq₂⟩ := not_or.mp h1
  obtain ⟨hz₁, hz₂⟩ := not_or.mp h2
  rw [azRat_lt_zero_iff, not_lt] at hq₁ hq₂
  have hz₁' : (AzRat.toRat q₁ : ℝ) ≠ 0 := fun h => hz₁ ((azRat_eq_zero_iff q₁).mpr h)
  have hz₂' : (AzRat.toRat q₂ : ℝ) ≠ 0 := fun h => hz₂ ((azRat_eq_zero_iff q₂).mpr h)
  exact ⟨lt_of_le_of_ne hq₁ (Ne.symm hz₁'), lt_of_le_of_ne hq₂ (Ne.symm hz₂'),
    fun h => h3 ((azRat_toRat_eq_iff q₁ q₂).mpr h)⟩

/-- **The Ziv certificate of `AGM(q₁, q₂)`.** -/
theorem agmRatApprox_cert {q₁ q₂ : AzRat} (h1 : ¬ (q₁ < 0 ∨ q₂ < 0))
    (h2 : ¬ (q₁ = 0 ∨ q₂ = 0)) (h3 : ¬ q₁ = q₂) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (agmRatApprox q₁ q₂ (w₀ * 2 ^ f)).1
      (agmRatApprox q₁ q₂ (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨ha, hb, hab⟩ := agmRat_vals h1 h2 h3
  have hirr := irrational_AGM_of_isDyadic ⟨_, rfl⟩ ⟨_, rfl⟩ ha hb hab
  exact (agmRatApprox_bracketConv ha hb).exists_isSome hirr.ne_zero p
    (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

/-! ### A float and a rational -/

theorem agmFloatRat_vals {x : AzBigExpFloat} {q : AzRat} (h1 : ¬ x.isNaN = true)
    (h2 : ¬ (x.isNegative = true ∨ q < 0)) (h3 : ¬ q = 0) (h4 : ¬ x.isZero = true)
    (h5 : ¬ x.isInfinite = true) (h6 : ¬ (subRatPrecRound x q 1 .Floor).1.isZero = true) :
    ∃ a : ℝ, x.toVal = some (a : EReal) ∧ 0 < a ∧ 0 < (AzRat.toRat q : ℝ) ∧
      a ≠ AzRat.toRat q := by
  obtain ⟨h2, hq⟩ := not_or.mp h2
  rw [azRat_lt_zero_iff, not_lt] at hq
  have hz' : (AzRat.toRat q : ℝ) ≠ 0 := fun h => h3 ((azRat_eq_zero_iff q).mpr h)
  have hb : 0 < (AzRat.toRat q : ℝ) := lt_of_le_of_ne hq (Ne.symm hz')
  cases x with
  | nan => simp [isNaN] at h1
  | infinity s => simp [isInfinite] at h5
  | zero => simp [isZero] at h4
  | finite s e q' m hv =>
    cases s with
    | false => simp [isNegative] at h2
    | true =>
      have hx : (finite true e q' m hv).toVal = some ((finiteVal true e m : ℝ) : EReal) := rfl
      exact ⟨finiteVal true e m, hx, finiteVal_true_pos e hv, hb,
        fun hab => h6 ((subRat_isZero_iff hx q).mpr hab)⟩

/-- **The Ziv certificate of `AGM(x, q)`.** -/
theorem agmFloatRatApprox_cert {x : AzBigExpFloat} {q : AzRat} (h1 : ¬ x.isNaN = true)
    (h2 : ¬ (x.isNegative = true ∨ q < 0)) (h3 : ¬ q = 0) (h4 : ¬ x.isZero = true)
    (h5 : ¬ x.isInfinite = true) (h6 : ¬ (subRatPrecRound x q 1 .Floor).1.isZero = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (agmFloatRatApprox x q (w₀ * 2 ^ f)).1
      (agmFloatRatApprox x q (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  obtain ⟨a, hx, ha, hb, hab⟩ := agmFloatRat_vals h1 h2 h3 h4 h5 h6
  have hirr := irrational_AGM_of_isDyadic (exists_rat_of_toVal hx) ⟨_, rfl⟩ ha hb hab
  exact (agmFloatRatApprox_bracketConv hx ha hb).exists_isSome hirr.ne_zero p
    (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

end Azurite.AzBigExpFloat
