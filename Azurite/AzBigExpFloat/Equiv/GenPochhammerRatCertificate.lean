/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammerRatBracket
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerCertificate
public import Azurite.AzBigExpFloat.Equiv.PochhammerRatCertificate

@[expose] public section

/-!
# The brackets and the Ziv certificate of the generalized Pochhammer symbol of two rationals

* `recipPochRat_coreConv`: the bracket of `1/((x − n)ₙ)` converges (the reciprocal of
  `pochCoreOf_coreConv`); `not_isDyadic_recipPochRat`: the value is not dyadic if the denominator of
  `x` is not a power of two and `n ≥ 4`.
* `genPochRatApprox_cert`: where `y` is not an integer but `x` or `x + y` is a positive one
  (`genPochRatKnown`), some level of the bracket of `Γ(x + y)/Γ(x)` is accepted by
  `roundingPossible`; the value is irrational (`irrational_gamma_quot`).

This file does not import the function it certifies: `AzBigExpFloat/GenPochhammerRat.lean` imports
it.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-- **`genPochRatPole` decides whether `(x − n) ⋯ (x − 1)` vanishes.** -/
theorem genPochRatPole_iff (x : AzRat) (n : ℕ) :
    genPochRatPole x n = true ↔
      ∏ j ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) - n + j) = 0 := by
  unfold genPochRatPole
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, AzNat.compare_eq_compare_toNat,
    AzNat.toNat_ofNat, prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨hd, hs⟩, hnum⟩, hle⟩
    have hval := toRat_eq_of_int_den_one x hs hd
    have hkn : x.num.toNat ≤ n := by
      by_contra hgt
      exact hle (Nat.compare_eq_gt.mpr (by omega))
    by_cases h0 : x.num.toNat = 0
    · exfalso
      exact hnum (AzNat.toNat_injective (by rw [h0, AzNat.toNat_zero]))
    · refine ⟨n - x.num.toNat, mem_range.mpr (by omega), ?_⟩
      rw [hval, Nat.cast_sub hkn]
      ring
  · rintro ⟨j, hj, h0⟩
    have hjn : j < n := mem_range.mp hj
    have hxv : ((AzRat.toRat x : ℚ) : ℝ) = ((n - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjn.le]; linarith
    have hpos : (0 : ℝ) < ((AzRat.toRat x : ℚ) : ℝ) := by
      rw [hxv]; exact_mod_cast Nat.sub_pos_of_lt hjn
    have hd : x.den = 1 := by
      by_contra hd
      exact not_exists_int_of_den_ne_one x hd ⟨((n - j : ℕ) : ℤ), by rw [hxv]; push_cast; rfl⟩
    have hnum : x.num ≠ 0 := fun h => by
      rw [coe_toRat_eq_zero_of_num_eq_zero x h] at hpos
      exact lt_irrefl _ hpos
    have hs : x.sign = true := (toRat_sign_iff x hnum).mpr (by exact_mod_cast hpos)
    refine ⟨⟨⟨hd, hs⟩, hnum⟩, ?_⟩
    have hval := toRat_eq_of_int_den_one x hs hd
    have : x.num.toNat = n - j := by
      have : ((x.num.toNat : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) := by rw [← hval, hxv]
      exact_mod_cast this
    intro hgt
    have := Nat.compare_eq_gt.mp hgt
    omega

/-- The value of `x − n`. -/
theorem coe_toRat_sub_natCast (x : AzRat) (n : ℕ) :
    ((AzRat.toRat (x - (n : AzRat)) : ℚ) : ℝ) = ((AzRat.toRat x : ℚ) : ℝ) - n := by
  rw [AzRat.toRat_sub, AzRat.toRat_natCast, Rat.cast_sub, Rat.cast_natCast]

/-- **The core of `1/((x − n)ₙ)` converges** off the poles. -/
theorem recipPochRat_coreConv (x : AzRat) {n : ℕ}
    (hne : ∏ j ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) - n + j) ≠ 0) (bits : ℕ) :
    CoreConv (recipPochCoreOf (lnGammaRatEncl (x - (n : AzRat)))
      (pochRatSplit (x - (n : AzRat)) n) n bits)
      (∏ j ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) - n + j))⁻¹ := by
  have hsv := coe_toRat_sub_natCast x n
  have hz : pochRatHasZero (x - (n : AzRat)) n = false := by
    rcases Bool.eq_false_or_eq_true (pochRatHasZero (x - (n : AzRat)) n) with h | h
    · have := pochRatHasZero_spec h
      rw [hsv] at this
      exact absurd this hne
    · exact h
  obtain ⟨h1, h2⟩ := pochRatSplit_facts (x - (n : AzRat)) hz
  have hconv := (pochCoreOf_coreConv
    (fun V _ => lnGammaRatEncl_level (x - (n : AzRat)) V) (pochRatSplit_le _ n) h1 h2
    bits).recip
  rw [hsv] at hconv
  exact hconv

/-- **`1/((x − n)ₙ)` is not dyadic** where the denominator of `x` is not a power of two and `n ≥ 4`.
(For `n = 3` it can be: `1/((−2/3)(1/3)(4/3)) = −27/8`.) -/
theorem not_isDyadic_recipPochRat {x : AzRat} {n : ℕ} (hs : pochRatSpecial x = true)
    (hn : 4 ≤ n) :
    ¬ IsDyadic (∏ j ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) - n + j))⁻¹ := by
  have hd : ¬ ∃ k : ℕ, (AzRat.toRat x - (n : ℚ)).den = 2 ^ k := by
    have : AzRat.toRat x - (n : ℚ) = AzRat.toRat x + ((-(n : ℤ) : ℤ) : ℚ) := by
      push_cast
      ring
    rw [this, Rat.add_intCast_den]
    exact pochRatSpecial_spec hs
  have := not_isDyadic_inv_prod_rat (AzRat.toRat x - (n : ℚ)) hd hn
  rwa [show ((AzRat.toRat x - (n : ℚ) : ℚ) : ℝ) = ((AzRat.toRat x : ℚ) : ℝ) - n by
    push_cast; rfl] at this

/-! ### A `y` that is not an integer -/

theorem isNonposIntRat_iff (x : AzRat) : isNonposIntRat x = true ↔
    ((AzRat.toRat x : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k := by
  rw [← nonpos_int_iff x]
  unfold isNonposIntRat
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true']

/-- A rational with the denominator `1` is an integer, and conversely. -/
theorem den_one_iff (x : AzRat) : x.den = 1 ↔ ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k := by
  constructor
  · intro h; exact ⟨_, coe_toRat_eq_mkNorm_of_den_one x h⟩
  · intro h; by_contra hd; exact not_exists_int_of_den_ne_one x hd h

theorem coe_toRat_add (x y : AzRat) : ((AzRat.toRat (x + y) : ℚ) : ℝ)
    = ((AzRat.toRat x : ℚ) : ℝ) + ((AzRat.toRat y : ℚ) : ℝ) := by
  rw [AzRat.toRat_add]; push_cast; rfl

/-- **`genPochRatKnown`** in terms of the values. -/
theorem genPochRatKnown_iff (x y : AzRat) : genPochRatKnown x y (x + y) = true ↔
    (¬ ∃ k : ℤ, ((AzRat.toRat y : ℚ) : ℝ) = k) ∧
      ¬ (((AzRat.toRat x : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k) ∧
      ¬ (((AzRat.toRat (x + y) : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat (x + y) : ℚ) : ℝ) = k) ∧
      ((∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k) ∨
        ∃ k : ℤ, ((AzRat.toRat (x + y) : ℚ) : ℝ) = k) := by
  rw [← isNonposIntRat_iff, ← isNonposIntRat_iff, ← den_one_iff, ← den_one_iff, ← den_one_iff]
  unfold genPochRatKnown
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true',
    ← Bool.not_eq_true, ← Bool.not_eq_true, and_assoc, and_assoc]

/-- The value at the arguments of `genPochRatKnown` is irrational. -/
theorem irrational_genPochRat {x y : AzRat} (h : genPochRatKnown x y (x + y) = true) :
    Irrational (Real.Gamma ((AzRat.toRat (x + y) : ℚ) : ℝ)
      / Real.Gamma ((AzRat.toRat x : ℚ) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (genPochRatKnown_iff x y).mp h
  exact irrational_gamma_quot ⟨_, rfl⟩ ⟨_, rfl⟩ h2 h3
    (by rwa [coe_toRat_add, add_sub_cancel_left]) h4

/-- **The core of `Γ(x + y)/Γ(x)` converges** off the poles. -/
theorem genPochRat_coreConv {x s : AzRat}
    (hx : ¬ (((AzRat.toRat x : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k))
    (hs : ¬ (((AzRat.toRat s : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat s : ℚ) : ℝ) = k)) :
    CoreConv (gammaQuotEnclOf (lnGammaRatEncl x) (lnGammaRatEncl s) (gammaRatExp x)
        (gammaRatExp s) (gammaRatFrac x) (gammaRatFrac s))
      (Real.Gamma ((AzRat.toRat s : ℚ) : ℝ) / Real.Gamma ((AzRat.toRat x : ℚ) : ℝ)) :=
  gammaQuotEnclOf_coreConv (argConv_rat x (not_pole_cases hx)) (argConv_rat s (not_pole_cases hs))
    (ex := gammaRatExp x) (es := gammaRatExp s)
    (fun _ _ _ _ _ hF => gammaRatFrac_spec x hF) (fun _ _ _ _ _ hF => gammaRatFrac_spec s hF)

/-- The bracket of `Γ(s)/Γ(x)` is valid, or rejected. -/
theorem genPochRatApprox_valid_or_none (x s : AzRat) {w : ℕ} (hw : 64 ≤ w) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    (∃ lv hv : ℝ, Rounds (genPochRatApprox x s w).1 lv ∧ Rounds (genPochRatApprox x s w).2 hv ∧
        lv ≤ Real.Gamma ((AzRat.toRat s : ℚ) : ℝ) / Real.Gamma ((AzRat.toRat x : ℚ) : ℝ) ∧
        Real.Gamma ((AzRat.toRat s : ℚ) : ℝ) / Real.Gamma ((AzRat.toRat x : ℚ) : ℝ) ≤ hv) ∨
      roundingPossible (genPochRatApprox x s w).1 (genPochRatApprox x s w).2 p mode = none := by
  have h := gammaApproxOf_valid_or_none (c := gammaQuotEnclOf (lnGammaRatEncl x)
      (lnGammaRatEncl s) (gammaRatExp x) (gammaRatExp s) (gammaRatFrac x) (gammaRatFrac s) w)
    (fun _ _ hc => gammaQuotEnclOf_spec (fun V _ => lnGammaRatEncl_isEncl x V)
      (fun V _ => lnGammaRatEncl_isEncl s V)
      (fun _ _ _ _ _ hF => gammaRatFrac_spec x hF)
      (fun _ _ _ _ _ hF => gammaRatFrac_spec s hF) hw hc) w p mode
  exact h.imp_left fun ⟨lv, hv', h1, h2, h3, h4, _⟩ => ⟨lv, hv', h1, h2, h3, h4⟩

/-- **The Ziv certificate of `Γ(x + y)/Γ(x)`** at the arguments of `genPochRatKnown`. -/
theorem genPochRatApprox_cert {x y : AzRat} (h : genPochRatKnown x y (x + y) = true)
    (p : ℕ) [NeZero p] (mode : RoundingMode) (w₀ : ℕ) (hw₀ : 0 < w₀) :
    ∃ f : ℕ, (roundingPossible (genPochRatApprox x (x + y) (w₀ * 2 ^ f)).1
      (genPochRatApprox x (x + y) (w₀ * 2 ^ f)).2 p mode).isSome = true := by
  have hirr := irrational_genPochRat h
  obtain ⟨-, h2, h3, -⟩ := (genPochRatKnown_iff x y).mp h
  exact (gammaApproxOf_bracketConv (genPochRat_coreConv h2 h3)).exists_isSome
    hirr.ne_zero p (not_mem_floatSet_of_irrational p hirr) mode w₀ hw₀

end Azurite.AzBigExpFloat
