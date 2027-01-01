/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammerRat
public import Azurite.AzBigExpFloat.Equiv.GenPochhammer
public import Azurite.AzBigExpFloat.Equiv.PochhammerRat
public import Azurite.AzBigExpFloat.Equiv.BetaRat

@[expose] public section

/-!
# Equivalence: the generalized Pochhammer symbol of two rationals

The value is `Spec.genPochhammerReal x y` (`Equiv/GenPochhammerBracket.lean`).

* `genPochhammerRatPrecRound_eq_of_int`: `genPochhammerRatPrecRound x y p mode` is the correct
  rounding wherever `x`, `y` or `x + y` is an integer.
* `genPochhammerRatPrecRound_eq_or`: everywhere it is the correct rounding, or `(nan, .eq)` when
  the fuel of the Ziv loop runs out.
* `genPochhammerRatPrecRoundFuel_zivSpec`: the full specification.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-- **`genPochRatNegIntFuel` is correctly rounded**, at every fuel. -/
theorem genPochRatNegIntFuel_eq (fuel : ℕ) (x : AzRat) {n : ℕ} (hn : n ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochRatNegIntFuel fuel x n p mode
      = roundVal p mode (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) (-(n : ℝ))) := by
  unfold genPochRatNegIntFuel
  by_cases hpole : genPochRatPole x n = true
  · rw [ite_eq_left hpole, Spec.genPochhammerReal_neg_nat _ hn,
      ite_eq_left ((genPochRatPole_iff x n).mp hpole), roundVal_none]
  have hne : ∏ j ∈ range n, (((AzRat.toRat x : ℚ) : ℝ) - n + j) ≠ 0 :=
    fun h0 => hpole ((genPochRatPole_iff x n).mpr h0)
  have hquot : recipPochIntQuot (AzInt.mkNorm x.sign x.num) x.den.toAzInt n p mode
      = roundVal p mode (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) (-(n : ℝ))) := by
    rw [Spec.genPochhammerReal_neg_nat _ hn, ite_eq_right hne]
    exact recipPochIntQuot_eq (by rw [AzRat.toInt_toAzInt']; exact_mod_cast den_pos_real x)
      (mkNorm_div_den_eq x) hne p mode
  rw [ite_eq_right hpole, ite_eq_right (NeZero.ne p)]
  by_cases hc : (n ≤ 128 ∧ x.num.size + x.den.size ≤ 2 * p + 1024)
      ∨ pochExactCheap (x.num.size + x.den.size) n p = true
  · rw [ite_eq_left hc]; exact hquot
  rw [ite_eq_right hc]
  by_cases hd : pochRatSpecial x = true
  · rw [ite_eq_left hd]
    refine nanOrElse_eq ?_ hquot
    rw [Spec.genPochhammerReal_neg_nat _ hn, ite_eq_right hne]
    refine (ZivCases.of_core (recipPochRat_coreConv x hne
      (gammaLnBits (expOf (addPrecRound (ofAzRatRound (x - (n : AzRat)).abs 64 .Ceiling).1
        (ofAzNat (AzNat.ofNat n)) 64 .Ceiling).1))) (fun w hw neg b hcw => ?_) p mode).sound _
    have := recipPochCoreOf_spec (fun V _ => lnGammaRatEncl_isEncl (x - (n : AzRat)) V)
      (pochRatSplit_le _ n) hw hcw
    rwa [coe_toRat_sub_natCast] at this
  · rw [ite_eq_right hd]
    exact genPochNegIntFuel_eq fuel (toVal_dyadicFloat hd) hn p mode

/-- The value of an integer `y ≥ 0`. -/
theorem toRat_nonneg_int {y : AzRat} (hd : y.den = 1) (hs : y.sign = true ∨ y.num = 0) :
    ((AzRat.toRat y : ℚ) : ℝ) = (y.num.toNat : ℝ) := by
  rcases hs with hs | h0
  · exact toRat_eq_of_int_den_one y hs hd
  · rw [coe_toRat_eq_zero_of_num_eq_zero y h0, h0, AzNat.toNat_zero, Nat.cast_zero]

/-- The value of an integer `y < 0`. -/
theorem toRat_neg_int {y : AzRat} (hd : y.den = 1) (hs : ¬ (y.sign = true ∨ y.num = 0)) :
    ((AzRat.toRat y : ℚ) : ℝ) = -(y.num.toNat : ℝ) ∧ y.num.toNat ≠ 0 := by
  push Not at hs
  have hsf : y.sign = false := by simpa using hs.1
  refine ⟨?_, fun h => hs.2 (AzNat.toNat_injective (by rw [h, AzNat.toNat_zero]))⟩
  rw [coe_toRat_eq_mkNorm_of_den_one y hd, AzNat.toInt_mkNorm, hsf]
  simp

/-- **The generalized Pochhammer symbol of two rationals is correctly rounded for an integer `y`**,
at every fuel. -/
theorem genPochhammerRatPrecRoundFuel_eq_of_den_one (fuel : ℕ) (x : AzRat) {y : AzRat}
    (hd : y.den = 1) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerRatPrecRoundFuel fuel x y p mode
      = roundVal p mode
        (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ)) := by
  unfold genPochhammerRatPrecRoundFuel
  rw [ite_eq_left hd]
  by_cases hs : y.sign = true ∨ y.num = 0
  · have hv : Spec.pochhammer y.num.toNat (((AzRat.toRat x : ℚ) : ℝ) : EReal)
        = some ((∏ j ∈ range y.num.toNat, (((AzRat.toRat x : ℚ) : ℝ) + j) : ℝ) : EReal) := by
      by_cases hn : y.num.toNat = 0
      · rw [hn, Spec.pochhammer_zero]
        simp
      · exact Spec.pochhammer_coe hn _
    rw [ite_eq_left hs, toRat_nonneg_int hd hs, Spec.genPochhammerReal_nat, ← hv]
    exact pochhammerRatPrecRoundFuel_eq fuel x y.num.toNat p mode
  · obtain ⟨hyv, hn⟩ := toRat_neg_int hd hs
    rw [ite_eq_right hs, hyv]
    exact genPochRatNegIntFuel_eq fuel x hn p mode

open Classical in
/-- **The generalized Pochhammer symbol of two rationals is exact or a convergent loop**, and it is
correct at every fuel for an integer `y` and at the arguments of `genPochRatKnown`. -/
theorem genPochhammerRatPrecRoundFuel_cases (x y : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    ZivCases (fun fuel => genPochhammerRatPrecRoundFuel fuel x y p mode)
        (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ)) p mode ∧
      (y.den = 1 ∨ genPochRatKnown x y (x + y) = true → ∀ fuel,
        genPochhammerRatPrecRoundFuel fuel x y p mode = roundVal p mode
          (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ))) := by
  have exact (h : ∀ fuel, genPochhammerRatPrecRoundFuel fuel x y p mode = roundVal p mode
      (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ))) :
      ZivCases (fun fuel => genPochhammerRatPrecRoundFuel fuel x y p mode)
        (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ)) p mode ∧
      (y.den = 1 ∨ genPochRatKnown x y (x + y) = true → ∀ fuel,
        genPochhammerRatPrecRoundFuel fuel x y p mode = roundVal p mode
          (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ))) :=
    ⟨Or.inl h, fun _ => h⟩
  by_cases hd : y.den = 1
  · exact exact fun fuel => genPochhammerRatPrecRoundFuel_eq_of_den_one fuel x hd p mode
  by_cases hdy : (!pochRatSpecial x && !pochRatSpecial y) = true
  · -- both are floats
    have hfun (fuel : ℕ) : genPochhammerRatPrecRoundFuel fuel x y p mode
        = genPochRealFuel fuel (dyadicFloat x) (dyadicFloat y) p mode := by
      unfold genPochhammerRatPrecRoundFuel
      rw [ite_eq_right hd, ite_eq_left hdy]
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hdy
    have hx := toVal_dyadicFloat (q := x) (by rw [hdy.1]; simp)
    have hy := toVal_dyadicFloat (q := y) (by rw [hdy.2]; simp)
    obtain ⟨h1, h2⟩ := genPochRealFuel_zivCases hx hy p mode
    refine ⟨h1.congr hfun, fun h fuel => ?_⟩
    rw [hfun]
    refine h2 (Or.inr ((genPochKnown_iff hx hy).mpr ?_)) fuel
    have := (genPochRatKnown_iff x y).mp (h.resolve_left hd)
    rwa [coe_toRat_add] at this
  have hni : ¬ ∃ k : ℤ, ((AzRat.toRat y : ℚ) : ℝ) = k := fun h => hd ((den_one_iff y).mpr h)
  have hspec : Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ) =
      if ((AzRat.toRat (x + y) : ℚ) : ℝ) ≤ 0
          ∧ ∃ k : ℤ, ((AzRat.toRat (x + y) : ℚ) : ℝ) = k then none
      else some ((Real.Gamma ((AzRat.toRat (x + y) : ℚ) : ℝ)
        / Real.Gamma ((AzRat.toRat x : ℚ) : ℝ) : ℝ) : EReal) := by
    unfold Spec.genPochhammerReal
    rw [ite_eq_right hni, coe_toRat_add]
  rw [hspec] at exact ⊢
  by_cases hxp : isNonposIntRat x = true
  · refine exact fun fuel => ?_
    unfold genPochhammerRatPrecRoundFuel
    rw [ite_eq_right hd, ite_eq_right hdy, ite_eq_left hxp]
    obtain ⟨hle, k, hk⟩ := (isNonposIntRat_iff x).mp hxp
    have hns : ¬ (((AzRat.toRat (x + y) : ℚ) : ℝ) ≤ 0
        ∧ ∃ k : ℤ, ((AzRat.toRat (x + y) : ℚ) : ℝ) = k) := by
      rintro ⟨-, j, hj⟩
      rw [coe_toRat_add] at hj
      exact hni ⟨j - k, by push_cast; linarith⟩
    rw [ite_eq_right hns, gamma_eq_zero_of_nonpos_int hle hk, div_zero, EReal.coe_zero,
      roundVal_zero]
  by_cases hs : isNonposIntRat (x + y) = true
  · refine exact fun fuel => ?_
    unfold genPochhammerRatPrecRoundFuel
    rw [ite_eq_right hd, ite_eq_right hdy, ite_eq_right hxp, ite_eq_left hs,
      ite_eq_left ((isNonposIntRat_iff (x + y)).mp hs), roundVal_none]
  have hns := fun h => hs ((isNonposIntRat_iff (x + y)).mpr h)
  have hxa := fun h => hxp ((isNonposIntRat_iff x).mpr h)
  rw [ite_eq_right hns] at exact ⊢
  have hfun (fuel : ℕ) : genPochhammerRatPrecRoundFuel fuel x y p mode =
      if h : genPochRatKnown x y (x + y) = true then
        zivLoopBacked (genPochRatApprox x (x + y)) p mode fuel (max 64 (p + 32))
          (genPochRatApprox_cert h p mode _
            (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 64 _)))
      else zivLoop (genPochRatApprox x (x + y)) p mode fuel (max 64 (p + 32)) := by
    unfold genPochhammerRatPrecRoundFuel
    rw [ite_eq_right hd, ite_eq_right hdy, ite_eq_right hxp, ite_eq_right hs,
      dite_eq_right (NeZero.ne p)]
  by_cases hk : genPochRatKnown x y (x + y) = true
  · refine exact fun fuel => ?_
    rw [hfun, dite_eq_left hk]
    exact zivLoopBacked_eq p mode _
      (not_mem_floatSet_of_irrational p (irrational_genPochRat hk)) 64
      (fun _ hw => genPochRatApprox_valid_or_none x (x + y) hw p mode) fuel _ (le_max_left _ _)
      (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 64 _)) _
  · refine ⟨(ZivCases.of_core (genPochRat_coreConv hxa hns) (fun _ hw _ _ hc =>
        gammaQuotEnclOf_spec (fun V _ => lnGammaRatEncl_isEncl x V)
          (fun V _ => lnGammaRatEncl_isEncl (x + y) V)
          (fun _ _ _ _ _ hF => gammaRatFrac_spec x hF)
          (fun _ _ _ _ _ hF => gammaRatFrac_spec (x + y) hF) hw hc) p mode).congr fun fuel => ?_,
      fun h => absurd h (by rintro (h | h); exacts [hd h, hk h])⟩
    show genPochhammerRatPrecRoundFuel fuel x y p mode = _
    rw [hfun, dite_eq_right hk]
    rfl

/-- **The generalized Pochhammer symbol of two rationals is correctly rounded where its value is
understood**, at every fuel: for an integer `y`, and at the arguments of `genPochRatKnown`. -/
theorem genPochhammerRatPrecRoundFuel_eq_of_known (fuel : ℕ) {x y : AzRat}
    (h : y.den = 1 ∨ genPochRatKnown x y (x + y) = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerRatPrecRoundFuel fuel x y p mode = roundVal p mode
      (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ)) :=
  (genPochhammerRatPrecRoundFuel_cases x y p mode).2 h fuel

/-- The value of the generalized Pochhammer symbol at two rationals. -/
noncomputable def genPochRatVal (xy : AzRat × AzRat) : Option EReal :=
  Spec.genPochhammerReal ((AzRat.toRat xy.1 : ℚ) : ℝ) ((AzRat.toRat xy.2 : ℚ) : ℝ)

/-- **The specification of the generalized Pochhammer symbol of two rationals** (`ZivSpec`):
sound at every fuel; complete in the limit of the fuel wherever the value is no rounding
boundary; correct at every fuel where the value is undefined (a pole) or `0`, for every integer
`y` (a rational value, dyadic or not), and at the arguments of `genPochRatKnown` (an irrational
value). -/
theorem genPochhammerRatPrecRoundFuel_zivSpec :
    ZivSpec genPochRatVal
      (fun fuel xy p mode => genPochhammerRatPrecRoundFuel fuel xy.1 xy.2 p mode)
      {xy | (∀ v : ℝ, genPochRatVal xy = some (v : EReal) → v = 0) ∨
        (xy.2.den = 1 ∧ ∀ v : ℝ, genPochRatVal xy = some (v : EReal) → IsDyadic v)}
      {xy | genPochRatKnown xy.1 xy.2 (xy.1 + xy.2) = true ∨
        (xy.2.den = 1 ∧ ∃ v : ℝ, genPochRatVal xy = some (v : EReal) ∧ ¬ IsDyadic v)} := by
  have hb : ZivSpec genPochRatVal
      (fun fuel xy p mode => genPochhammerRatPrecRoundFuel fuel xy.1 xy.2 p mode) _ ∅ :=
    ZivSpec.of_zivCases fun xy p _ mode => (genPochhammerRatPrecRoundFuel_cases xy.1 xy.2 p mode).1
  have hc (xy : AzRat × AzRat)
      (h : xy.2.den = 1 ∨ genPochRatKnown xy.1 xy.2 (xy.1 + xy.2) = true) (fuel p : ℕ) [NeZero p]
      (mode : RoundingMode) : genPochhammerRatPrecRoundFuel fuel xy.1 xy.2 p mode
        = roundVal p mode (genPochRatVal xy) :=
    genPochhammerRatPrecRoundFuel_eq_of_known fuel h p mode
  refine ⟨hb.sound, hb.complete, ?_, ?_, ?_⟩
  · rintro xy (h | h) v hv
    · rw [h v hv]; exact isDyadic_zero
    · exact h.2 v hv
  · rintro ⟨x, y⟩ (h | h)
    · obtain ⟨h1, -, h3, -⟩ := (genPochRatKnown_iff x y).mp h
      refine ⟨_, ?_, not_isDyadic_of_irrational (irrational_genPochRat h)⟩
      rw [coe_toRat_add] at h3 ⊢
      unfold genPochRatVal Spec.genPochhammerReal
      rw [ite_eq_right h1, ite_eq_right h3]
    · exact h.2
  · rintro xy ((h | h) | (h | h)) fuel p _ mode
    · exact hb.correct xy (Or.inl h) fuel p mode
    · exact hc xy (Or.inl h.1) fuel p mode
    · exact hc xy (Or.inr h) fuel p mode
    · exact hc xy (Or.inl h.1) fuel p mode

/-- **The generalized Pochhammer symbol of two rationals is correctly rounded, or the fuel ran
out**, at every fuel. -/
theorem genPochhammerRatPrecRoundFuel_eq_or (fuel : ℕ) (x y : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerRatPrecRoundFuel fuel x y p mode
        = roundVal p mode (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ)
          ((AzRat.toRat y : ℚ) : ℝ)) ∨
      genPochhammerRatPrecRoundFuel fuel x y p mode = (nan, .eq) :=
  (genPochhammerRatPrecRoundFuel_cases x y p mode).1.sound fuel

/-- **The generalized Pochhammer symbol of two rationals is correctly rounded** wherever `x`, `y` or
`x + y` is an integer. -/
theorem genPochhammerRatPrecRound_eq_of_int {x y : AzRat}
    (h : x.den = 1 ∨ y.den = 1 ∨ (x + y).den = 1) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerRatPrecRound x y p mode = roundVal p mode
      (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ) ((AzRat.toRat y : ℚ) : ℝ)) := by
  by_cases hk : y.den = 1 ∨ genPochRatKnown x y (x + y) = true
  · exact genPochhammerRatPrecRoundFuel_eq_of_known _ hk p mode
  rw [not_or, genPochRatKnown_iff, ← den_one_iff, ← den_one_iff, ← den_one_iff] at hk
  have h0 : ∀ v : ℝ, genPochRatVal (x, y) = some (v : EReal) → v = 0 := by
    intro v hv
    unfold genPochRatVal Spec.genPochhammerReal at hv
    rw [ite_eq_right (fun h => hk.1 ((den_one_iff y).mpr h)), ← coe_toRat_add] at hv
    by_cases hs : ((AzRat.toRat (x + y) : ℚ) : ℝ) ≤ 0
        ∧ ∃ k : ℤ, ((AzRat.toRat (x + y) : ℚ) : ℝ) = k
    · rw [ite_eq_left hs] at hv; cases hv
    by_cases hxp : ((AzRat.toRat x : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat x : ℚ) : ℝ) = k
    · obtain ⟨hle, k, hk'⟩ := hxp
      rw [ite_eq_right hs, gamma_eq_zero_of_nonpos_int hle hk', div_zero, Option.some.injEq,
        EReal.coe_eq_coe_iff] at hv
      exact hv.symm
    · refine absurd ⟨hk.1, ?_, ?_, by tauto⟩ hk.2
      · rw [den_one_iff]; exact hxp
      · rw [den_one_iff]; exact hs
  exact genPochhammerRatPrecRoundFuel_zivSpec.correct (x, y) (Or.inl (Or.inl h0)) (gammaFuel p) p
    mode

/-- **The generalized Pochhammer symbol of two rationals is correctly rounded, or the fuel ran
out.** -/
theorem genPochhammerRatPrecRound_eq_or (x y : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerRatPrecRound x y p mode
        = roundVal p mode (Spec.genPochhammerReal ((AzRat.toRat x : ℚ) : ℝ)
          ((AzRat.toRat y : ℚ) : ℝ)) ∨
      genPochhammerRatPrecRound x y p mode = (nan, .eq) :=
  genPochhammerRatPrecRoundFuel_eq_or (gammaFuel p) x y p mode

end Azurite.AzBigExpFloat
