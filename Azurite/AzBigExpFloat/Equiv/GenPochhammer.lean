/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.GenPochhammer
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerNear
public import Azurite.AzBigExpFloat.Equiv.GenPochhammerCertificate

@[expose] public section

/-!
# Equivalence: the generalized Pochhammer symbol

The value is `Spec.genPochhammer` (`Equiv/GenPochhammerBracket.lean`).

* `genPochhammerPrecRound_eq_of_int`: `genPochhammerPrecRound x y p mode` is the correct rounding
  wherever `x`, `y` or `x + y` is an integer.
* `genPochhammerPrecRound_eq_or`: everywhere it is the correct rounding, or `(nan, .eq)` when the
  fuel of the Ziv loop runs out.
-/

namespace Azurite.AzBigExpFloat

open Finset

/-! ### The driver -/

/-- **`genPochNegIntFuel` is correctly rounded**, at every fuel. -/
theorem genPochNegIntFuel_eq (fuel : ℕ) {x : AzBigExpFloat} {xv : ℝ}
    (hx : x.toVal = some (xv : EReal)) {n : ℕ} (hn : n ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochNegIntFuel fuel x n p mode
      = roundVal p mode (Spec.genPochhammerReal xv (-(n : ℝ))) := by
  rw [Spec.genPochhammerReal_neg_nat xv hn]
  unfold genPochNegIntFuel
  by_cases hpole : genPochPole x n = true
  · rw [ite_eq_left hpole, ite_eq_left ((genPochPole_iff hx n).mp hpole), roundVal_none]
  have hne : ∏ j ∈ range n, (xv - n + j) ≠ 0 := fun h0 => hpole ((genPochPole_iff hx n).mpr h0)
  rw [ite_eq_right hpole, ite_eq_right (NeZero.ne p), ite_eq_right hne]
  cases hr : recipPochExact? x n p mode with
  | some r => exact recipPochExact?_eq hx hne p mode hr
  | none =>
    dsimp only
    cases hg : pochNear? true x n p mode with
    | some r => exact pochNear?_eq hx (by omega) (fun h => by cases h) hg
    | none =>
      exact nanOrElse_eq ((ZivCases.of_core (recipPochCore_coreConv hx hpole)
        (fun w hw neg b hc => recipPochCore_spec hx hw hc) p mode).sound _)
        (recipPochExactAll_eq hx hne p mode)

open Classical in
/-- **`genPochRealFuel` is exact or a convergent loop**, and it is correct at every fuel for an
integer `y` and at the arguments of `genPochKnown`. -/
theorem genPochRealFuel_zivCases {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ZivCases (fun fuel => genPochRealFuel fuel x y p mode) (Spec.genPochhammerReal xv yv)
        p mode ∧
      (isInteger y = true ∨ genPochKnown x y = true → ∀ fuel, genPochRealFuel fuel x y p mode
        = roundVal p mode (Spec.genPochhammerReal xv yv)) := by
  have exact (h : ∀ fuel, genPochRealFuel fuel x y p mode
        = roundVal p mode (Spec.genPochhammerReal xv yv)) :
      ZivCases (fun fuel => genPochRealFuel fuel x y p mode) (Spec.genPochhammerReal xv yv)
        p mode ∧
      (isInteger y = true ∨ genPochKnown x y = true → ∀ fuel, genPochRealFuel fuel x y p mode
        = roundVal p mode (Spec.genPochhammerReal xv yv)) := ⟨Or.inl h, fun _ => h⟩
  by_cases hi : isInteger y = true
  · refine exact fun fuel => ?_
    have habs := truncToAzInt_abs_of_int hy hi
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (truncToAzInt y).abs.toNat := ⟨_, rfl⟩
    rw [← hn] at habs
    by_cases h0 : le zero y = true
    · have hy0 : 0 ≤ yv := (le_eq_true_iff toVal_zero' hy).mp h0
      rw [abs_of_nonneg hy0] at habs
      rw [← habs, Spec.genPochhammerReal_nat]
      unfold genPochRealFuel
      rw [ite_eq_left hi, ite_eq_left h0, ← hn]
      exact pochRealFuel_eq fuel hx n p mode
    · have hy0 : yv < 0 := not_le.mp fun h => h0 ((le_eq_true_iff toVal_zero' hy).mpr h)
      rw [abs_of_neg hy0] at habs
      have hn0 : n ≠ 0 := fun h => by rw [h] at habs; simp at habs; linarith
      rw [show yv = -(n : ℝ) by linarith]
      unfold genPochRealFuel
      rw [ite_eq_left hi, ite_eq_right h0, ← hn]
      exact genPochNegIntFuel_eq fuel hx hn0 p mode
  have hni : ¬ ∃ k : ℤ, yv = k := fun h => hi ((isInteger_iff_of_toVal hy).mpr h)
  have hspec : Spec.genPochhammerReal xv yv =
      if xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k then none
      else some ((Real.Gamma (xv + yv) / Real.Gamma xv : ℝ) : EReal) := by
    unfold Spec.genPochhammerReal
    rw [ite_eq_right hni]
  rw [hspec] at exact ⊢
  by_cases hxp : (isInteger x && le x zero) = true
  · refine exact fun fuel => ?_
    unfold genPochRealFuel
    rw [ite_eq_right hi, ite_eq_left hxp]
    rw [Bool.and_eq_true, isInteger_iff_of_toVal hx, le_eq_true_iff hx toVal_zero'] at hxp
    obtain ⟨⟨k, hk⟩, hle⟩ := hxp
    have hns : ¬ (xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k) := by
      rintro ⟨-, j, hj⟩
      exact hni ⟨j - k, by push_cast; linarith⟩
    rw [ite_eq_right hns, gamma_eq_zero_of_nonpos_int hle hk, div_zero, EReal.coe_zero,
      roundVal_zero]
  by_cases hs : sumIsNonposInt x y = true
  · refine exact fun fuel => ?_
    unfold genPochRealFuel
    rw [ite_eq_right hi, ite_eq_right hxp, ite_eq_left hs,
      ite_eq_left ((sumIsNonposInt_iff hx hy).mp hs), roundVal_none]
  have hns : ¬ (xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k) :=
    fun h => hs ((sumIsNonposInt_iff hx hy).mpr h)
  rw [ite_eq_right hns]
  have hxa : ¬ (xv ≤ 0 ∧ ∃ k : ℤ, xv = k) := by
    rintro ⟨hle, hk⟩
    refine hxp ?_
    rw [Bool.and_eq_true, isInteger_iff_of_toVal hx, le_eq_true_iff hx toVal_zero']
    exact ⟨hk, hle⟩
  rw [ite_eq_right hns] at exact
  have hx0 : xv ≠ 0 := fun h => hxa ⟨h.le, 0, by rw [h]; simp⟩
  have hy0 : yv ≠ 0 := fun h => hni ⟨0, by rw [h]; simp⟩
  have hy1 : yv ≠ 1 := fun h => hni ⟨1, by rw [h]; simp⟩
  have hfun (fuel : ℕ) : genPochRealFuel fuel x y p mode =
      match genPochNear? x y p mode with
      | some r => r
      | none =>
        if h : genPochKnown x y = true then
          zivLoopBacked (genPochApprox x y) p mode fuel (max 64 (p + 32))
            (genPochApprox_cert h p mode _ (Nat.lt_of_lt_of_le (by norm_num) (le_max_left 64 _)))
        else zivLoop (genPochApprox x y) p mode fuel (max 64 (p + 32)) := by
    unfold genPochRealFuel
    rw [ite_eq_right hi, ite_eq_right hxp, ite_eq_right hs, dite_eq_right (NeZero.ne p)]
    rfl
  cases hn : genPochNear? x y p mode with
  | some r =>
    refine exact fun fuel => ?_
    rw [hfun, hn]
    exact genPochNear?_eq hx hy hx0 hy0 hy1 hn
  | none =>
    by_cases hk : genPochKnown x y = true
    · refine exact fun fuel => ?_
      rw [hfun, hn]
      dsimp only
      rw [dite_eq_left hk]
      exact genPochBacked_eq hx hy hk p mode fuel (le_max_left _ _) _
    · refine ⟨(ZivCases.of_core (genPochCore_coreConv hx hy (not_pole_cases hxa)
          (not_pole_cases hns))
        (fun w hw neg b hc => genPochCore_spec hx hy hw hc) p mode).congr fun fuel => ?_,
        fun h => absurd h (by rintro (h | h); exacts [hi h, hk h])⟩
      show genPochRealFuel fuel x y p mode = _
      rw [hfun, hn]
      dsimp only
      rw [dite_eq_right hk]
      rfl

/-- The function for numbers: the specification of `genPochhammerPrecRoundFuel` at finite
arguments. -/
theorem genPochhammerPrecRoundFuel_eq_real {x y : AzBigExpFloat} {xv yv : ℝ}
    (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) (fuel p : ℕ)
    (mode : RoundingMode) :
    genPochhammerPrecRoundFuel fuel x y p mode = genPochRealFuel fuel x y p mode := by
  cases x with
  | nan => simp at hx
  | infinity s => cases s <;> simp at hx
  | zero =>
    cases y with
    | nan => simp at hy
    | infinity s => cases s <;> simp at hy
    | zero => rfl
    | finite => rfl
  | finite =>
    cases y with
    | nan => simp at hy
    | infinity s => cases s <;> simp at hy
    | zero => rfl
    | finite => rfl

/-- **The generalized Pochhammer symbol is exact or a convergent loop.** -/
theorem genPochhammerPrecRoundFuel_zivCases (x y : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    ZivCases (fun fuel => genPochhammerPrecRoundFuel fuel x y p mode)
      (x.toVal.bind fun a => y.toVal.bind fun b => Spec.genPochhammer a b) p mode := by
  cases x with
  | nan => exact Or.inl fun fuel => by simp [genPochhammerPrecRoundFuel, toVal_nan]
  | infinity s =>
    exact Or.inl fun fuel => by
      cases y <;> cases s <;> simp [genPochhammerPrecRoundFuel, Spec.genPochhammer]
  | zero =>
    cases y with
    | nan => exact Or.inl fun fuel => by simp [genPochhammerPrecRoundFuel, toVal_nan]
    | infinity s =>
      exact Or.inl fun fuel => by
        cases s <;> simp [genPochhammerPrecRoundFuel, Spec.genPochhammer]
    | zero =>
      simp only [genPochhammerPrecRoundFuel, toVal_zero, Option.bind_some]
      rw [← EReal.coe_zero, Spec.genPochhammer_coe]
      exact (genPochRealFuel_zivCases toVal_zero' toVal_zero' p mode).1
    | finite s e q m hv =>
      simp only [genPochhammerPrecRoundFuel, toVal_zero, toVal_finite, Option.bind_some]
      rw [← EReal.coe_zero, Spec.genPochhammer_coe]
      exact (genPochRealFuel_zivCases toVal_zero' (toVal_finite s e q m hv) p mode).1
  | finite s e q m hv =>
    cases y with
    | nan => exact Or.inl fun fuel => by simp [genPochhammerPrecRoundFuel, toVal_nan]
    | infinity s' =>
      exact Or.inl fun fuel => by
        cases s' <;> simp [genPochhammerPrecRoundFuel, Spec.genPochhammer]
    | zero =>
      simp only [genPochhammerPrecRoundFuel, toVal_zero, toVal_finite, Option.bind_some]
      rw [← EReal.coe_zero, Spec.genPochhammer_coe]
      exact (genPochRealFuel_zivCases (toVal_finite s e q m hv) toVal_zero' p mode).1
    | finite s' e' q' m' hv' =>
      simp only [genPochhammerPrecRoundFuel, toVal_finite, Option.bind_some]
      rw [Spec.genPochhammer_coe]
      exact (genPochRealFuel_zivCases (toVal_finite s e q m hv)
        (toVal_finite s' e' q' m' hv') p mode).1

/-- **The generalized Pochhammer symbol is correctly rounded where its value is understood**, at
every fuel: for an integer `y`, and at the arguments of `genPochKnown`. -/
theorem genPochhammerPrecRoundFuel_eq_of_known (fuel : ℕ) {x y : AzBigExpFloat}
    (h : isInteger y = true ∨ genPochKnown x y = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerPrecRoundFuel fuel x y p mode = liftVal₂ Spec.genPochhammer x y p mode := by
  by_cases hxf : x.isFinite = true
  · by_cases hyf : y.isFinite = true
    · obtain ⟨xv, hx⟩ := exists_toVal_of_isFinite hxf
      obtain ⟨yv, hy⟩ := exists_toVal_of_isFinite hyf
      rw [genPochhammerPrecRoundFuel_eq_real hx hy, (genPochRealFuel_zivCases hx hy p mode).2 h,
        liftVal₂, hx, hy, Option.bind_some, Option.bind_some, Spec.genPochhammer_coe]
    · cases y with
      | nan => cases x <;> simp [genPochhammerPrecRoundFuel, liftVal₂, toVal_nan]
      | infinity s =>
        cases x <;> cases s <;> simp [genPochhammerPrecRoundFuel, liftVal₂, Spec.genPochhammer]
      | zero => exact absurd rfl hyf
      | finite => exact absurd rfl hyf
  · cases x with
    | nan => simp [genPochhammerPrecRoundFuel, liftVal₂, toVal_nan]
    | infinity s =>
      cases y <;> cases s <;> simp [genPochhammerPrecRoundFuel, liftVal₂, Spec.genPochhammer]
    | zero => exact absurd rfl hxf
    | finite => exact absurd rfl hxf

/-- The value of the generalized Pochhammer symbol at two floats. -/
noncomputable def genPochVal (xy : AzBigExpFloat × AzBigExpFloat) : Option EReal :=
  xy.1.toVal.bind fun a => xy.2.toVal.bind fun b => Spec.genPochhammer a b

/-- **The specification of the generalized Pochhammer symbol** (`ZivSpec`): sound at every
fuel; complete in the limit of the fuel wherever the value is no rounding boundary; correct
at every fuel where the value is undefined (a pole, an argument that is not finite) or `0`, for
every integer `y` (a rational value, dyadic or not), and at the arguments of `genPochKnown`
(an irrational value). -/
theorem genPochhammerPrecRoundFuel_zivSpec :
    ZivSpec genPochVal (fun fuel xy p mode => genPochhammerPrecRoundFuel fuel xy.1 xy.2 p mode)
      {xy | (∀ v : ℝ, genPochVal xy = some (v : EReal) → v = 0) ∨
        (isInteger xy.2 = true ∧ ∀ v : ℝ, genPochVal xy = some (v : EReal) → IsDyadic v)}
      {xy | genPochKnown xy.1 xy.2 = true ∨
        (isInteger xy.2 = true ∧ ∃ v : ℝ, genPochVal xy = some (v : EReal) ∧ ¬ IsDyadic v)} := by
  have hb : ZivSpec genPochVal
      (fun fuel xy p mode => genPochhammerPrecRoundFuel fuel xy.1 xy.2 p mode) _ ∅ :=
    ZivSpec.of_zivCases fun xy p _ mode => genPochhammerPrecRoundFuel_zivCases xy.1 xy.2 p mode
  have hc (xy : AzBigExpFloat × AzBigExpFloat)
      (h : isInteger xy.2 = true ∨ genPochKnown xy.1 xy.2 = true) (fuel p : ℕ) [NeZero p]
      (mode : RoundingMode) : genPochhammerPrecRoundFuel fuel xy.1 xy.2 p mode
        = roundVal p mode (genPochVal xy) := genPochhammerPrecRoundFuel_eq_of_known fuel h p mode
  refine ⟨hb.sound, hb.complete, ?_, ?_, ?_⟩
  · rintro xy (h | h) v hv
    · rw [h v hv]; exact isDyadic_zero
    · exact h.2 v hv
  · rintro ⟨x, y⟩ (h | h)
    · have hf : x.isFinite = true ∧ y.isFinite = true := by
        unfold genPochKnown at h
        simp only [Bool.and_eq_true] at h
        exact ⟨h.1.1.1.1.1, h.1.1.1.1.2⟩
      obtain ⟨xv, hx⟩ := exists_toVal_of_isFinite hf.1
      obtain ⟨yv, hy⟩ := exists_toVal_of_isFinite hf.2
      obtain ⟨h1, -, h3, -⟩ := (genPochKnown_iff hx hy).mp h
      refine ⟨_, ?_, not_isDyadic_of_irrational (irrational_genPoch hx hy h)⟩
      unfold genPochVal
      rw [hx, hy, Option.bind_some, Option.bind_some, Spec.genPochhammer_coe,
        Spec.genPochhammerReal, ite_eq_right h1, ite_eq_right h3]
    · exact h.2
  · rintro xy ((h | h) | (h | h)) fuel p _ mode
    · exact hb.correct xy (Or.inl h) fuel p mode
    · exact hc xy (Or.inl h.1) fuel p mode
    · exact hc xy (Or.inr h) fuel p mode
    · exact hc xy (Or.inl h.1) fuel p mode

/-- **The generalized Pochhammer symbol is correctly rounded, or the fuel ran out**, at
every fuel. -/
theorem genPochhammerPrecRoundFuel_eq_or (fuel : ℕ) (x y : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerPrecRoundFuel fuel x y p mode = liftVal₂ Spec.genPochhammer x y p mode ∨
      genPochhammerPrecRoundFuel fuel x y p mode = (nan, .eq) :=
  (genPochhammerPrecRoundFuel_zivCases x y p mode).sound fuel

/-- **The generalized Pochhammer symbol is correctly rounded** for an integer `y`, and at the
arguments of `genPochKnown`. -/
theorem genPochhammerPrecRound_eq_of_known {x y : AzBigExpFloat}
    (h : isInteger y = true ∨ genPochKnown x y = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerPrecRound x y p mode = liftVal₂ Spec.genPochhammer x y p mode :=
  genPochhammerPrecRoundFuel_eq_of_known (gammaFuel p) h p mode

/-- **The generalized Pochhammer symbol is correctly rounded** wherever `x`, `y` or `x + y` is an
integer. -/
theorem genPochhammerPrecRound_eq_of_int {x y : AzBigExpFloat} {xv yv : ℝ}
    (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (h : (∃ k : ℤ, xv = k) ∨ (∃ k : ℤ, yv = k) ∨ ∃ k : ℤ, xv + yv = k) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    genPochhammerPrecRound x y p mode = liftVal₂ Spec.genPochhammer x y p mode := by
  by_cases hk : isInteger y = true ∨ genPochKnown x y = true
  · exact genPochhammerPrecRound_eq_of_known hk p mode
  rw [not_or, isInteger_iff_of_toVal hy, genPochKnown_iff hx hy] at hk
  have h0 : ∀ v : ℝ, genPochVal (x, y) = some (v : EReal) → v = 0 := by
    intro v hv
    unfold genPochVal at hv
    rw [hx, hy, Option.bind_some, Option.bind_some, Spec.genPochhammer_coe,
      Spec.genPochhammerReal, ite_eq_right hk.1] at hv
    by_cases hs : xv + yv ≤ 0 ∧ ∃ k : ℤ, xv + yv = k
    · rw [ite_eq_left hs] at hv; cases hv
    by_cases hxp : xv ≤ 0 ∧ ∃ k : ℤ, xv = k
    · obtain ⟨hle, k, hk'⟩ := hxp
      rw [ite_eq_right hs, gamma_eq_zero_of_nonpos_int hle hk', div_zero, Option.some.injEq,
        EReal.coe_eq_coe_iff] at hv
      exact hv.symm
    · exact absurd ⟨hk.1, hxp, hs, by tauto⟩ hk.2
  exact genPochhammerPrecRoundFuel_zivSpec.correct (x, y) (Or.inl (Or.inl h0)) (gammaFuel p) p mode

/-- **The generalized Pochhammer symbol is correctly rounded, or the fuel ran out.** -/
theorem genPochhammerPrecRound_eq_or (x y : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    genPochhammerPrecRound x y p mode = liftVal₂ Spec.genPochhammer x y p mode ∨
      genPochhammerPrecRound x y p mode = (nan, .eq) :=
  genPochhammerPrecRoundFuel_eq_or (gammaFuel p) x y p mode

end Azurite.AzBigExpFloat
