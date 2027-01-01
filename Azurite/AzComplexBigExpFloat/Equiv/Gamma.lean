/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Gamma
public import Azurite.AzComplexBigExpFloat.Equiv.Lift
public import Azurite.AzComplexBigExpFloat.Equiv.Sqrt
public import Azurite.AzComplexBigExpFloat.Equiv.Fused
public import Azurite.AzBigExpFloat.Equiv.Gamma
public import Azurite.AzComplexBigExpFloat.GammaConv

@[expose] public section

/-!
# The complex gamma function: correctness

`CSpec.gamma` is `Γ` on the values of complex floats, with the special values of `Gamma.lean`.

* `gammaPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.gamma`, or `NaN` if the fuel of its loop runs out.
* `gammaPart_eq_of_not_isFinite`, `gammaPart_im_eq_of_isZero`: no fuel is involved at an argument that is not finite, nor in the
  imaginary part on the real axis.
* `gammaPrecRoundFuel_eq_or`, `gammaPrecRound_eq_or`: the two parts together.
* `gammaUpper_complete`, `gammaPart_complete_finite`: enough fuel gives the correctly rounded part unless it is a rounding boundary,
  by the convergence of the enclosure (`cgamBox_conv`).
* `gammaPart_zivSpec`: the specification of a part as a `ZivSpec`, with the real axis from the real function;
  `gammaPrecRoundFuel_complete`: the two parts together.
-/

namespace Azurite

namespace AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- **`Γ` on the values of complex floats**: the real function on the real axis, with the imaginary part `0` where that is defined;
undefined for `Re z = +∞` off the real axis; `0` if otherwise a part is infinite. -/
noncomputable def gamma (v : CVal) : CVal :=
  match v.1, v.2 with
  | some a, some b =>
    if b = 0 then (Spec.gamma a, (Spec.gamma a).map fun _ => 0)
    else if a = ⊤ then (none, none)
    else if a = ⊥ ∨ b = ⊤ ∨ b = ⊥ then (some 0, some 0)
    else CVal.ofComplex (Complex.Gamma ⟨a.toReal, b.toReal⟩)
  | _, _ => (none, none)

theorem gamma_none_left (v : Option EReal) : gamma (none, v) = (none, none) := rfl

theorem gamma_none_right (v : Option EReal) : gamma (v, none) = (none, none) := by
  cases v <;> rfl

theorem gamma_axis (a : EReal) : gamma (some a, some 0) = (Spec.gamma a, (Spec.gamma a).map fun _ => 0) := by
  simp [gamma]

theorem gamma_top {b : EReal} (hb : b ≠ 0) : gamma (some ⊤, some b) = (none, none) := by
  simp [gamma, hb]

theorem gamma_inf {a b : EReal} (hb : b ≠ 0) (ha : a ≠ ⊤) (h : a = ⊥ ∨ b = ⊤ ∨ b = ⊥) : gamma (some a, some b) = (some 0, some 0) := by
  simp [gamma, hb, ha, h]

theorem gamma_coe {av bv : ℝ} (hb : bv ≠ 0) :
    gamma (some (av : EReal), some (bv : EReal)) = CVal.ofComplex (Complex.Gamma ⟨av, bv⟩) := by
  have h0 : ((bv : ℝ) : EReal) ≠ 0 := by exact_mod_cast hb
  simp [gamma, h0]

end CSpec

/-! ### The upper half plane -/

/-- **A part of `Γ(a + ib)` for `b > 0`** is correctly rounded, or `NaN` if the fuel runs out. -/
theorem gammaUpperLoop_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaUpperLoop im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal)) ∨
      gammaUpperLoop im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  have hloop := zivLoop_sound p mode (w₀ := 64) (fun w hw hs => cgamApprox_spec (im := im) ha hb hb0 hw hs) fuel (p + zivGuardBits)
    (by unfold zivGuardBits; omega)
  unfold gammaUpperLoop
  split
  · next r hr =>
    cases im
    · left
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      exact cgamIntRe?_eq ha hb hb0 p mode hr
    · simp at hr
  · exact hloop

/-- **Enough fuel gives the correctly rounded part of `Γ(a + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem gammaUpperLoop_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      gammaUpperLoop im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := cgamBox_conv ha hb hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w)) (partC im (Complex.Gamma ⟨av, bv⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (cgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (cgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold cgamApprox
    exact firstBracket_isSome (f := fun _ => (cgamBox a b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  refine ⟨f, fun fuel hfuel => ?_⟩
  unfold gammaUpperLoop
  split
  · next r hr =>
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      exact cgamIntRe?_eq ha hb hb0 p mode hr
    · simp at hr
  · exact zivLoop_complete p mode (w₀ := 64) (fun w hw hs => cgamApprox_spec (im := im) ha hb hb0 hw hs) f (p + zivGuardBits)
      (by unfold zivGuardBits; omega) hsome fuel hfuel

/-- **The same with the path next to the integers in front.** -/
theorem gammaUpper_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal)) ∨
      gammaUpper im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold gammaUpper
  split
  · next r hr => exact Or.inl (by simpa only [Bool.false_eq_true, ↓reduceIte] using gamTay?_eq ha hb hr)
  · exact gammaUpperLoop_eq_or im fuel ha hb hb0 p mode

/-- **Enough fuel gives the correctly rounded part**, unless the exact part is a rounding boundary. -/
theorem gammaUpper_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      gammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal)) := by
  obtain ⟨F, hF⟩ := gammaUpperLoop_complete im ha hb hb0 p mode hvB
  refine ⟨F, fun fuel hf => ?_⟩
  unfold gammaUpper
  split
  · next r hr => simpa only [Bool.false_eq_true, ↓reduceIte] using gamTay?_eq ha hb hr
  · exact hF fuel hf

/-! ### The real axis -/

theorem gammaAxisIm_eq (a : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaAxisIm a = roundVal p mode ((a.toVal.bind Spec.gamma).map fun _ => 0) := by
  cases a with
  | nan => simp [gammaAxisIm, toVal_nan]
  | infinity s =>
    cases s
    · simp only [gammaAxisIm, Bool.false_eq_true, ↓reduceIte, toVal_infinity, Option.bind_some, Spec.gamma_bot, Option.map_none,
        roundVal_none]
    · simp only [gammaAxisIm, ↓reduceIte, toVal_infinity, Option.bind_some, Spec.gamma_top, Option.map_some, roundVal_zero]
  | zero => simp only [gammaAxisIm, toVal_zero, Option.bind_some, Spec.gamma_zero, Option.map_none, roundVal_none]
  | finite s e q m hv =>
    have hx0 : finiteVal s e m ≠ 0 := finiteVal_ne_zero s e hv
    simp only [gammaAxisIm, toVal_finite, Option.bind_some]
    by_cases hpole : (isInteger (finite s e q m hv) && !s) = true
    · rw [ite_eq_left hpole]
      rw [Bool.and_eq_true] at hpole
      obtain ⟨hi, hs⟩ := hpole
      have hs' : s = false := by simpa using hs
      subst hs'
      rw [Spec.gamma_coe_of_pole (finiteVal_false_neg e hv) ((isInteger_finite false e hv).mp hi), Option.map_none, roundVal_none]
    · rw [ite_eq_right hpole]
      have hnot : ¬ (finiteVal s e m < 0 ∧ ∃ k : ℤ, finiteVal s e m = k) := by
        rintro ⟨hneg, hk⟩
        apply hpole
        rw [Bool.and_eq_true]
        refine ⟨(isInteger_finite s e hv).mpr hk, ?_⟩
        cases s
        · rfl
        · exact absurd hneg (not_lt.mpr (finiteVal_true_pos e hv).le)
      rw [Spec.gamma_coe hx0 hnot, Option.map_some, roundVal_zero]

/-! ### The parts -/

theorem isPosInf_iff (x : AzBigExpFloat) : isPosInf x = true ↔ x.toVal = some ⊤ := by
  cases x with
  | infinity s => cases s <;> simp [isPosInf, toVal_infinity]
  | nan => simp [isPosInf, toVal_nan]
  | zero => simp [isPosInf, toVal_zero]
  | finite s e q m hv => simp [isPosInf, toVal_finite]

theorem negRounded_nan : negRounded (AzBigExpFloat.nan, Ordering.eq) = (AzBigExpFloat.nan, Ordering.eq) := rfl

/-- **A part of `Γ(z)` is the correctly rounded part of `CSpec.gamma`, or `NaN` if the fuel runs out.** -/
theorem gammaPart_eq_or (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.gamma (toCVal z))) ∨ gammaPart im fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold gammaPart
  by_cases hnan : z.isNaN = true
  · left
    rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h | h
    · rw [h, CSpec.gamma_none_left]; cases im <;> rfl
    · rw [h, CSpec.gamma_none_right]; cases im <;> rfl
  rw [ite_eq_right hnan]
  have hnan' : z.re.toVal ≠ none ∧ z.im.toVal ≠ none := by
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    exact not_or.mp hnan
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hnan'.1
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnan'.2
  have hcv : toCVal z = (some a, some b) := by unfold toCVal; rw [ha, hb]
  by_cases hz : z.im.isZero = true
  · rw [ite_eq_left hz]
    have hb0 : b = 0 := by
      have := (isZero_iff_toVal z.im).mp hz
      rw [hb] at this
      exact Option.some.inj this
    rw [hcv, hb0, CSpec.gamma_axis]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, partV]
      rcases AzBigExpFloat.gammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
      · left; rw [h, liftVal, ha, Option.bind_some]
      · exact Or.inr h.1
    · left
      simp only [↓reduceIte, partV]
      rw [gammaAxisIm_eq z.re p mode, ha, Option.bind_some]
  rw [ite_eq_right hz]
  have hb0 : b ≠ 0 := fun h => hz ((isZero_iff_toVal z.im).mpr (by rw [hb, h]))
  by_cases hinf : isPosInf z.re = true
  · left
    rw [ite_eq_left hinf]
    have : a = ⊤ := by
      have := (isPosInf_iff z.re).mp hinf
      rw [ha] at this
      exact Option.some.inj this
    rw [hcv, this, CSpec.gamma_top hb0]
    cases im <;> rfl
  rw [ite_eq_right hinf]
  have ha' : a ≠ ⊤ := fun h => hinf ((isPosInf_iff z.re).mpr (by rw [ha, h]))
  by_cases hfin : z.isFinite = true
  swap
  · left
    rw [ite_eq_left (by simpa using hfin)]
    have hor : a = ⊥ ∨ b = ⊤ ∨ b = ⊥ := by
      rw [isFinite_iff, not_and_or] at hfin
      rcases hfin with h | h
      · rcases toVal_of_isFinite_false (by simpa using h) with h1 | h1 | h1
        · exact absurd h1 hnan'.1
        · rw [ha] at h1; exact absurd (Option.some.inj h1) ha'
        · rw [ha] at h1; exact Or.inl (Option.some.inj h1)
      · rcases toVal_of_isFinite_false (by simpa using h) with h1 | h1 | h1
        · exact absurd h1 hnan'.2
        · rw [hb] at h1; exact Or.inr (Or.inl (Option.some.inj h1))
        · rw [hb] at h1; exact Or.inr (Or.inr (Option.some.inj h1))
    rw [hcv, CSpec.gamma_inf hb0 ha' hor]
    cases im <;> simp [partV]
  rw [ite_eq_right (by simpa using hfin)]
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hfin
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hae : a = (av : EReal) := by rw [ha] at hav; exact Option.some.inj hav
  have hbe : b = (bv : EReal) := by rw [hb] at hbv; exact Option.some.inj hbv
  have hbv0 : bv ≠ 0 := fun h => hb0 (by rw [hbe, h]; rfl)
  rw [hcv, hae, hbe, CSpec.gamma_coe hbv0]
  have hpart : partV im (CVal.ofComplex (Complex.Gamma ⟨av, bv⟩)) = some ((partC im (Complex.Gamma ⟨av, bv⟩) : ℝ) : EReal) := by
    cases im <;> rfl
  rw [hpart]
  by_cases hneg : z.im.isNegative = true
  · rw [ite_eq_left hneg]
    have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : Complex.Gamma ⟨av, -bv⟩ = (starRingEnd ℂ) (Complex.Gamma ⟨av, bv⟩) := by
      rw [← Complex.Gamma_conj]; rfl
    have hup := fun (im' : Bool) (mode' : RoundingMode) =>
      gammaUpper_eq_or im' fuel hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode'
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hup false mode with h | h
      · left
        rw [h, hconj]
        simp [partC]
      · exact Or.inr h
    · simp only [↓reduceIte]
      rcases hup true (-mode) with h | h
      · left
        rw [h, hconj]
        have e : partC true ((starRingEnd ℂ) (Complex.Gamma ⟨av, bv⟩)) = -partC true (Complex.Gamma ⟨av, bv⟩) := by simp [partC]
        rw [e]
        have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨av, bv⟩))
        rw [neg_neg] at hn
        rw [hn]
        rfl
      · right
        rw [h]
        rfl
  · rw [ite_eq_right hneg]
    have hbpos : 0 < bv := by
      have h1 : ¬ ((bv : ℝ) : EReal) < 0 := fun h => hneg ((isNegative_iff hbv).mpr h)
      have h2 : ¬ bv < 0 := fun h => h1 (by exact_mod_cast h)
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbv0)
    exact gammaUpper_eq_or im fuel hav hbv hbpos p mode

/-- At an argument that is not finite a part is the rounded value at every fuel, unless the argument is real. -/
theorem gammaPart_eq_of_not_isFinite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hz : z.isFinite = false)
    (h0 : z.im.isZero = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.gamma (toCVal z))) := by
  rcases gammaPart_eq_or im fuel z p mode with h | h
  · exact h
  · -- the value `NaN` is then the specification
    rw [h]
    unfold gammaPart at h
    by_cases hnan : z.isNaN = true
    · unfold isNaN at hnan
      rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
      unfold toCVal
      rcases hnan with h1 | h1
      · rw [h1, CSpec.gamma_none_left]; cases im <;> rfl
      · rw [h1, CSpec.gamma_none_right]; cases im <;> rfl
    · rw [ite_eq_right hnan, ite_eq_right (by simp [h0])] at h
      by_cases hinf : isPosInf z.re = true
      · have hnan' : z.im.toVal ≠ none := fun hc => hnan (by unfold isNaN; rw [Bool.or_eq_true, isNaN_iff, isNaN_iff]; exact Or.inr hc)
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnan'
        have hb0 : b ≠ 0 := fun hc => by
          have := (isZero_iff_toVal z.im).mpr (by rw [hb, hc])
          rw [h0] at this
          exact Bool.noConfusion this
        unfold toCVal
        rw [(isPosInf_iff z.re).mp hinf, hb, CSpec.gamma_top hb0]
        cases im <;> rfl
      · rw [ite_eq_right hinf, ite_eq_left (by simp [hz])] at h
        exact absurd (congrArg Prod.fst h) (by simp)

/-- The imaginary part on the real axis involves no fuel. -/
theorem gammaPart_im_eq_of_isZero (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : gammaPart true fuel z p mode = roundVal p mode (partV true (CSpec.gamma (toCVal z))) := by
  rcases gammaPart_eq_or true fuel z p mode with h | h
  · exact h
  · rw [h]
    unfold gammaPart at h
    by_cases hnan : z.isNaN = true
    · unfold isNaN at hnan
      rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
      unfold toCVal
      rcases hnan with h1 | h1
      · rw [h1, CSpec.gamma_none_left]; rfl
      · rw [h1, CSpec.gamma_none_right]; rfl
    · rw [ite_eq_right hnan, ite_eq_left h0] at h
      simp only [↓reduceIte] at h
      have hnan' : z.re.toVal ≠ none := fun hc => hnan (by unfold isNaN; rw [Bool.or_eq_true, isNaN_iff, isNaN_iff]; exact Or.inl hc)
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hnan'
      have hb := (isZero_iff_toVal z.im).mp h0
      unfold toCVal
      rw [ha, hb, CSpec.gamma_axis]
      simp only [↓reduceIte, partV]
      rw [← h, gammaAxisIm_eq z.re p mode, ha, Option.bind_some]

/-! ### The function -/

/-! ### Completeness -/

/-- A part of `Γ` at a finite argument off the real axis. -/
theorem gammaPart_finite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false)
    (p : ℕ) (mode : RoundingMode) :
    gammaPart im fuel z p mode = if z.im.isNegative then
        (if im then negRounded (gammaUpper true fuel z.re (-z.im) p (-mode)) else gammaUpper false fuel z.re (-z.im) p mode)
      else gammaUpper im fuel z.re z.im p mode := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  have hnan : z.isNaN = false := by
    rw [Bool.eq_false_iff]
    intro h
    unfold isNaN at h
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at h
    rcases h with h | h
    · rw [hav] at h; exact absurd h (by simp)
    · rw [hbv] at h; exact absurd h (by simp)
  have hinf : isPosInf z.re = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := (isPosInf_iff z.re).mp h
    rw [hav, Option.some.injEq] at this
    exact EReal.coe_ne_top _ this
  unfold gammaPart
  rw [hnan, h0, hinf, hf]
  rfl

/-- The value of a part at a finite argument off the real axis. -/
theorem gamma_partV_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false) :
    partV im (CSpec.gamma (toCVal z)) = some ((partC im (Complex.Gamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  have hbv0 : fval z.im ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  have hcv : toCVal z = (some ((fval z.re : ℝ) : EReal), some ((fval z.im : ℝ) : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv, CSpec.gamma_coe hbv0]
  cases im <;> rfl

/-- **Enough fuel gives the correctly rounded part of `Γ(z)`** at a finite `z` off the real axis, unless the exact part is a rounding
boundary. -/
theorem gammaPart_complete_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false)
    (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ((partC im (Complex.Gamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → gammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.gamma (toCVal z))) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  rw [gamma_partV_finite im hf h0]
  by_cases hneg : z.im.isNegative = true
  · have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : Complex.Gamma ⟨av, -bv⟩ = (starRingEnd ℂ) (Complex.Gamma ⟨av, bv⟩) := by
      rw [← Complex.Gamma_conj]; rfl
    cases im
    · have e : partC false (Complex.Gamma ⟨av, -bv⟩) = partC false (Complex.Gamma ⟨av, bv⟩) := by rw [hconj]; simp [partC]
      obtain ⟨F, hF⟩ := gammaUpper_complete false hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode (by rw [e]; exact hB)
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [gammaPart_finite false fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      rfl
    · have e : partC true (Complex.Gamma ⟨av, -bv⟩) = -partC true (Complex.Gamma ⟨av, bv⟩) := by rw [hconj]; simp [partC]
      have hB' : ((partC true (Complex.Gamma ⟨av, -bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1) := fun h => by
        have := floatSet_neg_mem (p + 1) h
        rw [e, EReal.coe_neg, neg_neg] at this
        exact hB this
      obtain ⟨F, hF⟩ := gammaUpper_complete true hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p (-mode) hB'
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [gammaPart_finite true fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨av, bv⟩))
      rw [neg_neg] at hn
      rw [hn]
      rfl
  · have hbpos : 0 < bv := by
      have h1 : ¬ ((bv : ℝ) : EReal) < 0 := fun h => hneg ((isNegative_iff hbv).mpr h)
      have h2 : ¬ bv < 0 := fun h => h1 (by exact_mod_cast h)
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbv0)
    obtain ⟨F, hF⟩ := gammaUpper_complete im hav hbv hbpos p mode hB
    refine ⟨F, fun fuel hfuel => ?_⟩
    rw [gammaPart_finite im fuel hf h0, ite_eq_right hneg, hF fuel hfuel]

/-- The real part on the real axis is the real function. -/
theorem gammaPart_re_axis (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    gammaPart false fuel z p mode = AzBigExpFloat.gammaPrecRoundFuel fuel z.re p mode := by
  unfold gammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    have hre : z.re.toVal = none := by
      rcases hnan with h | h
      · exact h
      · rw [(isZero_iff_toVal z.im).mp h0] at h; exact absurd h (by simp)
    rcases AzBigExpFloat.gammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
    · rw [h, liftVal, hre]; rfl
    · exact h.1.symm
  · rw [ite_eq_right hnan, ite_eq_left h0]
    rfl

/-- The value of the real part on the real axis. -/
theorem gamma_partV_re_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) :
    partV false (CSpec.gamma (toCVal z)) = z.re.toVal.bind Spec.gamma := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal
  rw [hb]
  cases ha : z.re.toVal with
  | none => rw [CSpec.gamma_none_left]; rfl
  | some a => rw [CSpec.gamma_axis]; rfl

/-- The value of the imaginary part on the real axis is `0` or undefined. -/
theorem gamma_partV_im_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (v : ℝ)
    (h : partV true (CSpec.gamma (toCVal z)) = some (v : EReal)) : v = 0 := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal at h
  rw [hb] at h
  cases ha : z.re.toVal with
  | none => rw [ha, CSpec.gamma_none_left] at h; exact absurd h (by simp [partV])
  | some a =>
    rw [ha, CSpec.gamma_axis] at h
    cases hg : Spec.gamma a with
    | none => rw [hg] at h; exact absurd h (by simp [partV])
    | some c =>
      rw [hg] at h
      have : ((0 : ℝ) : EReal) = (v : EReal) := by simpa [partV] using h
      exact (EReal.coe_eq_coe_iff.mp this).symm

/-- The value of a part at an argument that is not finite, off the real axis, is `0` or undefined. -/
theorem gamma_partV_infinite (im : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = false) (h0 : z.im.isZero = false) (v : ℝ)
    (h : partV im (CSpec.gamma (toCVal z)) = some (v : EReal)) : v = 0 := by
  have hnn : z.re.toVal ≠ none ∧ z.im.toVal ≠ none := by
    constructor <;> intro hc
    · unfold toCVal at h; rw [hc, CSpec.gamma_none_left] at h; cases im <;> exact absurd h (by simp [partV])
    · unfold toCVal at h; rw [hc, CSpec.gamma_none_right] at h; cases im <;> exact absurd h (by simp [partV])
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hnn.1
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnn.2
  have hb0 : b ≠ 0 := fun hc => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hb, hc])
    rw [h0] at this
    exact Bool.noConfusion this
  have hcv : toCVal z = (some a, some b) := by unfold toCVal; rw [ha, hb]
  rw [hcv] at h
  by_cases hat : a = ⊤
  · rw [hat, CSpec.gamma_top hb0] at h
    cases im <;> exact absurd h (by simp [partV])
  · have hor : a = ⊥ ∨ b = ⊤ ∨ b = ⊥ := by
      have hfin : ¬(z.re.isFinite = true ∧ z.im.isFinite = true) := fun hc => by
        rw [(isFinite_iff z).mpr hc] at hz
        exact Bool.noConfusion hz
      rw [not_and_or] at hfin
      rcases hfin with h' | h'
      · rcases toVal_of_isFinite_false (by simpa using h') with h1 | h1 | h1
        · exact absurd h1 hnn.1
        · rw [ha] at h1; exact absurd (Option.some.inj h1) hat
        · rw [ha] at h1; exact Or.inl (Option.some.inj h1)
      · rcases toVal_of_isFinite_false (by simpa using h') with h1 | h1 | h1
        · exact absurd h1 hnn.2
        · rw [hb] at h1; exact Or.inr (Or.inl (Option.some.inj h1))
        · rw [hb] at h1; exact Or.inr (Or.inr (Option.some.inj h1))
    rw [CSpec.gamma_inf hb0 hat hor] at h
    have : ((0 : ℝ) : EReal) = (v : EReal) := by cases im <;> simpa [partV] using h
    exact (EReal.coe_eq_coe_iff.mp this).symm

/-- **The specification of a part of `Γ(z)`** (`ZivSpec`): sound at every fuel; complete in the limit of the fuel wherever the value is
no rounding boundary; and correct at every fuel at the arguments that are not finite, for the imaginary part on the real axis, and
for the real part on the real axis where the real function is (integers and quarter-integers). -/
theorem gammaPart_zivSpec (im : Bool) :
    ZivSpec (fun z : AzComplexBigExpFloat => partV im (CSpec.gamma (toCVal z))) (gammaPart im)
      {z | (z.im.isZero = false ∧ z.isFinite = false) ∨
        (z.im.isZero = true ∧ (im = true ∨ ∀ v : ℝ, z.re.toVal = some (v : EReal) → ∃ n : ℤ, v = n))}
      {z | z.im.isZero = true ∧ im = false ∧ AzBigExpFloat.gammaSpecial z.re = true} where
  sound := fun fuel z p _ mode => gammaPart_eq_or im fuel z p mode
  complete := fun z p _ mode hB => by
    by_cases h0 : z.im.isZero = true
    · cases im
      · obtain ⟨F, hF⟩ := AzBigExpFloat.gammaPrecRoundFuel_zivSpec.complete z.re p mode (by
          rw [← gamma_partV_re_axis h0]; exact hB)
        exact ⟨F, fun fuel hfuel => by rw [gammaPart_re_axis fuel h0, hF fuel hfuel, gamma_partV_re_axis h0]⟩
      · exact ⟨0, fun fuel _ => gammaPart_im_eq_of_isZero fuel h0 p mode⟩
    · have h0' : z.im.isZero = false := by simpa using h0
      by_cases hf : z.isFinite = true
      · exact gammaPart_complete_finite im hf h0' p mode (hB _ (gamma_partV_finite im hf h0'))
      · exact ⟨0, fun fuel _ => gammaPart_eq_of_not_isFinite im fuel (by simpa using hf) h0' p mode⟩
  dyadic := fun z hz v hv => by
    rcases hz with ⟨h0, hf⟩ | ⟨h0, h⟩
    · rw [gamma_partV_infinite im hf h0 v hv]; exact isDyadic_zero
    · cases im
      · rw [gamma_partV_re_axis h0] at hv
        exact AzBigExpFloat.gammaPrecRoundFuel_zivSpec.dyadic z.re (h.resolve_left (by simp)) v hv
      · rw [gamma_partV_im_axis h0 v hv]; exact isDyadic_zero
  nondyadic := fun z hz => by
    obtain ⟨h0, rfl, hs⟩ := hz
    rw [gamma_partV_re_axis h0]
    exact AzBigExpFloat.gammaPrecRoundFuel_zivSpec.nondyadic z.re hs
  correct := fun z hz fuel p _ mode => by
    rcases hz with (⟨h0, hf⟩ | ⟨h0, h⟩) | ⟨h0, rfl, hs⟩
    · exact gammaPart_eq_of_not_isFinite im fuel hf h0 p mode
    · cases im
      · rw [gammaPart_re_axis fuel h0, gamma_partV_re_axis h0]
        exact AzBigExpFloat.gammaPrecRoundFuel_zivSpec.correct z.re (Or.inl (h.resolve_left (by simp))) fuel p mode
      · exact gammaPart_im_eq_of_isZero fuel h0 p mode
    · rw [gammaPart_re_axis fuel h0, gamma_partV_re_axis h0]
      exact AzBigExpFloat.gammaPrecRoundFuel_zivSpec.correct z.re (Or.inr hs) fuel p mode

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem gammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) : gammaPrecRoundFuel fuel z pRe pIm mRe mIm
    = pair (gammaPart false fuel.1 z pRe mRe) (gammaPart true fuel.2 z pIm mIm) := by
  unfold gammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`Γ(z)` with explicit fuel**: each part is the correctly rounded part of `CSpec.gamma`, or `NaN` if its fuel runs out. -/
theorem gammaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    (((gammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (gammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.gamma (toCVal z)).1 ∨
      ((gammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (gammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1) = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((gammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (gammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.gamma (toCVal z)).2 ∨
      ((gammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (gammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2) = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [gammaPrecRoundFuel_eq]
  exact ⟨gammaPart_eq_or false fuel.1 z pRe mRe, gammaPart_eq_or true fuel.2 z pIm mIm⟩

/-- **`Γ(z)`**: each part is the correctly rounded part of `CSpec.gamma`, or `NaN` if its fuel runs out. -/
theorem gammaPrecRound_eq_or (z : AzComplexBigExpFloat) :
    (((gammaPrecRound z pRe pIm mRe mIm).1.re, (gammaPrecRound z pRe pIm mRe mIm).2.1) = roundVal pRe mRe (CSpec.gamma (toCVal z)).1 ∨
      ((gammaPrecRound z pRe pIm mRe mIm).1.re, (gammaPrecRound z pRe pIm mRe mIm).2.1) = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((gammaPrecRound z pRe pIm mRe mIm).1.im, (gammaPrecRound z pRe pIm mRe mIm).2.2) = roundVal pIm mIm (CSpec.gamma (toCVal z)).2 ∨
      ((gammaPrecRound z pRe pIm mRe mIm).1.im, (gammaPrecRound z pRe pIm mRe mIm).2.2) = (AzBigExpFloat.nan, Ordering.eq)) :=
  gammaPrecRoundFuel_eq_or pRe pIm mRe mIm _ z

/-- **When no fuel runs out, `Γ(z)` is the lift of `CSpec.gamma`.** -/
theorem gammaPrecRound_eq_liftC {z : AzComplexBigExpFloat}
    (h1 : gammaPart false (zivDefaultFuel pRe) z pRe mRe = roundVal pRe mRe (CSpec.gamma (toCVal z)).1)
    (h2 : gammaPart true (zivDefaultFuel pIm) z pIm mIm = roundVal pIm mIm (CSpec.gamma (toCVal z)).2) :
    gammaPrecRound z pRe pIm mRe mIm = liftC CSpec.gamma z pRe pIm mRe mIm := by
  unfold gammaPrecRound
  rw [gammaPrecRoundFuel_eq, h1, h2]
  rfl

/-- **Enough fuel gives the correctly rounded `Γ(z)`**, unless a part of the exact value is a rounding boundary. -/
theorem gammaPrecRoundFuel_complete (z : AzComplexBigExpFloat)
    (h1 : ∀ v : ℝ, (CSpec.gamma (toCVal z)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.gamma (toCVal z)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      gammaPrecRoundFuel fuel z pRe pIm mRe mIm = liftC CSpec.gamma z pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := (gammaPart_zivSpec false).complete z pRe mRe h1
  obtain ⟨F2, hF2⟩ := (gammaPart_zivSpec true).complete z pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [gammaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end AzComplexBigExpFloat

end Azurite
