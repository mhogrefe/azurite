/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGamma
public import Azurite.AzComplexBigExpFloat.Equiv.Gamma

@[expose] public section

/-!
# The reciprocal of the complex gamma function: correctness

`CSpec.reciprocalGamma` is `1/Γ` on the values of complex floats, with the special values of `ReciprocalGamma.lean`.

* `reciprocalGammaPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.reciprocalGamma`, or `NaN` if the fuel of
  its loop runs out.
* `reciprocalGammaPart_eq_of_not_isFinite`, `reciprocalGammaPart_im_eq_of_isZero`: no fuel is involved at an argument that is not
  finite, nor in the imaginary part on the real axis.
* `reciprocalGammaPrecRoundFuel_eq_or`, `reciprocalGammaPrecRound_eq_or`: the two parts together.
* `reciprocalGammaUpper_complete`, `reciprocalGammaPart_complete_finite`: enough fuel gives the correctly rounded part unless it is a
  rounding boundary, by the convergence of the enclosure (`crgamBox_conv`).
* `reciprocalGammaPart_zivSpec`: the specification of a part as a `ZivSpec`, with the real axis from the real function;
  `reciprocalGammaPrecRoundFuel_complete`: the two parts together.
-/

namespace Azurite

namespace AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- **`1/Γ` on the values of complex floats**: the real function on the real axis, with the imaginary part `0` where that is defined;
`0` for `Re z = +∞` and a finite imaginary part; undefined if otherwise a part is infinite. -/
noncomputable def reciprocalGamma (v : CVal) : CVal :=
  match v.1, v.2 with
  | some a, some b =>
    if b = 0 then (Spec.reciprocalGamma a, (Spec.reciprocalGamma a).map fun _ => 0)
    else if a = ⊤ ∧ b ≠ ⊤ ∧ b ≠ ⊥ then (some 0, some 0)
    else if a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥ then (none, none)
    else CVal.ofComplex (Complex.Gamma ⟨a.toReal, b.toReal⟩)⁻¹
  | _, _ => (none, none)

theorem reciprocalGamma_none_left (v : Option EReal) : reciprocalGamma (none, v) = (none, none) := rfl

theorem reciprocalGamma_none_right (v : Option EReal) : reciprocalGamma (v, none) = (none, none) := by
  cases v <;> rfl

theorem reciprocalGamma_axis (a : EReal) :
    reciprocalGamma (some a, some 0) = (Spec.reciprocalGamma a, (Spec.reciprocalGamma a).map fun _ => 0) := by
  simp [reciprocalGamma]

theorem reciprocalGamma_top {b : EReal} (hb : b ≠ 0) (h1 : b ≠ ⊤) (h2 : b ≠ ⊥) : reciprocalGamma (some ⊤, some b) = (some 0, some 0) := by
  simp [reciprocalGamma, hb, h1, h2]

theorem reciprocalGamma_inf {a b : EReal} (hb : b ≠ 0) (h : ¬(a = ⊤ ∧ b ≠ ⊤ ∧ b ≠ ⊥)) (h' : a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥) :
    reciprocalGamma (some a, some b) = (none, none) := by
  unfold reciprocalGamma
  simp only []
  rw [ite_eq_right hb, ite_eq_right h, ite_eq_left h']

theorem reciprocalGamma_coe {av bv : ℝ} (hb : bv ≠ 0) :
    reciprocalGamma (some (av : EReal), some (bv : EReal)) = CVal.ofComplex (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
  have h0 : ((bv : ℝ) : EReal) ≠ 0 := by exact_mod_cast hb
  simp [reciprocalGamma, h0]

end CSpec

theorem partC_false_conj (w : ℂ) : partC false ((starRingEnd ℂ) w) = partC false w := by simp [partC]

theorem partC_true_conj (w : ℂ) : partC true ((starRingEnd ℂ) w) = -partC true w := by simp [partC]

/-! ### The upper half plane -/

/-- **A part of `1/Γ(a + ib)` for `b > 0`** is correctly rounded, or `NaN` if the fuel runs out. -/
theorem reciprocalGammaUpperLoop_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaUpperLoop im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal)) ∨
      reciprocalGammaUpperLoop im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun w hw hs => crgamApprox_spec (im := im) ha hb hb0 hw hs) fuel (p + zivGuardBits)
    (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `1/Γ(a + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem reciprocalGammaUpperLoop_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      reciprocalGammaUpperLoop im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := crgamBox_conv ha hb hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w)) (partC im (Complex.Gamma ⟨av, bv⟩)⁻¹) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (crgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (crgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold crgamApprox
    exact firstBracket_isSome (f := fun _ => (crgamBox a b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun w hw hs => crgamApprox_spec (im := im) ha hb hb0 hw hs) f
    (p + zivGuardBits) (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-- **The same with the path next to the integers in front.** -/
theorem reciprocalGammaUpper_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal)) ∨
      reciprocalGammaUpper im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold reciprocalGammaUpper
  split
  · next r hr => exact Or.inl (by simpa only [↓reduceIte] using gamTay?_eq ha hb hr)
  · exact reciprocalGammaUpperLoop_eq_or im fuel ha hb hb0 p mode

/-- **Enough fuel gives the correctly rounded part**, unless the exact part is a rounding boundary. -/
theorem reciprocalGammaUpper_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      reciprocalGammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal)) := by
  obtain ⟨F, hF⟩ := reciprocalGammaUpperLoop_complete im ha hb hb0 p mode hvB
  refine ⟨F, fun fuel hf => ?_⟩
  unfold reciprocalGammaUpper
  split
  · next r hr => simpa only [↓reduceIte] using gamTay?_eq ha hb hr
  · exact hF fuel hf

/-! ### The real axis -/

theorem reciprocalGammaAxisIm_eq (a : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaAxisIm a = roundVal p mode ((a.toVal.bind Spec.reciprocalGamma).map fun _ => 0) := by
  cases a with
  | nan => simp [reciprocalGammaAxisIm, toVal_nan]
  | infinity s =>
    cases s
    · simp only [reciprocalGammaAxisIm, Bool.false_eq_true, ↓reduceIte, toVal_infinity, Option.bind_some, Spec.reciprocalGamma_bot,
        Option.map_none, roundVal_none]
    · simp only [reciprocalGammaAxisIm, ↓reduceIte, toVal_infinity, Option.bind_some, Spec.reciprocalGamma_top, Option.map_some,
        roundVal_zero]
  | zero =>
    simp only [reciprocalGammaAxisIm, toVal_zero, Option.bind_some]
    have h : Spec.reciprocalGamma (0 : EReal) = some (((Real.Gamma 0)⁻¹ : ℝ) : EReal) := by
      rw [← EReal.coe_zero]; exact Spec.reciprocalGamma_coe 0
    rw [h, Option.map_some, roundVal_zero]
  | finite s e q m hv =>
    simp only [reciprocalGammaAxisIm, toVal_finite, Option.bind_some]
    rw [Spec.reciprocalGamma_coe, Option.map_some, roundVal_zero]

/-! ### The parts -/

/-- The facts about an argument that is not `NaN`. -/
theorem exists_cval_of_not_isNaN {z : AzComplexBigExpFloat} (hnan : ¬ z.isNaN = true) :
    ∃ a b : EReal, z.re.toVal = some a ∧ z.im.toVal = some b ∧ toCVal z = (some a, some b) := by
  have hnan' : z.re.toVal ≠ none ∧ z.im.toVal ≠ none := by
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    exact not_or.mp hnan
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hnan'.1
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnan'.2
  exact ⟨a, b, ha, hb, by unfold toCVal; rw [ha, hb]⟩

/-- The value at an argument that is not finite, off the real axis: `0` for `Re z = +∞` and a finite imaginary part, else undefined. -/
theorem reciprocalGamma_cval_infinite {z : AzComplexBigExpFloat} (hnan : ¬ z.isNaN = true) (h0 : z.im.isZero = false)
    (hz : z.isFinite = false) :
    CSpec.reciprocalGamma (toCVal z) = if (isPosInf z.re && z.im.isFinite) = true then (some 0, some 0) else (none, none) := by
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  have hb0 : b ≠ 0 := fun hc => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hb, hc])
    rw [h0] at this
    exact Bool.noConfusion this
  rw [hcv]
  by_cases hinf : (isPosInf z.re && z.im.isFinite) = true
  · rw [ite_eq_left hinf]
    rw [Bool.and_eq_true] at hinf
    have hat : a = ⊤ := by
      have := (isPosInf_iff z.re).mp hinf.1
      rw [ha] at this
      exact Option.some.inj this
    have hbv := toVal_of_isFinite hinf.2
    rw [hb, Option.some.injEq] at hbv
    rw [hat, CSpec.reciprocalGamma_top hb0 (by rw [hbv]; exact EReal.coe_ne_top _) (by rw [hbv]; exact EReal.coe_ne_bot _)]
  · rw [ite_eq_right hinf]
    have hfin : ¬(z.re.isFinite = true ∧ z.im.isFinite = true) := fun hc => by
      rw [(isFinite_iff z).mpr hc] at hz
      exact Bool.noConfusion hz
    by_cases hbf : z.im.isFinite = true
    · have hbv := toVal_of_isFinite hbf
      rw [hb, Option.some.injEq] at hbv
      have hat : a ≠ ⊤ := fun hc => hinf (by rw [Bool.and_eq_true]; exact ⟨(isPosInf_iff z.re).mpr (by rw [ha, hc]), hbf⟩)
      have hab : a = ⊥ := by
        have hre : z.re.isFinite = false := by
          rw [Bool.eq_false_iff]; exact fun hc => hfin ⟨hc, hbf⟩
        rcases toVal_of_isFinite_false hre with h1 | h1 | h1
        · rw [ha] at h1; exact absurd h1 (by simp)
        · rw [ha] at h1; exact absurd (Option.some.inj h1) hat
        · rw [ha] at h1; exact Option.some.inj h1
      exact CSpec.reciprocalGamma_inf hb0 (fun hc => hat hc.1) (Or.inr (Or.inl hab))
    · have hbt : b = ⊤ ∨ b = ⊥ := by
        rcases toVal_of_isFinite_false (by simpa using hbf) with h1 | h1 | h1
        · rw [hb] at h1; exact absurd h1 (by simp)
        · rw [hb] at h1; exact Or.inl (Option.some.inj h1)
        · rw [hb] at h1; exact Or.inr (Option.some.inj h1)
      exact CSpec.reciprocalGamma_inf hb0 (fun hc => by rcases hbt with h | h; exact hc.2.1 h; exact hc.2.2 h)
        (by rcases hbt with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))

/-- At an argument that is not finite a part is the rounded value at every fuel, unless the argument is real. -/
theorem reciprocalGammaPart_eq_of_not_isFinite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hz : z.isFinite = false)
    (h0 : z.im.isZero = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.reciprocalGamma (toCVal z))) := by
  unfold reciprocalGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h | h
    · rw [h, CSpec.reciprocalGamma_none_left]; cases im <;> rfl
    · rw [h, CSpec.reciprocalGamma_none_right]; cases im <;> rfl
  rw [ite_eq_right hnan, ite_eq_right (by simp [h0]), reciprocalGamma_cval_infinite hnan h0 hz]
  by_cases hinf : (isPosInf z.re && z.im.isFinite) = true
  · rw [ite_eq_left hinf, ite_eq_left hinf]
    cases im <;> simp [partV]
  · rw [ite_eq_right hinf, ite_eq_right hinf, ite_eq_left (by simp [hz])]
    cases im <;> rfl

/-- **A part of `1/Γ(z)` is the correctly rounded part of `CSpec.reciprocalGamma`, or `NaN` if the fuel runs out.** -/
theorem reciprocalGammaPart_eq_or (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.reciprocalGamma (toCVal z))) ∨
      reciprocalGammaPart im fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases hnan : z.isNaN = true
  · right
    unfold reciprocalGammaPart
    rw [ite_eq_left hnan]
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  by_cases hz : z.im.isZero = true
  · unfold reciprocalGammaPart
    rw [ite_eq_right hnan, ite_eq_left hz]
    have hb0 : b = 0 := by
      have := (isZero_iff_toVal z.im).mp hz
      rw [hb] at this
      exact Option.some.inj this
    rw [hcv, hb0, CSpec.reciprocalGamma_axis]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, partV]
      rcases AzBigExpFloat.reciprocalGammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
      · left; rw [h, liftVal, ha, Option.bind_some]
      · exact Or.inr h.1
    · left
      simp only [↓reduceIte, partV]
      rw [reciprocalGammaAxisIm_eq z.re p mode, ha, Option.bind_some]
  have hz' : z.im.isZero = false := by simpa using hz
  by_cases hfin : z.isFinite = true
  swap
  · exact Or.inl (reciprocalGammaPart_eq_of_not_isFinite im fuel (by simpa using hfin) hz' p mode)
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hfin
  have hinf : (isPosInf z.re && z.im.isFinite) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true] at h
    have := (isPosInf_iff z.re).mp h.1
    rw [toVal_of_isFinite hf1, Option.some.injEq] at this
    exact EReal.coe_ne_top _ this
  unfold reciprocalGammaPart
  rw [ite_eq_right hnan, ite_eq_right hz, hinf, ite_eq_right (by simp), ite_eq_right (by simp [hfin])]
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => hz ((isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl))
  have hcv' : toCVal z = (some (av : EReal), some (bv : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv', CSpec.reciprocalGamma_coe hbv0]
  have hpart : partV im (CVal.ofComplex (Complex.Gamma ⟨av, bv⟩)⁻¹) = some ((partC im (Complex.Gamma ⟨av, bv⟩)⁻¹ : ℝ) : EReal) := by
    cases im <;> rfl
  rw [hpart]
  by_cases hneg : z.im.isNegative = true
  · rw [ite_eq_left hneg]
    have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (Complex.Gamma ⟨av, -bv⟩)⁻¹ = (starRingEnd ℂ) (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
      rw [map_inv₀, ← Complex.Gamma_conj]; rfl
    have hup := fun (im' : Bool) (mode' : RoundingMode) =>
      reciprocalGammaUpper_eq_or im' fuel hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode'
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hup false mode with h | h
      · left
        rw [h, hconj, partC_false_conj]
      · exact Or.inr h
    · simp only [↓reduceIte]
      rcases hup true (-mode) with h | h
      · left
        rw [h, hconj]
        rw [partC_true_conj]
        have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨av, bv⟩)⁻¹)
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
    exact reciprocalGammaUpper_eq_or im fuel hav hbv hbpos p mode

/-- The imaginary part on the real axis involves no fuel. -/
theorem reciprocalGammaPart_im_eq_of_isZero (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    reciprocalGammaPart true fuel z p mode = roundVal p mode (partV true (CSpec.reciprocalGamma (toCVal z))) := by
  unfold reciprocalGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h1 | h1
    · rw [h1, CSpec.reciprocalGamma_none_left]; rfl
    · rw [h1, CSpec.reciprocalGamma_none_right]; rfl
  · rw [ite_eq_right hnan, ite_eq_left h0]
    simp only [↓reduceIte]
    obtain ⟨a, b, ha, -, -⟩ := exists_cval_of_not_isNaN hnan
    have hb := (isZero_iff_toVal z.im).mp h0
    unfold toCVal
    rw [ha, hb, CSpec.reciprocalGamma_axis]
    simp only [partV, ↓reduceIte]
    rw [reciprocalGammaAxisIm_eq z.re p mode, ha, Option.bind_some]

/-! ### Completeness -/

/-- A part of `1/Γ` at a finite argument off the real axis. -/
theorem reciprocalGammaPart_finite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hf : z.isFinite = true)
    (h0 : z.im.isZero = false) (p : ℕ) (mode : RoundingMode) :
    reciprocalGammaPart im fuel z p mode = if z.im.isNegative then
        (if im then negRounded (reciprocalGammaUpper true fuel z.re (-z.im) p (-mode))
          else reciprocalGammaUpper false fuel z.re (-z.im) p mode)
      else reciprocalGammaUpper im fuel z.re z.im p mode := by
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
  unfold reciprocalGammaPart
  rw [hnan, h0, hinf, hf]
  rfl

/-- The value of a part at a finite argument off the real axis. -/
theorem reciprocalGamma_partV_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false) :
    partV im (CSpec.reciprocalGamma (toCVal z)) = some ((partC im (Complex.Gamma ⟨fval z.re, fval z.im⟩)⁻¹ : ℝ) : EReal) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  have hbv0 : fval z.im ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  have hcv : toCVal z = (some ((fval z.re : ℝ) : EReal), some ((fval z.im : ℝ) : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv, CSpec.reciprocalGamma_coe hbv0]
  cases im <;> rfl

/-- **Enough fuel gives the correctly rounded part of `1/Γ(z)`** at a finite `z` off the real axis, unless the exact part is a rounding
boundary. -/
theorem reciprocalGammaPart_complete_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false)
    (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ((partC im (Complex.Gamma ⟨fval z.re, fval z.im⟩)⁻¹ : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      reciprocalGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.reciprocalGamma (toCVal z))) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  rw [reciprocalGamma_partV_finite im hf h0]
  by_cases hneg : z.im.isNegative = true
  · have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (Complex.Gamma ⟨av, -bv⟩)⁻¹ = (starRingEnd ℂ) (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
      rw [map_inv₀, ← Complex.Gamma_conj]; rfl
    cases im
    · have e : partC false (Complex.Gamma ⟨av, -bv⟩)⁻¹ = partC false (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
        rw [hconj, partC_false_conj]
      obtain ⟨F, hF⟩ := reciprocalGammaUpper_complete false hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode
        (by rw [e]; exact hB)
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [reciprocalGammaPart_finite false fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      rfl
    · have e : partC true (Complex.Gamma ⟨av, -bv⟩)⁻¹ = -partC true (Complex.Gamma ⟨av, bv⟩)⁻¹ := by
        rw [hconj, partC_true_conj]
      have hB' : ((partC true (Complex.Gamma ⟨av, -bv⟩)⁻¹ : ℝ) : EReal) ∉ floatSet (p + 1) := fun h => by
        have := floatSet_neg_mem (p + 1) h
        rw [e, EReal.coe_neg, neg_neg] at this
        exact hB this
      obtain ⟨F, hF⟩ := reciprocalGammaUpper_complete true hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p (-mode) hB'
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [reciprocalGammaPart_finite true fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨av, bv⟩)⁻¹)
      rw [neg_neg] at hn
      rw [hn]
      rfl
  · have hbpos : 0 < bv := by
      have h1 : ¬ ((bv : ℝ) : EReal) < 0 := fun h => hneg ((isNegative_iff hbv).mpr h)
      have h2 : ¬ bv < 0 := fun h => h1 (by exact_mod_cast h)
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbv0)
    obtain ⟨F, hF⟩ := reciprocalGammaUpper_complete im hav hbv hbpos p mode hB
    refine ⟨F, fun fuel hfuel => ?_⟩
    rw [reciprocalGammaPart_finite im fuel hf h0, ite_eq_right hneg, hF fuel hfuel]

/-- The real part on the real axis is the real function. -/
theorem reciprocalGammaPart_re_axis (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : reciprocalGammaPart false fuel z p mode = AzBigExpFloat.reciprocalGammaPrecRoundFuel fuel z.re p mode := by
  unfold reciprocalGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    have hre : z.re.toVal = none := by
      rcases hnan with h | h
      · exact h
      · rw [(isZero_iff_toVal z.im).mp h0] at h; exact absurd h (by simp)
    rcases AzBigExpFloat.reciprocalGammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
    · rw [h, liftVal, hre]; rfl
    · exact h.1.symm
  · rw [ite_eq_right hnan, ite_eq_left h0]
    rfl

/-- The value of the real part on the real axis. -/
theorem reciprocalGamma_partV_re_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) :
    partV false (CSpec.reciprocalGamma (toCVal z)) = z.re.toVal.bind Spec.reciprocalGamma := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal
  rw [hb]
  cases ha : z.re.toVal with
  | none => rw [CSpec.reciprocalGamma_none_left]; rfl
  | some a => rw [CSpec.reciprocalGamma_axis]; rfl

/-- The value of the imaginary part on the real axis is `0` or undefined. -/
theorem reciprocalGamma_partV_im_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (v : ℝ)
    (h : partV true (CSpec.reciprocalGamma (toCVal z)) = some (v : EReal)) : v = 0 := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal at h
  rw [hb] at h
  cases ha : z.re.toVal with
  | none => rw [ha, CSpec.reciprocalGamma_none_left] at h; exact absurd h (by simp [partV])
  | some a =>
    rw [ha, CSpec.reciprocalGamma_axis] at h
    cases hg : Spec.reciprocalGamma a with
    | none => rw [hg] at h; exact absurd h (by simp [partV])
    | some c =>
      rw [hg] at h
      have : ((0 : ℝ) : EReal) = (v : EReal) := by simpa [partV] using h
      exact (EReal.coe_eq_coe_iff.mp this).symm

/-- The value of a part at an argument that is not finite, off the real axis, is `0` or undefined. -/
theorem reciprocalGamma_partV_infinite (im : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = false) (h0 : z.im.isZero = false)
    (v : ℝ) (h : partV im (CSpec.reciprocalGamma (toCVal z)) = some (v : EReal)) : v = 0 := by
  by_cases hnan : z.isNaN = true
  · unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal at h
    rcases hnan with hc | hc
    · rw [hc, CSpec.reciprocalGamma_none_left] at h; cases im <;> exact absurd h (by simp [partV])
    · rw [hc, CSpec.reciprocalGamma_none_right] at h; cases im <;> exact absurd h (by simp [partV])
  rw [reciprocalGamma_cval_infinite hnan h0 hz] at h
  by_cases hinf : (isPosInf z.re && z.im.isFinite) = true
  · rw [ite_eq_left hinf] at h
    have : ((0 : ℝ) : EReal) = (v : EReal) := by cases im <;> simpa [partV] using h
    exact (EReal.coe_eq_coe_iff.mp this).symm
  · rw [ite_eq_right hinf] at h
    cases im <;> exact absurd h (by simp [partV])

/-- **The specification of a part of `1/Γ(z)`** (`ZivSpec`): sound at every fuel; complete in the limit of the fuel wherever the value
is no rounding boundary; and correct at every fuel at the arguments that are not finite, for the imaginary part on the real axis, and
for the real part on the real axis where the real function is (integers and quarter-integers). -/
theorem reciprocalGammaPart_zivSpec (im : Bool) :
    ZivSpec (fun z : AzComplexBigExpFloat => partV im (CSpec.reciprocalGamma (toCVal z))) (reciprocalGammaPart im)
      {z | (z.im.isZero = false ∧ z.isFinite = false) ∨
        (z.im.isZero = true ∧ (im = true ∨ ∀ v : ℝ, z.re.toVal = some (v : EReal) → ∃ n : ℤ, v = n ∧ n ≤ 3))}
      {z | z.im.isZero = true ∧ im = false ∧
        (AzBigExpFloat.gammaSpecial z.re = true ∨ ∃ n : ℤ, 4 ≤ n ∧ z.re.toVal = some (((n : ℝ) : ℝ) : EReal))} where
  sound := fun fuel z p _ mode => reciprocalGammaPart_eq_or im fuel z p mode
  complete := fun z p _ mode hB => by
    by_cases h0 : z.im.isZero = true
    · cases im
      · obtain ⟨F, hF⟩ := AzBigExpFloat.reciprocalGammaPrecRoundFuel_zivSpec.complete z.re p mode (by
          rw [← reciprocalGamma_partV_re_axis h0]; exact hB)
        exact ⟨F, fun fuel hfuel => by rw [reciprocalGammaPart_re_axis fuel h0, hF fuel hfuel, reciprocalGamma_partV_re_axis h0]⟩
      · exact ⟨0, fun fuel _ => reciprocalGammaPart_im_eq_of_isZero fuel h0 p mode⟩
    · have h0' : z.im.isZero = false := by simpa using h0
      by_cases hf : z.isFinite = true
      · exact reciprocalGammaPart_complete_finite im hf h0' p mode (hB _ (reciprocalGamma_partV_finite im hf h0'))
      · exact ⟨0, fun fuel _ => reciprocalGammaPart_eq_of_not_isFinite im fuel (by simpa using hf) h0' p mode⟩
  dyadic := fun z hz v hv => by
    rcases hz with ⟨h0, hf⟩ | ⟨h0, h⟩
    · rw [reciprocalGamma_partV_infinite im hf h0 v hv]; exact isDyadic_zero
    · cases im
      · rw [reciprocalGamma_partV_re_axis h0] at hv
        exact AzBigExpFloat.reciprocalGammaPrecRoundFuel_zivSpec.dyadic z.re (h.resolve_left (by simp)) v hv
      · rw [reciprocalGamma_partV_im_axis h0 v hv]; exact isDyadic_zero
  nondyadic := fun z hz => by
    obtain ⟨h0, rfl, hs⟩ := hz
    rw [reciprocalGamma_partV_re_axis h0]
    exact AzBigExpFloat.reciprocalGammaPrecRoundFuel_zivSpec.nondyadic z.re hs
  correct := fun z hz fuel p _ mode => by
    rcases hz with (⟨h0, hf⟩ | ⟨h0, h⟩) | ⟨h0, rfl, hs⟩
    · exact reciprocalGammaPart_eq_of_not_isFinite im fuel hf h0 p mode
    · cases im
      · rw [reciprocalGammaPart_re_axis fuel h0, reciprocalGamma_partV_re_axis h0]
        exact AzBigExpFloat.reciprocalGammaPrecRoundFuel_zivSpec.correct z.re (Or.inl (h.resolve_left (by simp))) fuel p mode
      · exact reciprocalGammaPart_im_eq_of_isZero fuel h0 p mode
    · rw [reciprocalGammaPart_re_axis fuel h0, reciprocalGamma_partV_re_axis h0]
      exact AzBigExpFloat.reciprocalGammaPrecRoundFuel_zivSpec.correct z.re (Or.inr hs) fuel p mode

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem reciprocalGammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (reciprocalGammaPart false fuel.1 z pRe mRe) (reciprocalGammaPart true fuel.2 z pIm mIm) := by
  unfold reciprocalGammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`1/Γ(z)` with explicit fuel**: each part is the correctly rounded part of `CSpec.reciprocalGamma`, or `NaN` if its fuel runs
out. -/
theorem reciprocalGammaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    (((reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.reciprocalGamma (toCVal z)).1 ∨
      ((reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.reciprocalGamma (toCVal z)).2 ∨
      ((reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [reciprocalGammaPrecRoundFuel_eq]
  exact ⟨reciprocalGammaPart_eq_or false fuel.1 z pRe mRe, reciprocalGammaPart_eq_or true fuel.2 z pIm mIm⟩

/-- **`1/Γ(z)`**: each part is the correctly rounded part of `CSpec.reciprocalGamma`, or `NaN` if its fuel runs out. -/
theorem reciprocalGammaPrecRound_eq_or (z : AzComplexBigExpFloat) :
    (((reciprocalGammaPrecRound z pRe pIm mRe mIm).1.re, (reciprocalGammaPrecRound z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.reciprocalGamma (toCVal z)).1 ∨
      ((reciprocalGammaPrecRound z pRe pIm mRe mIm).1.re, (reciprocalGammaPrecRound z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((reciprocalGammaPrecRound z pRe pIm mRe mIm).1.im, (reciprocalGammaPrecRound z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.reciprocalGamma (toCVal z)).2 ∨
      ((reciprocalGammaPrecRound z pRe pIm mRe mIm).1.im, (reciprocalGammaPrecRound z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) :=
  reciprocalGammaPrecRoundFuel_eq_or pRe pIm mRe mIm _ z

/-- **When no fuel runs out, `1/Γ(z)` is the lift of `CSpec.reciprocalGamma`.** -/
theorem reciprocalGammaPrecRound_eq_liftC {z : AzComplexBigExpFloat}
    (h1 : reciprocalGammaPart false (zivDefaultFuel pRe) z pRe mRe = roundVal pRe mRe (CSpec.reciprocalGamma (toCVal z)).1)
    (h2 : reciprocalGammaPart true (zivDefaultFuel pIm) z pIm mIm = roundVal pIm mIm (CSpec.reciprocalGamma (toCVal z)).2) :
    reciprocalGammaPrecRound z pRe pIm mRe mIm = liftC CSpec.reciprocalGamma z pRe pIm mRe mIm := by
  unfold reciprocalGammaPrecRound
  rw [reciprocalGammaPrecRoundFuel_eq, h1, h2]
  rfl

/-- **Enough fuel gives the correctly rounded `1/Γ(z)`**, unless a part of the exact value is a rounding boundary. -/
theorem reciprocalGammaPrecRoundFuel_complete (z : AzComplexBigExpFloat)
    (h1 : ∀ v : ℝ, (CSpec.reciprocalGamma (toCVal z)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.reciprocalGamma (toCVal z)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      reciprocalGammaPrecRoundFuel fuel z pRe pIm mRe mIm = liftC CSpec.reciprocalGamma z pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := (reciprocalGammaPart_zivSpec false).complete z pRe mRe h1
  obtain ⟨F2, hF2⟩ := (reciprocalGammaPart_zivSpec true).complete z pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [reciprocalGammaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end AzComplexBigExpFloat

end Azurite
