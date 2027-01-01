/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGamma
public import Azurite.AzComplexBigExpFloat.LnGammaConv
public import Azurite.AzComplexBigExpFloat.Equiv.ReciprocalGamma
public import Azurite.AzBigExpFloat.Equiv.LnGamma

@[expose] public section

/-!
# The logarithm of the complex gamma function: correctness

`CSpec.lnGamma` is the principal branch `CGamma.logGamma` of `ln Γ` on the values of complex floats, with the special values of
`LnGamma.lean`.

* `lnGammaPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if the fuel of its loop runs
  out.
* `lnGammaPart_eq_of_not_isFinite`, `lnGammaPart_im_eq_of_isZero`: no fuel is involved at an argument that is not finite, nor in the
  imaginary part on the real axis (`0`, or `π ⌊x⌋` by a certified loop).
* `lnGammaPrecRoundFuel_eq_or`, `lnGammaPrecRound_eq_or`, `lnAbsGammaPrecRoundFuel_eq_or`, `lnAbsGammaPrecRound_eq_or`: the functions.
* `lnGammaUpper_complete`, `lnGammaPart_complete_finite`: enough fuel gives the correctly rounded part unless it is a rounding
  boundary, by the convergence of the enclosure (`clgamBox_conv`).
* `lnGammaPart_zivSpec`: the specification of a part as a `ZivSpec`, with the real part on the real axis from the real function;
  `lnGammaPrecRoundFuel_complete`, `lnAbsGammaPrecRoundFuel_complete`.
-/

namespace Azurite

namespace AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- The imaginary part of `ln Γ` on the real axis: `0` to the right of `0`, `π ⌊x⌋` between two poles (the limit from above), undefined
at the poles and at `−∞`. -/
noncomputable def lnGammaAxisIm (a : EReal) : Option EReal :=
  if a = ⊤ then some 0
  else if a = ⊥ then none
  else if 0 < a.toReal then some 0
  else if ∃ k : ℤ, a.toReal = k then none
  else some ((Real.pi * ⌊a.toReal⌋ : ℝ) : EReal)

open Classical in
/-- `ln Γ` at an argument off the real axis with an infinite part: `−∞ ± ∞ i` for an infinite imaginary part and a finite real part,
`+∞ ± ∞ i` and `−∞ ∓ ∞ i` for `Re z = ±∞` and a finite imaginary part, undefined for two infinite parts. -/
noncomputable def lnGammaInf (a b : EReal) : CVal :=
  if a ≠ ⊤ ∧ a ≠ ⊥ then (some ⊥, some b)
  else if b ≠ ⊤ ∧ b ≠ ⊥ then
    if a = ⊤ then (some ⊤, some (if b < 0 then ⊥ else ⊤)) else (some ⊥, some (if b < 0 then ⊤ else ⊥))
  else (none, none)

open Classical in
/-- **The principal branch of `ln Γ` on the values of complex floats**: on the real axis the real part is the real `ln |Γ|` and the
imaginary part `lnGammaAxisIm`; `CGamma.logGamma` at the other finite arguments; `lnGammaInf` if a part is infinite. -/
noncomputable def lnGamma (v : CVal) : CVal :=
  match v.1, v.2 with
  | some a, some b =>
    if b = 0 then (Spec.lnAbsGamma a, lnGammaAxisIm a)
    else if a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥ then CVal.ofComplex (CGamma.logGamma ⟨a.toReal, b.toReal⟩)
    else lnGammaInf a b
  | _, _ => (none, none)

theorem lnGamma_none_left (v : Option EReal) : lnGamma (none, v) = (none, none) := rfl

theorem lnGamma_none_right (v : Option EReal) : lnGamma (v, none) = (none, none) := by
  cases v <;> rfl

theorem lnGamma_axis (a : EReal) : lnGamma (some a, some 0) = (Spec.lnAbsGamma a, lnGammaAxisIm a) := by
  simp [lnGamma]

theorem lnGamma_inf {a b : EReal} (hb : b ≠ 0) (h : ¬(a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥)) :
    lnGamma (some a, some b) = lnGammaInf a b := by
  unfold lnGamma
  simp only []
  rw [ite_eq_right hb, ite_eq_right h]

theorem lnGamma_coe {av bv : ℝ} (hb : bv ≠ 0) :
    lnGamma (some (av : EReal), some (bv : EReal)) = CVal.ofComplex (CGamma.logGamma ⟨av, bv⟩) := by
  have h0 : ((bv : ℝ) : EReal) ≠ 0 := by exact_mod_cast hb
  simp [lnGamma, h0]

/-- The value at an argument with an infinite part is no real number. -/
theorem lnGammaInf_ne_coe (im : Bool) {a b : EReal} (h : ¬(a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥)) (v : ℝ) :
    partV im (lnGammaInf a b) ≠ some (v : EReal) := by
  unfold lnGammaInf
  by_cases h1 : a ≠ ⊤ ∧ a ≠ ⊥
  · rw [ite_eq_left h1]
    cases im
    · simp [partV]
    · simp only [partV, ↓reduceIte]
      intro hc
      exact h ⟨h1.1, h1.2, by rw [Option.some.inj hc]; exact EReal.coe_ne_top v, by rw [Option.some.inj hc]; exact EReal.coe_ne_bot v⟩
  · rw [ite_eq_right h1]
    by_cases h2 : b ≠ ⊤ ∧ b ≠ ⊥
    · rw [ite_eq_left h2]
      by_cases h3 : a = ⊤
      · rw [ite_eq_left h3]
        cases im
        · simp [partV]
        · by_cases h4 : b < 0 <;> simp [partV, h4]
      · rw [ite_eq_right h3]
        cases im
        · simp [partV]
        · by_cases h4 : b < 0 <;> simp [partV, h4]
    · rw [ite_eq_right h2]
      cases im <;> simp [partV]

end CSpec

/-! ### The upper half plane -/

/-- **A part of `ln Γ(a + ib)` for `b > 0`** is correctly rounded, or `NaN` if the fuel runs out. -/
theorem lnGammaUpper_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (CGamma.logGamma ⟨av, bv⟩) : ℝ) : EReal)) ∨
      lnGammaUpper im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun w hw hs => clgamApprox_spec (im := im) ha hb hb0 hw hs) fuel (p + zivGuardBits)
    (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `ln Γ(a + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem lnGammaUpper_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (CGamma.logGamma ⟨av, bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnGammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (CGamma.logGamma ⟨av, bv⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := clgamBox_conv ha hb hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w)) (partC im (CGamma.logGamma ⟨av, bv⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (clgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (clgamApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold clgamApprox
    exact firstBracket_isSome (f := fun _ => (clgamBox a b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun w hw hs => clgamApprox_spec (im := im) ha hb hb0 hw hs) f
    (p + zivGuardBits) (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-! ### The real axis -/

/-- The floor of a negative float that is no integer. -/
theorem floor_eq_trunc_sub_one {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal)) (hneg : xv < 0)
    (hint : ¬ ∃ k : ℤ, xv = k) : ⌊xv⌋ = (truncToAzInt x - 1).toInt := by
  obtain ⟨t1, t2⟩ := truncToAzInt_spec hx
  have h1 := abs_lt.mp t1
  rw [abs_of_neg hneg] at t2
  have h2 := (abs_le.mp t2).1
  have hne : ((truncToAzInt x).toInt : ℝ) ≠ xv := fun h => hint ⟨_, h.symm⟩
  have h3 : xv < ((truncToAzInt x).toInt : ℝ) := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  rw [AzInt.toInt_sub, AzInt.toInt_one, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

theorem lnGammaAxisIm_eq (a : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaAxisIm a p mode = roundVal p mode (a.toVal.bind CSpec.lnGammaAxisIm) := by
  cases a with
  | nan => simp [lnGammaAxisIm, toVal_nan]
  | infinity s =>
    cases s
    · simp [lnGammaAxisIm, toVal_infinity, CSpec.lnGammaAxisIm]
    · simp [lnGammaAxisIm, toVal_infinity, CSpec.lnGammaAxisIm]
  | zero =>
    simp only [lnGammaAxisIm, toVal_zero, Option.bind_some]
    have h : CSpec.lnGammaAxisIm (0 : EReal) = none := by
      unfold CSpec.lnGammaAxisIm
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨0, by simp⟩]
    rw [h, roundVal_none]
  | finite s e q m hv =>
    simp only [lnGammaAxisIm, toVal_finite, Option.bind_some]
    unfold CSpec.lnGammaAxisIm
    rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _), EReal.toReal_coe]
    cases s
    · have hneg := finiteVal_false_neg e hv
      rw [ite_eq_right (by simp), ite_eq_right (not_lt.mpr hneg.le)]
      by_cases hi : isInteger (finite false e q m hv) = true
      · rw [ite_eq_left hi, ite_eq_left ((isInteger_finite false e hv).mp hi), roundVal_none]
      · have hni : ¬ ∃ k : ℤ, finiteVal false e m = k := fun hk => hi ((isInteger_finite false e hv).mpr hk)
        rw [ite_eq_right hi, ite_eq_right hni, piIntPrecRound_eq,
          floor_eq_trunc_sub_one (toVal_finite false e q m hv) hneg hni]
    · rw [ite_eq_left rfl, ite_eq_left (finiteVal_true_pos e hv), roundVal_zero]

/-! ### An infinite part -/

theorem isFinite_iff_ne {x : AzBigExpFloat} {a : EReal} (hx : x.toVal = some a) : x.isFinite = true ↔ a ≠ ⊤ ∧ a ≠ ⊥ := by
  constructor
  · intro h
    have := toVal_of_isFinite h
    rw [hx, Option.some.injEq] at this
    rw [this]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · intro h
    by_contra hc
    rcases toVal_of_isFinite_false (by simpa using hc) with h1 | h1 | h1
    · rw [hx] at h1; exact absurd h1 (by simp)
    · rw [hx] at h1; exact h.1 (Option.some.inj h1)
    · rw [hx] at h1; exact h.2 (Option.some.inj h1)

/-- **The parts of `ln Γ` at an argument off the real axis with an infinite part.** -/
theorem lnGammaInf_eq (im : Bool) {z : AzComplexBigExpFloat} {a b : EReal} (ha : z.re.toVal = some a) (hb : z.im.toVal = some b)
    (hz : z.isFinite = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaInf im z = roundVal p mode (partV im (CSpec.lnGammaInf a b)) := by
  have hfa := isFinite_iff_ne ha
  have hfb := isFinite_iff_ne hb
  have hneg := isNegative_iff hb
  have hnegb : (!z.im.isNegative) = true ↔ ¬ b < 0 := by
    rw [← hneg]; cases z.im.isNegative <;> simp
  unfold lnGammaInf CSpec.lnGammaInf
  by_cases h1 : z.re.isFinite = true
  · rw [ite_eq_left h1, ite_eq_left (hfa.mp h1)]
    have hbf : ¬(b ≠ ⊤ ∧ b ≠ ⊥) := fun hc => by
      rw [(isFinite_iff z).mpr ⟨h1, hfb.mpr hc⟩] at hz
      exact Bool.noConfusion hz
    cases im
    · simp [partV]
    · simp only [partV, ↓reduceIte]
      by_cases hbt : b = ⊤
      · have : (!z.im.isNegative) = true := hnegb.mpr (by rw [hbt]; simp)
        rw [this, hbt, roundVal_top]
      · have hbb : b = ⊥ := by
          by_contra hc
          exact hbf ⟨hbt, hc⟩
        have : (!z.im.isNegative) = false :=
          Bool.eq_false_iff.mpr fun hc => hnegb.mp hc (by rw [hbb]; exact EReal.bot_lt_zero)
        rw [this, hbb, roundVal_bot]
  · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 (hfa.mpr hc))]
    by_cases h2 : z.im.isFinite = true
    · rw [ite_eq_left h2, ite_eq_left (hfb.mp h2)]
      have hpi : isPosInf z.re = true ↔ a = ⊤ := by
        rw [isPosInf_iff, ha, Option.some.injEq]
      by_cases h3 : isPosInf z.re = true
      · rw [ite_eq_left h3, ite_eq_left (hpi.mp h3)]
        cases im
        · simp [partV]
        · simp only [partV, ↓reduceIte]
          by_cases h4 : b < 0
          · have : (!z.im.isNegative) = false := Bool.eq_false_iff.mpr fun hc => hnegb.mp hc h4
            rw [this, ite_eq_left h4, roundVal_bot]
          · rw [hnegb.mpr h4, ite_eq_right h4, roundVal_top]
      · rw [ite_eq_right h3, ite_eq_right (fun hc => h3 (hpi.mpr hc))]
        cases im
        · simp [partV]
        · simp only [partV, ↓reduceIte]
          by_cases h4 : b < 0
          · rw [hneg.mpr h4, ite_eq_left h4, roundVal_top]
          · have : z.im.isNegative = false := Bool.eq_false_iff.mpr fun hc => h4 (hneg.mp hc)
            rw [this, ite_eq_right h4, roundVal_bot]
    · rw [ite_eq_right h2, ite_eq_right (fun hc => h2 (hfb.mpr hc))]
      cases im <;> rfl

/-! ### The parts -/

theorem not_all_finite_of_isFinite_false {z : AzComplexBigExpFloat} {a b : EReal} (ha : z.re.toVal = some a) (hb : z.im.toVal = some b)
    (hz : z.isFinite = false) : ¬(a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥) := fun hc => by
  rw [(isFinite_iff z).mpr ⟨(isFinite_iff_ne ha).mpr ⟨hc.1, hc.2.1⟩, (isFinite_iff_ne hb).mpr hc.2.2⟩] at hz
  exact Bool.noConfusion hz

theorem ne_zero_of_isZero_false {x : AzBigExpFloat} {b : EReal} (hb : x.toVal = some b) (h0 : x.isZero = false) : b ≠ 0 := fun hc => by
  have := (isZero_iff_toVal x).mpr (by rw [hb, hc])
  rw [h0] at this
  exact Bool.noConfusion this

/-- At an argument that is not finite a part is the rounded value at every fuel, unless the argument is real. -/
theorem lnGammaPart_eq_of_not_isFinite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hz : z.isFinite = false)
    (h0 : z.im.isZero = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.lnGamma (toCVal z))) := by
  unfold lnGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h | h
    · rw [h, CSpec.lnGamma_none_left]; cases im <;> rfl
    · rw [h, CSpec.lnGamma_none_right]; cases im <;> rfl
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  rw [ite_eq_right hnan, ite_eq_right (by simp [h0]), ite_eq_left (by simp [hz]), hcv,
    CSpec.lnGamma_inf (ne_zero_of_isZero_false hb h0) (not_all_finite_of_isFinite_false ha hb hz)]
  exact lnGammaInf_eq im ha hb hz p mode

/-- **A part of `ln Γ(z)` is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if the fuel runs out.** -/
theorem lnGammaPart_eq_or (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.lnGamma (toCVal z))) ∨
      lnGammaPart im fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases hnan : z.isNaN = true
  · right
    unfold lnGammaPart
    rw [ite_eq_left hnan]
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  by_cases hz : z.im.isZero = true
  · unfold lnGammaPart
    rw [ite_eq_right hnan, ite_eq_left hz]
    have hb0 : b = 0 := by
      have := (isZero_iff_toVal z.im).mp hz
      rw [hb] at this
      exact Option.some.inj this
    rw [hcv, hb0, CSpec.lnGamma_axis]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, partV]
      rcases AzBigExpFloat.lnAbsGammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
      · left; rw [h, liftVal, ha, Option.bind_some]
      · exact Or.inr h.1
    · left
      simp only [↓reduceIte, partV]
      rw [lnGammaAxisIm_eq z.re p mode, ha, Option.bind_some]
  have hz' : z.im.isZero = false := by simpa using hz
  by_cases hfin : z.isFinite = true
  swap
  · exact Or.inl (lnGammaPart_eq_of_not_isFinite im fuel (by simpa using hfin) hz' p mode)
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hfin
  unfold lnGammaPart
  rw [ite_eq_right hnan, ite_eq_right hz, ite_eq_right (by simp [hfin])]
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => hz ((isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl))
  have hcv' : toCVal z = (some (av : EReal), some (bv : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv', CSpec.lnGamma_coe hbv0]
  have hpart : partV im (CVal.ofComplex (CGamma.logGamma ⟨av, bv⟩)) = some ((partC im (CGamma.logGamma ⟨av, bv⟩) : ℝ) : EReal) := by
    cases im <;> rfl
  rw [hpart]
  by_cases hneg : z.im.isNegative = true
  · rw [ite_eq_left hneg]
    have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (CGamma.logGamma ⟨av, -bv⟩) = (starRingEnd ℂ) (CGamma.logGamma ⟨av, bv⟩) :=
      CGamma.logGamma_conj (z := ⟨av, bv⟩) (Complex.mem_slitPlane_iff.mpr (Or.inr hbv0))
    have hup := fun (im' : Bool) (mode' : RoundingMode) =>
      lnGammaUpper_eq_or im' fuel hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode'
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
        have hn := roundVal_neg p mode (-partC true (CGamma.logGamma ⟨av, bv⟩))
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
    exact lnGammaUpper_eq_or im fuel hav hbv hbpos p mode

/-- The imaginary part on the real axis involves no fuel. -/
theorem lnGammaPart_im_eq_of_isZero (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    lnGammaPart true fuel z p mode = roundVal p mode (partV true (CSpec.lnGamma (toCVal z))) := by
  unfold lnGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h1 | h1
    · rw [h1, CSpec.lnGamma_none_left]; rfl
    · rw [h1, CSpec.lnGamma_none_right]; rfl
  · rw [ite_eq_right hnan, ite_eq_left h0]
    simp only [↓reduceIte]
    obtain ⟨a, b, ha, -, -⟩ := exists_cval_of_not_isNaN hnan
    have hb := (isZero_iff_toVal z.im).mp h0
    unfold toCVal
    rw [ha, hb, CSpec.lnGamma_axis]
    simp only [partV, ↓reduceIte]
    rw [lnGammaAxisIm_eq z.re p mode, ha, Option.bind_some]

/-! ### Completeness -/

/-- A part of `ln Γ` at a finite argument off the real axis. -/
theorem lnGammaPart_finite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hf : z.isFinite = true)
    (h0 : z.im.isZero = false) (p : ℕ) (mode : RoundingMode) :
    lnGammaPart im fuel z p mode = if z.im.isNegative then
        (if im then negRounded (lnGammaUpper true fuel z.re (-z.im) p (-mode))
          else lnGammaUpper false fuel z.re (-z.im) p mode)
      else lnGammaUpper im fuel z.re z.im p mode := by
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
  unfold lnGammaPart
  rw [hnan, h0, hf]
  rfl

/-- The value of a part at a finite argument off the real axis. -/
theorem lnGamma_partV_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false) :
    partV im (CSpec.lnGamma (toCVal z)) = some ((partC im (CGamma.logGamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  have hbv0 : fval z.im ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  have hcv : toCVal z = (some ((fval z.re : ℝ) : EReal), some ((fval z.im : ℝ) : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv, CSpec.lnGamma_coe hbv0]
  cases im <;> rfl

/-- **Enough fuel gives the correctly rounded part of `ln Γ(z)`** at a finite `z` off the real axis, unless the exact part is a rounding
boundary. -/
theorem lnGammaPart_complete_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false)
    (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ((partC im (CGamma.logGamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnGammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.lnGamma (toCVal z))) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  rw [lnGamma_partV_finite im hf h0]
  by_cases hneg : z.im.isNegative = true
  · have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (CGamma.logGamma ⟨av, -bv⟩) = (starRingEnd ℂ) (CGamma.logGamma ⟨av, bv⟩) :=
      CGamma.logGamma_conj (z := ⟨av, bv⟩) (Complex.mem_slitPlane_iff.mpr (Or.inr hbv0))
    cases im
    · have e : partC false (CGamma.logGamma ⟨av, -bv⟩) = partC false (CGamma.logGamma ⟨av, bv⟩) := by
        rw [hconj, partC_false_conj]
      obtain ⟨F, hF⟩ := lnGammaUpper_complete false hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode
        (by rw [e]; exact hB)
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [lnGammaPart_finite false fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      rfl
    · have e : partC true (CGamma.logGamma ⟨av, -bv⟩) = -partC true (CGamma.logGamma ⟨av, bv⟩) := by
        rw [hconj, partC_true_conj]
      have hB' : ((partC true (CGamma.logGamma ⟨av, -bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1) := fun h => by
        have := floatSet_neg_mem (p + 1) h
        rw [e, EReal.coe_neg, neg_neg] at this
        exact hB this
      obtain ⟨F, hF⟩ := lnGammaUpper_complete true hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p (-mode) hB'
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [lnGammaPart_finite true fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      have hn := roundVal_neg p mode (-partC true (CGamma.logGamma ⟨av, bv⟩))
      rw [neg_neg] at hn
      rw [hn]
      rfl
  · have hbpos : 0 < bv := by
      have h1 : ¬ ((bv : ℝ) : EReal) < 0 := fun h => hneg ((isNegative_iff hbv).mpr h)
      have h2 : ¬ bv < 0 := fun h => h1 (by exact_mod_cast h)
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbv0)
    obtain ⟨F, hF⟩ := lnGammaUpper_complete im hav hbv hbpos p mode hB
    refine ⟨F, fun fuel hfuel => ?_⟩
    rw [lnGammaPart_finite im fuel hf h0, ite_eq_right hneg, hF fuel hfuel]

/-- The real part on the real axis is the real function `ln |Γ|`. -/
theorem lnGammaPart_re_axis (fuel : ℕ) {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : lnGammaPart false fuel z p mode = (AzBigExpFloat.lnAbsGammaPrecRoundFuel fuel z.re p mode).1 := by
  unfold lnGammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    have hre : z.re.toVal = none := by
      rcases hnan with h | h
      · exact h
      · rw [(isZero_iff_toVal z.im).mp h0] at h; exact absurd h (by simp)
    rcases AzBigExpFloat.lnAbsGammaPrecRoundFuel_eq_or fuel z.re p mode with h | h
    · rw [h, liftVal, hre]; rfl
    · exact h.1.symm
  · rw [ite_eq_right hnan, ite_eq_left h0]
    rfl

/-- The value of the real part on the real axis. -/
theorem lnGamma_partV_re_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) :
    partV false (CSpec.lnGamma (toCVal z)) = z.re.toVal.bind Spec.lnAbsGamma := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal
  rw [hb]
  cases ha : z.re.toVal with
  | none => rw [CSpec.lnGamma_none_left]; rfl
  | some a => rw [CSpec.lnGamma_axis]; rfl

/-- The value of the imaginary part on the real axis. -/
theorem lnGamma_partV_im_axis {z : AzComplexBigExpFloat} (h0 : z.im.isZero = true) :
    partV true (CSpec.lnGamma (toCVal z)) = z.re.toVal.bind CSpec.lnGammaAxisIm := by
  have hb := (isZero_iff_toVal z.im).mp h0
  unfold toCVal
  rw [hb]
  cases ha : z.re.toVal with
  | none => rw [CSpec.lnGamma_none_left]; rfl
  | some a => rw [CSpec.lnGamma_axis]; rfl

/-- The value of a part at an argument that is not finite, off the real axis, is no real number. -/
theorem lnGamma_partV_infinite (im : Bool) {z : AzComplexBigExpFloat} (hz : z.isFinite = false) (h0 : z.im.isZero = false)
    (v : ℝ) : partV im (CSpec.lnGamma (toCVal z)) ≠ some (v : EReal) := by
  by_cases hnan : z.isNaN = true
  · unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with hc | hc
    · rw [hc, CSpec.lnGamma_none_left]; cases im <;> simp [partV]
    · rw [hc, CSpec.lnGamma_none_right]; cases im <;> simp [partV]
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  rw [hcv, CSpec.lnGamma_inf (ne_zero_of_isZero_false hb h0) (not_all_finite_of_isFinite_false ha hb hz)]
  exact CSpec.lnGammaInf_ne_coe im (not_all_finite_of_isFinite_false ha hb hz) v

/-- **The specification of a part of `ln Γ(z)`** (`ZivSpec`): sound at every fuel; complete in the limit of the fuel wherever the
value is no rounding boundary; and correct at every fuel at the arguments that are not finite, for the imaginary part on the real
axis (`0` to the right of `0`, the irrational `π ⌊x⌋` between two poles), and for the real part on the real axis where the real
function is (the poles, `1`, `2` and the integers from `3` on). -/
theorem lnGammaPart_zivSpec (im : Bool) :
    ZivSpec (fun z : AzComplexBigExpFloat => partV im (CSpec.lnGamma (toCVal z))) (lnGammaPart im)
      {z | (z.im.isZero = false ∧ z.isFinite = false) ∨
        (z.im.isZero = true ∧ ((im = true ∧ ∀ v : ℝ, z.re.toVal = some (v : EReal) → 0 ≤ v) ∨
          (im = false ∧ ∀ v : ℝ, z.re.toVal = some (v : EReal) → (v ≤ 0 ∧ ∃ k : ℤ, v = k) ∨ v = 1 ∨ v = 2)))}
      {z | z.im.isZero = true ∧ ((im = true ∧ ∃ v : ℝ, z.re.toVal = some (v : EReal) ∧ v < 0 ∧ ¬ ∃ k : ℤ, v = k) ∨
        (im = false ∧ ∃ n : ℕ, 3 ≤ n ∧ z.re.toVal = some (((n : ℝ) : ℝ) : EReal)))} where
  sound := fun fuel z p _ mode => lnGammaPart_eq_or im fuel z p mode
  complete := fun z p _ mode hB => by
    by_cases h0 : z.im.isZero = true
    · cases im
      · obtain ⟨F, hF⟩ := AzBigExpFloat.lnAbsGammaPrecRoundFuel_zivSpec.complete z.re p mode (by
          rw [← lnGamma_partV_re_axis h0]; exact hB)
        exact ⟨F, fun fuel hfuel => by rw [lnGammaPart_re_axis fuel h0, hF fuel hfuel, lnGamma_partV_re_axis h0]⟩
      · exact ⟨0, fun fuel _ => lnGammaPart_im_eq_of_isZero fuel h0 p mode⟩
    · have h0' : z.im.isZero = false := by simpa using h0
      by_cases hf : z.isFinite = true
      · exact lnGammaPart_complete_finite im hf h0' p mode (hB _ (lnGamma_partV_finite im hf h0'))
      · exact ⟨0, fun fuel _ => lnGammaPart_eq_of_not_isFinite im fuel (by simpa using hf) h0' p mode⟩
  dyadic := fun z hz v hv => by
    rcases hz with ⟨h0, hf⟩ | ⟨h0, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact absurd hv (lnGamma_partV_infinite im hf h0 v)
    · rw [lnGamma_partV_im_axis h0] at hv
      cases ha : z.re.toVal with
      | none => rw [ha] at hv; exact absurd hv (by simp)
      | some a =>
        rw [ha, Option.bind_some] at hv
        unfold CSpec.lnGammaAxisIm at hv
        have hv0 : v = 0 := by
          split_ifs at hv with c1 c2 c3 c4
          · exact (EReal.coe_eq_zero.mp (Option.some.inj hv).symm)
          · exact (EReal.coe_eq_zero.mp (Option.some.inj hv).symm)
          · exfalso
            induction a using EReal.rec with
            | bot => exact c2 rfl
            | top => exact c1 rfl
            | coe t =>
              rw [EReal.toReal_coe] at c3 c4
              have := h t ha
              exact c4 ⟨0, by push_cast; linarith⟩
        rw [hv0]
        exact isDyadic_zero
    · rw [lnGamma_partV_re_axis h0] at hv
      exact AzBigExpFloat.lnAbsGammaPrecRoundFuel_zivSpec.dyadic z.re h v hv
  nondyadic := fun z hz => by
    obtain ⟨h0, ⟨rfl, t, ht, hneg, hint⟩ | ⟨rfl, hs⟩⟩ := hz
    · rw [lnGamma_partV_im_axis h0, ht, Option.bind_some]
      refine ⟨Real.pi * ⌊t⌋, ?_, ?_⟩
      · unfold CSpec.lnGammaAxisIm
        rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _), EReal.toReal_coe,
          ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hint]
      · refine not_isDyadic_of_irrational (irrational_pi.mul_intCast fun h => ?_)
        have : ⌊t⌋ < 0 := Int.floor_lt.mpr (by simpa using hneg)
        omega
    · rw [lnGamma_partV_re_axis h0]
      exact AzBigExpFloat.lnAbsGammaPrecRoundFuel_zivSpec.nondyadic z.re hs
  correct := fun z hz fuel p _ mode => by
    rcases hz with (⟨h0, hf⟩ | ⟨h0, ⟨rfl, -⟩ | ⟨rfl, h⟩⟩) | ⟨h0, ⟨rfl, -⟩ | ⟨rfl, hs⟩⟩
    · exact lnGammaPart_eq_of_not_isFinite im fuel hf h0 p mode
    · exact lnGammaPart_im_eq_of_isZero fuel h0 p mode
    · rw [lnGammaPart_re_axis fuel h0, lnGamma_partV_re_axis h0]
      exact AzBigExpFloat.lnAbsGammaPrecRoundFuel_zivSpec.correct z.re (Or.inl h) fuel p mode
    · exact lnGammaPart_im_eq_of_isZero fuel h0 p mode
    · rw [lnGammaPart_re_axis fuel h0, lnGamma_partV_re_axis h0]
      exact AzBigExpFloat.lnAbsGammaPrecRoundFuel_zivSpec.correct z.re (Or.inr hs) fuel p mode

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnGammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (lnGammaPart false fuel.1 z pRe mRe) (lnGammaPart true fuel.2 z pIm mIm) := by
  unfold lnGammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ln Γ(z)` with explicit fuel**: each part is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if its fuel runs out. -/
theorem lnGammaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    (((lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnGamma (toCVal z)).1 ∨
      ((lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnGamma (toCVal z)).2 ∨
      ((lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [lnGammaPrecRoundFuel_eq]
  exact ⟨lnGammaPart_eq_or false fuel.1 z pRe mRe, lnGammaPart_eq_or true fuel.2 z pIm mIm⟩

/-- **`ln Γ(z)`**: each part is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if its fuel runs out. -/
theorem lnGammaPrecRound_eq_or (z : AzComplexBigExpFloat) :
    (((lnGammaPrecRound z pRe pIm mRe mIm).1.re, (lnGammaPrecRound z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnGamma (toCVal z)).1 ∨
      ((lnGammaPrecRound z pRe pIm mRe mIm).1.re, (lnGammaPrecRound z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnGammaPrecRound z pRe pIm mRe mIm).1.im, (lnGammaPrecRound z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnGamma (toCVal z)).2 ∨
      ((lnGammaPrecRound z pRe pIm mRe mIm).1.im, (lnGammaPrecRound z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) :=
  lnGammaPrecRoundFuel_eq_or pRe pIm mRe mIm _ z

/-- **When no fuel runs out, `ln Γ(z)` is the lift of `CSpec.lnGamma`.** -/
theorem lnGammaPrecRound_eq_liftC {z : AzComplexBigExpFloat}
    (h1 : lnGammaPart false (zivDefaultFuel pRe) z pRe mRe = roundVal pRe mRe (CSpec.lnGamma (toCVal z)).1)
    (h2 : lnGammaPart true (zivDefaultFuel pIm) z pIm mIm = roundVal pIm mIm (CSpec.lnGamma (toCVal z)).2) :
    lnGammaPrecRound z pRe pIm mRe mIm = liftC CSpec.lnGamma z pRe pIm mRe mIm := by
  unfold lnGammaPrecRound
  rw [lnGammaPrecRoundFuel_eq, h1, h2]
  rfl

/-- **Enough fuel gives the correctly rounded `ln Γ(z)`**, unless a part of the exact value is a rounding boundary. -/
theorem lnGammaPrecRoundFuel_complete (z : AzComplexBigExpFloat)
    (h1 : ∀ v : ℝ, (CSpec.lnGamma (toCVal z)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.lnGamma (toCVal z)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnGammaPrecRoundFuel fuel z pRe pIm mRe mIm = liftC CSpec.lnGamma z pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := (lnGammaPart_zivSpec false).complete z pRe mRe h1
  obtain ⟨F2, hF2⟩ := (lnGammaPart_zivSpec true).complete z pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnGammaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

/-! ### `ln |Γ(z)|` -/

/-- **`ln |Γ(z)|` with explicit fuel** is the correctly rounded real part of `CSpec.lnGamma`, or `NaN` if the fuel runs out. -/
theorem lnAbsGammaPrecRoundFuel_eq_or (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsGammaPrecRoundFuel fuel z p mode = roundVal p mode (CSpec.lnGamma (toCVal z)).1 ∨
      lnAbsGammaPrecRoundFuel fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold lnAbsGammaPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact lnGammaPart_eq_or false fuel z p mode

/-- **`ln |Γ(z)|`** is the correctly rounded real part of `CSpec.lnGamma`, or `NaN` if the fuel runs out. -/
theorem lnAbsGammaPrecRound_eq_or (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsGammaPrecRound z p mode = roundVal p mode (CSpec.lnGamma (toCVal z)).1 ∨
      lnAbsGammaPrecRound z p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  lnAbsGammaPrecRoundFuel_eq_or _ z p mode

/-- **Enough fuel gives the correctly rounded `ln |Γ(z)|`**, unless the exact value is a rounding boundary. -/
theorem lnAbsGammaPrecRoundFuel_complete (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ v : ℝ, (CSpec.lnGamma (toCVal z)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnAbsGammaPrecRoundFuel fuel z p mode = roundVal p mode (CSpec.lnGamma (toCVal z)).1 := by
  obtain ⟨F, hF⟩ := (lnGammaPart_zivSpec false).complete z p mode h
  refine ⟨F, fun fuel hfuel => ?_⟩
  unfold lnAbsGammaPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact hF fuel hfuel

end AzComplexBigExpFloat

end Azurite
