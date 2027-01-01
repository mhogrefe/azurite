/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Digamma
public import Azurite.AzComplexBigExpFloat.DigammaConv
public import Azurite.AzComplexBigExpFloat.Equiv.LnGamma
public import Azurite.AzBigExpFloat.Equiv.Digamma
public import Azurite.AzBigExpFloat.Equiv.PiConstants

@[expose] public section

/-!
# The complex digamma function: correctness

`CSpec.digamma` is `ψ` on the values of complex floats, with the special values of `Digamma.lean`.

* `digammaPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.digamma`, or `NaN` if the fuel of its loop runs
  out.
* `digammaPart_eq_of_not_isFinite`: no fuel is involved at an argument that is not finite and not real.
* `digammaPrecRoundFuel_eq_or`, `digammaPrecRound_eq_or`: the functions.
* `digammaUpper_complete`, `digammaPart_complete`, `digammaPrecRoundFuel_complete`: enough fuel gives the correctly rounded parts
  unless one is a rounding boundary, by the convergence of the enclosure (`cpsiBox_conv`) and, on the real axis, by the
  specification of the real function.
-/

namespace Azurite

namespace AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- `ψ` on the real axis: the real function with the imaginary part `0`, undefined where the real function is (the negative integers,
`−∞`) and at `0`. -/
noncomputable def digammaAxis (a : EReal) : CVal :=
  if a = 0 then (none, none)
  else
    match Spec.digamma a with
    | some v => (some v, some 0)
    | none => (none, none)

open Classical in
/-- `ψ` at an argument off the real axis with an infinite part: `+∞ ± (π/2) i` for an infinite imaginary part and a finite real part,
`+∞ + 0i` for `Re z = +∞` and a finite imaginary part, undefined otherwise. -/
noncomputable def digammaInf (a b : EReal) : CVal :=
  if a ≠ ⊤ ∧ a ≠ ⊥ then (some ⊤, some (((if b < 0 then -(Real.pi / 2) else Real.pi / 2 : ℝ) : ℝ) : EReal))
  else if (b ≠ ⊤ ∧ b ≠ ⊥) ∧ a = ⊤ then (some ⊤, some 0)
  else (none, none)

open Classical in
/-- **`ψ` on the values of complex floats**: `digammaAxis` on the real axis; `Complex.digamma` at the other finite arguments;
`digammaInf` if a part is infinite. -/
noncomputable def digamma (v : CVal) : CVal :=
  match v.1, v.2 with
  | some a, some b =>
    if b = 0 then digammaAxis a
    else if a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥ then CVal.ofComplex (Complex.digamma ⟨a.toReal, b.toReal⟩)
    else digammaInf a b
  | _, _ => (none, none)

theorem digamma_none_left (v : Option EReal) : digamma (none, v) = (none, none) := rfl

theorem digamma_none_right (v : Option EReal) : digamma (v, none) = (none, none) := by
  cases v <;> rfl

theorem digamma_axis (a : EReal) : digamma (some a, some 0) = digammaAxis a := by
  simp [digamma]

theorem digamma_inf {a b : EReal} (hb : b ≠ 0) (h : ¬(a ≠ ⊤ ∧ a ≠ ⊥ ∧ b ≠ ⊤ ∧ b ≠ ⊥)) :
    digamma (some a, some b) = digammaInf a b := by
  unfold digamma
  simp only []
  rw [ite_eq_right hb, ite_eq_right h]

theorem digamma_coe {av bv : ℝ} (hb : bv ≠ 0) :
    digamma (some (av : EReal), some (bv : EReal)) = CVal.ofComplex (Complex.digamma ⟨av, bv⟩) := by
  have h0 : ((bv : ℝ) : EReal) ≠ 0 := by exact_mod_cast hb
  simp [digamma, h0]

end CSpec

/-! ### The upper half plane -/

/-- **A part of `ψ(a + ib)` for `b > 0`** is correctly rounded, or `NaN` if the fuel runs out. -/
theorem digammaUpper_eq_or (im : Bool) (fuel : ℕ) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.digamma ⟨av, bv⟩) : ℝ) : EReal)) ∨
      digammaUpper im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun w hw hs => cpsiApprox_spec (im := im) ha hb hb0 hw hs) fuel (p + zivGuardBits)
    (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `ψ(a + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem digammaUpper_complete (im : Bool) {a b : AzBigExpFloat} {av bv : ℝ} (ha : a.toVal = some (av : EReal))
    (hb : b.toVal = some (bv : EReal)) (hb0 : 0 < bv) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hvB : ((partC im (Complex.digamma ⟨av, bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      digammaUpper im fuel a b p mode = roundVal p mode (some ((partC im (Complex.digamma ⟨av, bv⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := cpsiBox_conv ha hb hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w)) (partC im (Complex.digamma ⟨av, bv⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (cpsiApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (cpsiApprox im a b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold cpsiApprox
    exact firstBracket_isSome (f := fun _ => (cpsiBox a b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun w hw hs => cpsiApprox_spec (im := im) ha hb hb0 hw hs) f
    (p + zivGuardBits) (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-! ### The real axis -/

/-- Where the real function has a value, `CSpec.digammaAxis` is that value with the imaginary part `0`. -/
theorem digammaAxis_of_defined {x : AzBigExpFloat} {a : EReal} (hx : x.toVal = some a) (hd : digammaAxisDefined x = true) :
    x.isZero = false ∧ ∃ v, Spec.digamma a = some v ∧ CSpec.digammaAxis a = (some v, some 0) := by
  cases x with
  | nan => simp [digammaAxisDefined] at hd
  | zero => simp [digammaAxisDefined] at hd
  | infinity s =>
    cases s
    · simp [digammaAxisDefined] at hd
    · rw [toVal_infinity] at hx
      obtain rfl : a = ⊤ := by simpa using hx.symm
      refine ⟨rfl, ⊤, Spec.digamma_top, ?_⟩
      unfold CSpec.digammaAxis
      rw [ite_eq_right (by simp), Spec.digamma_top]
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq] at hx
    subst hx
    have h0 := finiteVal_ne_zero s e hv
    have hnp : ¬ (finiteVal s e m < 0 ∧ ∃ k : ℤ, finiteVal s e m = k) := by
      rintro ⟨hlt, hk⟩
      cases s
      · simp only [digammaAxisDefined, Bool.false_or, Bool.not_eq_true'] at hd
        have := (isInteger_finite false e hv).mpr hk
        rw [hd] at this
        exact Bool.noConfusion this
      · exact absurd (finiteVal_true_pos e hv) (not_lt.mpr hlt.le)
    refine ⟨rfl, _, Spec.digamma_coe h0 hnp, ?_⟩
    unfold CSpec.digammaAxis
    rw [ite_eq_right (by exact_mod_cast h0), Spec.digamma_coe h0 hnp]

/-- Where the real function has no value, `CSpec.digammaAxis` has none. -/
theorem digammaAxis_of_not_defined {x : AzBigExpFloat} {a : EReal} (hx : x.toVal = some a) (hd : digammaAxisDefined x = false) :
    CSpec.digammaAxis a = (none, none) := by
  cases x with
  | nan => simp [toVal_nan] at hx
  | zero =>
    rw [toVal_zero] at hx
    obtain rfl : a = 0 := by simpa using hx.symm
    unfold CSpec.digammaAxis
    rw [ite_eq_left rfl]
  | infinity s =>
    cases s
    · rw [toVal_infinity] at hx
      obtain rfl : a = ⊥ := by simpa using hx.symm
      unfold CSpec.digammaAxis
      rw [ite_eq_right (by simp), Spec.digamma_bot]
    · simp [digammaAxisDefined] at hd
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq] at hx
    subst hx
    simp only [digammaAxisDefined, Bool.or_eq_false_iff, Bool.not_eq_false'] at hd
    obtain ⟨rfl, hi⟩ := hd
    have h0 := finiteVal_ne_zero false e hv
    unfold CSpec.digammaAxis
    rw [ite_eq_right (by exact_mod_cast h0),
      Spec.digamma_coe_of_pole (finiteVal_false_neg e hv) ((isInteger_finite false e hv).mp hi)]

/-! ### An infinite part -/

/-- **The parts of `ψ` at an argument off the real axis with an infinite part.** -/
theorem digammaInf_eq (im : Bool) {z : AzComplexBigExpFloat} {a b : EReal} (ha : z.re.toVal = some a) (hb : z.im.toVal = some b)
    (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaInf im z p mode = roundVal p mode (partV im (CSpec.digammaInf a b)) := by
  have hfa := isFinite_iff_ne ha
  have hfb := isFinite_iff_ne hb
  have hneg := isNegative_iff hb
  unfold digammaInf CSpec.digammaInf
  by_cases h1 : z.re.isFinite = true
  · rw [ite_eq_left h1, ite_eq_left (hfa.mp h1)]
    cases im
    · simp [partV]
    · simp only [partV, ↓reduceIte]
      by_cases h4 : b < 0
      · rw [ite_eq_left (hneg.mpr h4), ite_eq_left h4, piDiv2PrecRound_eq_liftVal₀]
        have hn := roundVal_neg p mode (Real.pi / 2)
        rw [hn]
        rfl
      · have : z.im.isNegative = false := Bool.eq_false_iff.mpr fun hc => h4 (hneg.mp hc)
        rw [this, ite_eq_right h4, ite_eq_right (by simp), piDiv2PrecRound_eq_liftVal₀]
        rfl
  · rw [ite_eq_right h1, ite_eq_right (fun hc => h1 (hfa.mpr hc))]
    have hpi : isPosInf z.re = true ↔ a = ⊤ := by
      rw [isPosInf_iff, ha, Option.some.injEq]
    by_cases h2 : (z.im.isFinite && isPosInf z.re) = true
    · rw [ite_eq_left h2]
      rw [Bool.and_eq_true] at h2
      rw [ite_eq_left (show (b ≠ ⊤ ∧ b ≠ ⊥) ∧ a = ⊤ from ⟨hfb.mp h2.1, hpi.mp h2.2⟩)]
      cases im <;> simp [partV]
    · rw [ite_eq_right h2, ite_eq_right (show ¬((b ≠ ⊤ ∧ b ≠ ⊥) ∧ a = ⊤) from fun hc => h2 (by
        rw [Bool.and_eq_true]
        exact ⟨hfb.mpr hc.1, hpi.mpr hc.2⟩))]
      cases im <;> simp [partV]

/-! ### The parts -/

/-- At an argument that is not finite a part is the rounded value at every fuel, unless the argument is real. -/
theorem digammaPart_eq_of_not_isFinite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hz : z.isFinite = false)
    (h0 : z.im.isZero = false) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.digamma (toCVal z))) := by
  unfold digammaPart
  by_cases hnan : z.isNaN = true
  · rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h | h
    · rw [h, CSpec.digamma_none_left]; cases im <;> rfl
    · rw [h, CSpec.digamma_none_right]; cases im <;> rfl
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  rw [ite_eq_right hnan, ite_eq_right (by simp [h0]), ite_eq_left (by simp [hz]), hcv,
    CSpec.digamma_inf (ne_zero_of_isZero_false hb h0) (not_all_finite_of_isFinite_false ha hb hz)]
  exact digammaInf_eq im ha hb p mode

/-- **A part of `ψ(z)` on the real axis** is the correctly rounded part of `CSpec.digamma`, or `NaN` if the fuel of the real function
runs out. -/
theorem digammaPart_axis_eq_or (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hnan : ¬ z.isNaN = true)
    (hz : z.im.isZero = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.digamma (toCVal z))) ∨
      digammaPart im fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
  unfold digammaPart
  rw [ite_eq_right hnan, ite_eq_left hz]
  have hb0 : b = 0 := by
    have := (isZero_iff_toVal z.im).mp hz
    rw [hb] at this
    exact Option.some.inj this
  rw [hcv, hb0, CSpec.digamma_axis]
  by_cases hd : digammaAxisDefined z.re = true
  · rw [ite_eq_left hd]
    obtain ⟨hnz, v, hv, hax⟩ := digammaAxis_of_defined ha hd
    rw [hax]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte, partV]
      rcases AzBigExpFloat.digammaPrecRoundFuel_zivSpec.sound fuel z.re p mode with h | h
      · left
        rw [h, Spec.nanIf, ite_eq_right (by simp [hnz]), ha, Option.bind_some, hv]
      · exact Or.inr h
    · left
      simp only [↓reduceIte, partV]
      rw [roundVal_zero]
  · left
    rw [ite_eq_right hd, digammaAxis_of_not_defined ha (by simpa using hd)]
    cases im <;> simp [partV]

/-- **A part of `ψ(z)` is the correctly rounded part of `CSpec.digamma`, or `NaN` if the fuel runs out.** -/
theorem digammaPart_eq_or (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    digammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.digamma (toCVal z))) ∨
      digammaPart im fuel z p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases hnan : z.isNaN = true
  · right
    unfold digammaPart
    rw [ite_eq_left hnan]
  by_cases hz : z.im.isZero = true
  · exact digammaPart_axis_eq_or im fuel hnan hz p mode
  have hz' : z.im.isZero = false := by simpa using hz
  by_cases hfin : z.isFinite = true
  swap
  · exact Or.inl (digammaPart_eq_of_not_isFinite im fuel (by simpa using hfin) hz' p mode)
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hfin
  unfold digammaPart
  rw [ite_eq_right hnan, ite_eq_right hz, ite_eq_right (by simp [hfin])]
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => hz ((isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl))
  have hcv' : toCVal z = (some (av : EReal), some (bv : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv', CSpec.digamma_coe hbv0]
  have hpart : partV im (CVal.ofComplex (Complex.digamma ⟨av, bv⟩)) = some ((partC im (Complex.digamma ⟨av, bv⟩) : ℝ) : EReal) := by
    cases im <;> rfl
  rw [hpart]
  by_cases hneg : z.im.isNegative = true
  · rw [ite_eq_left hneg]
    have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (Complex.digamma ⟨av, -bv⟩) = (starRingEnd ℂ) (Complex.digamma ⟨av, bv⟩) := by
      rw [← DLMF.digamma_conj]
      rfl
    have hup := fun (im' : Bool) (mode' : RoundingMode) =>
      digammaUpper_eq_or im' fuel hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode'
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
        have hn := roundVal_neg p mode (-partC true (Complex.digamma ⟨av, bv⟩))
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
    exact digammaUpper_eq_or im fuel hav hbv hbpos p mode

/-! ### Completeness -/

/-- A part of `ψ` at a finite argument off the real axis. -/
theorem digammaPart_finite (im : Bool) (fuel : ℕ) {z : AzComplexBigExpFloat} (hf : z.isFinite = true)
    (h0 : z.im.isZero = false) (p : ℕ) (mode : RoundingMode) :
    digammaPart im fuel z p mode = if z.im.isNegative then
        (if im then negRounded (digammaUpper true fuel z.re (-z.im) p (-mode))
          else digammaUpper false fuel z.re (-z.im) p mode)
      else digammaUpper im fuel z.re z.im p mode := by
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
  unfold digammaPart
  rw [hnan, h0, hf]
  rfl

/-- The value of a part at a finite argument off the real axis. -/
theorem digamma_partV_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false) :
    partV im (CSpec.digamma (toCVal z)) = some ((partC im (Complex.digamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  have hbv0 : fval z.im ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  have hcv : toCVal z = (some ((fval z.re : ℝ) : EReal), some ((fval z.im : ℝ) : EReal)) := by unfold toCVal; rw [hav, hbv]
  rw [hcv, CSpec.digamma_coe hbv0]
  cases im <;> rfl

/-- **Enough fuel gives the correctly rounded part of `ψ(z)`** at a finite `z` off the real axis, unless the exact part is a rounding
boundary. -/
theorem digammaPart_complete_finite (im : Bool) {z : AzComplexBigExpFloat} (hf : z.isFinite = true) (h0 : z.im.isZero = false)
    (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ((partC im (Complex.digamma ⟨fval z.re, fval z.im⟩) : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      digammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.digamma (toCVal z))) := by
  obtain ⟨hf1, hf2⟩ := (isFinite_iff z).mp hf
  have hav := toVal_of_isFinite hf1
  have hbv := toVal_of_isFinite hf2
  set av := fval z.re with hav'
  set bv := fval z.im with hbv'
  have hbv0 : bv ≠ 0 := fun h => by
    have := (isZero_iff_toVal z.im).mpr (by rw [hbv, h]; rfl)
    rw [h0] at this
    exact Bool.noConfusion this
  rw [digamma_partV_finite im hf h0]
  by_cases hneg : z.im.isNegative = true
  · have hbneg : bv < 0 := by
      have := (isNegative_iff hbv).mp hneg
      exact_mod_cast this
    have hconj : (Complex.digamma ⟨av, -bv⟩) = (starRingEnd ℂ) (Complex.digamma ⟨av, bv⟩) := by
      rw [← DLMF.digamma_conj]
      rfl
    cases im
    · have e : partC false (Complex.digamma ⟨av, -bv⟩) = partC false (Complex.digamma ⟨av, bv⟩) := by
        rw [hconj, partC_false_conj]
      obtain ⟨F, hF⟩ := digammaUpper_complete false hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p mode
        (by rw [e]; exact hB)
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [digammaPart_finite false fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      rfl
    · have e : partC true (Complex.digamma ⟨av, -bv⟩) = -partC true (Complex.digamma ⟨av, bv⟩) := by
        rw [hconj, partC_true_conj]
      have hB' : ((partC true (Complex.digamma ⟨av, -bv⟩) : ℝ) : EReal) ∉ floatSet (p + 1) := fun h => by
        have := floatSet_neg_mem (p + 1) h
        rw [e, EReal.coe_neg, neg_neg] at this
        exact hB this
      obtain ⟨F, hF⟩ := digammaUpper_complete true hav (toVal_neg_of_coe hbv) (by linarith : 0 < -bv) p (-mode) hB'
      refine ⟨F, fun fuel hfuel => ?_⟩
      rw [digammaPart_finite true fuel hf h0, ite_eq_left hneg, hF fuel hfuel, e]
      simp only [↓reduceIte]
      have hn := roundVal_neg p mode (-partC true (Complex.digamma ⟨av, bv⟩))
      rw [neg_neg] at hn
      rw [hn]
      rfl
  · have hbpos : 0 < bv := by
      have h1 : ¬ ((bv : ℝ) : EReal) < 0 := fun h => hneg ((isNegative_iff hbv).mpr h)
      have h2 : ¬ bv < 0 := fun h => h1 (by exact_mod_cast h)
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hbv0)
    obtain ⟨F, hF⟩ := digammaUpper_complete im hav hbv hbpos p mode hB
    refine ⟨F, fun fuel hfuel => ?_⟩
    rw [digammaPart_finite im fuel hf h0, ite_eq_right hneg, hF fuel hfuel]

/-- **Enough fuel gives the correctly rounded part of `ψ(z)`**, unless the exact part is a rounding boundary. -/
theorem digammaPart_complete (im : Bool) (z : AzComplexBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ v : ℝ, partV im (CSpec.digamma (toCVal z)) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      digammaPart im fuel z p mode = roundVal p mode (partV im (CSpec.digamma (toCVal z))) := by
  by_cases hnan : z.isNaN = true
  · refine ⟨0, fun fuel _ => ?_⟩
    unfold digammaPart
    rw [ite_eq_left hnan]
    unfold isNaN at hnan
    rw [Bool.or_eq_true, isNaN_iff, isNaN_iff] at hnan
    unfold toCVal
    rcases hnan with h | h
    · rw [h, CSpec.digamma_none_left]; cases im <;> rfl
    · rw [h, CSpec.digamma_none_right]; cases im <;> rfl
  by_cases hz : z.im.isZero = true
  · obtain ⟨a, b, ha, hb, hcv⟩ := exists_cval_of_not_isNaN hnan
    have hb0 : b = 0 := by
      have := (isZero_iff_toVal z.im).mp hz
      rw [hb] at this
      exact Option.some.inj this
    have hpart : ∀ fuel, digammaPart im fuel z p mode = if digammaAxisDefined z.re = true then
        (if im = true then (AzBigExpFloat.zero, Ordering.eq) else AzBigExpFloat.digammaPrecRoundFuel fuel z.re p mode)
        else (AzBigExpFloat.nan, Ordering.eq) := fun fuel => by
      unfold digammaPart
      rw [ite_eq_right hnan, ite_eq_left hz]
    rw [hcv, hb0, CSpec.digamma_axis] at hB ⊢
    by_cases hd : digammaAxisDefined z.re = true
    · obtain ⟨hnz, v, hv, hax⟩ := digammaAxis_of_defined ha hd
      rw [hax] at hB ⊢
      cases im
      · simp only [Bool.false_eq_true, ↓reduceIte, partV] at hB ⊢
        obtain ⟨F, hF⟩ := AzBigExpFloat.digammaPrecRoundFuel_zivSpec.complete z.re p mode (by
          rw [Spec.nanIf, ite_eq_right (by simp [hnz]), ha, Option.bind_some, hv]
          exact hB)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [hpart fuel, ite_eq_left hd, ite_eq_right (by simp), hF fuel hfuel, Spec.nanIf, ite_eq_right (by simp [hnz]), ha,
          Option.bind_some, hv]
      · refine ⟨0, fun fuel _ => ?_⟩
        rw [hpart fuel, ite_eq_left hd, ite_eq_left rfl]
        simp only [↓reduceIte, partV]
        rw [roundVal_zero]
    · refine ⟨0, fun fuel _ => ?_⟩
      rw [hpart fuel, ite_eq_right hd, digammaAxis_of_not_defined ha (by simpa using hd)]
      cases im <;> simp [partV]
  have hz' : z.im.isZero = false := by simpa using hz
  by_cases hf : z.isFinite = true
  · exact digammaPart_complete_finite im hf hz' p mode (hB _ (digamma_partV_finite im hf hz'))
  · exact ⟨0, fun fuel _ => digammaPart_eq_of_not_isFinite im fuel (by simpa using hf) hz' p mode⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem digammaPrecRoundFuel_eq (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    digammaPrecRoundFuel fuel z pRe pIm mRe mIm
      = pair (digammaPart false fuel.1 z pRe mRe) (digammaPart true fuel.2 z pIm mIm) := by
  unfold digammaPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ψ(z)` with explicit fuel**: each part is the correctly rounded part of `CSpec.digamma`, or `NaN` if its fuel runs out. -/
theorem digammaPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) :
    (((digammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (digammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.digamma (toCVal z)).1 ∨
      ((digammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.re, (digammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((digammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (digammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.digamma (toCVal z)).2 ∨
      ((digammaPrecRoundFuel fuel z pRe pIm mRe mIm).1.im, (digammaPrecRoundFuel fuel z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [digammaPrecRoundFuel_eq]
  exact ⟨digammaPart_eq_or false fuel.1 z pRe mRe, digammaPart_eq_or true fuel.2 z pIm mIm⟩

/-- **`ψ(z)`**: each part is the correctly rounded part of `CSpec.digamma`, or `NaN` if its fuel runs out. -/
theorem digammaPrecRound_eq_or (z : AzComplexBigExpFloat) :
    (((digammaPrecRound z pRe pIm mRe mIm).1.re, (digammaPrecRound z pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.digamma (toCVal z)).1 ∨
      ((digammaPrecRound z pRe pIm mRe mIm).1.re, (digammaPrecRound z pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((digammaPrecRound z pRe pIm mRe mIm).1.im, (digammaPrecRound z pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.digamma (toCVal z)).2 ∨
      ((digammaPrecRound z pRe pIm mRe mIm).1.im, (digammaPrecRound z pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) :=
  digammaPrecRoundFuel_eq_or pRe pIm mRe mIm _ z

/-- **Enough fuel gives the correctly rounded `ψ(z)`**, unless a part of the exact value is a rounding boundary. -/
theorem digammaPrecRoundFuel_complete (z : AzComplexBigExpFloat)
    (h1 : ∀ v : ℝ, (CSpec.digamma (toCVal z)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.digamma (toCVal z)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      digammaPrecRoundFuel fuel z pRe pIm mRe mIm = liftC CSpec.digamma z pRe pIm mRe mIm := by
  obtain ⟨F1, hF1⟩ := digammaPart_complete false z pRe mRe h1
  obtain ⟨F2, hF2⟩ := digammaPart_complete true z pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [digammaPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end AzComplexBigExpFloat

end Azurite
