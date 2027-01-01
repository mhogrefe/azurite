/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGammaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.ReciprocalGamma
public import Azurite.AzComplexBigExpFloat.Equiv.GammaGaussianRat

@[expose] public section

/-!
# The reciprocal of the complex gamma function of a Gaussian rational: specification

* `crgamBoxRat_spec`, `crgamBoxRat_conv`: the enclosure contains `1/Γ(n/d + ib)`, and for a fixed argument it is found from some working
  precision on with widths that tend to `0`.
* `reciprocalGammaGaussianRatPart_eq_or`: a part of `1/Γ(w)` is the correctly rounded part of `CSpec.reciprocalGamma` at the two parts
  of `w`, or `NaN` if the fuel runs out.
* `reciprocalGammaGaussianRatPart_complete`: enough fuel gives the correctly rounded part, unless the exact part is a rounding boundary.
* `reciprocalGammaGaussianRatPrecRoundFuel_eq_or`, `reciprocalGammaGaussianRatPrecRoundFuel_complete`: the same for the two parts
  together.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-! ### The enclosure -/

/-- **`crgamBoxRat` encloses `1/Γ(n/d + ib)`.** -/
theorem crgamBoxRat_spec {n : AzInt} {d : AzNat} {b : AzRat} {w : ℕ} {q : CEncl}
    (h : crgamBoxRat n d b w = some q) :
    IsC q (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV : 64 ≤ cgamRatPrec a b w := by have := le_cgamRatPrec a b w; omega
  have hV0 : cgamRatPrec a b w ≠ 0 := by omega
  have hB := (ratEncl_aencl b hV0).1.isEncl
  unfold crgamBoxRat at h
  dsimp only at h
  rw [← ha] at h
  by_cases hh : halfQ ≤ a
  · rw [ite_eq_left hh] at h
    exact crgamBoxE_spec_direct hV (ratEncl_aencl a hV0).1.isEncl hB h
  · rw [ite_eq_right hh] at h
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨k, dd, hav, -, hneg, hodd, hD⟩ := ratReduce_facts a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
      (by rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]) f0 f1
    have hX : IsEncl (ratEncl (1 - a) (cgamRatPrec a b w)) (1 - ((AzRat.toRat a : ℚ) : ℝ)) := by
      have := (ratEncl_aencl (1 - a) hV0).1.isEncl
      rwa [AzRat.toRat_sub, AzRat.toRat_one, Rat.cast_sub, Rat.cast_one] at this
    have hA := (ratEncl_aencl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
      else a - (n.ediv d.toAzInt).toAzRat) hV0).1.isEncl
    rw [hD] at hA
    have hA' := (ratEncl_aencl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
      1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) hV0).1.isEncl
    rw [AzRat.toRat_sub, toRat_halfQ, Rat.cast_sub, hD] at hA'
    exact crgamBoxE_spec_refl hV hX hB hav hneg hodd hA (by simpa using hA') h

/-- **The enclosure of `1/Γ(n/d + ib)` converges.** -/
theorem crgamBoxRat_conv (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, crgamBoxRat n d b w = some (Q w) ∧
      CW (Q w) (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ (ε w) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV := le_cgamRatPrec a b
  have hV0 : ∀ w, cgamRatPrec a b w ≠ 0 := fun w => by have := hV w; omega
  have hVpb : PB fun w => (cgamRatPrec a b w : ℝ) := pb_cgamPrecOf _
  have gu := GS.half_pow hV
  have hBf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in atTop, AEncl (ratEncl b (cgamRatPrec a b w)) ((AzRat.toRat b : ℚ) : ℝ)
      (C * (1 / 2 : ℝ) ^ cgamRatPrec a b w) :=
    ⟨4 * |((AzRat.toRat b : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => (ratEncl_aencl b (hV0 w)).1⟩
  by_cases hh : halfQ ≤ a
  · have hx : (1 / 2 : ℝ) ≤ ((AzRat.toRat a : ℚ) : ℝ) := by
      have := (ratLe_iff _ _).mp hh
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_le (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    have F : CoreFam (cgamRatPrec a b) (fun w => ratEncl a (cgamRatPrec a b w)) (fun w => ratEncl b (cgamRatPrec a b w))
        ((AzRat.toRat a : ℚ) : ℝ) ((AzRat.toRat b : ℚ) : ℝ) :=
      { hV := hV, hVpb := hVpb, hx := by linarith, hb := hb0
        hX := ⟨4 * |((AzRat.toRat a : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => (ratEncl_aencl a (hV0 w)).1⟩, hB := hBf }
    obtain ⟨Q, ε, tε, h⟩ := F.rbox_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold crgamBoxRat
    dsimp only
    rw [← ha, ite_eq_left hh]
    exact hw _ _ _ _
  · have hx : ((AzRat.toRat a : ℚ) : ℝ) < 1 / 2 := by
      have := not_le.mp fun h => hh ((ratLe_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨k, dd, hav, hdd, hneg, hodd, hD⟩ := ratReduce_facts a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
      (by rw [AzRat.toRat_sub, AzRat.toRat_toAzRat_int]) f0 f1
    have hX1 : ((AzRat.toRat (1 - a) : ℚ) : ℝ) = 1 - ((AzRat.toRat a : ℚ) : ℝ) := by
      rw [AzRat.toRat_sub, AzRat.toRat_one, Rat.cast_sub, Rat.cast_one]
    have F : CoreFam (cgamRatPrec a b) (fun w => ratEncl (1 - a) (cgamRatPrec a b w)) (fun w => ratEncl b (cgamRatPrec a b w))
        (1 - ((AzRat.toRat a : ℚ) : ℝ)) ((AzRat.toRat b : ℚ) : ℝ) :=
      { hV := hV, hVpb := hVpb, hx := by linarith, hb := hb0
        hX := ⟨4 * |1 - ((AzRat.toRat a : ℚ) : ℝ)|, by positivity, Eventually.of_forall fun w => by
          have := (ratEncl_aencl (1 - a) (hV0 w)).1
          rwa [hX1] at this⟩
        hB := hBf }
    have hA'v : ((AzRat.toRat (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
        1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) : ℚ) : ℝ) = 1 / 2 - |dd| := by
      rw [AzRat.toRat_sub, toRat_halfQ, Rat.cast_sub, hD]
      norm_num
    obtain ⟨Q, ε, tε, h⟩ := F.rbox_refl hav hdd hneg hodd
      (A := fun w => ratEncl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
        else a - (n.ediv d.toAzInt).toAzRat) (cgamRatPrec a b w))
      (A' := fun w => ratEncl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
        1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) (cgamRatPrec a b w))
      ⟨_, gu.const_mul _, Eventually.of_forall fun w => by
        have := (ratEncl_aencl (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then 1 - (a - (n.ediv d.toAzInt).toAzRat)
          else a - (n.ediv d.toAzInt).toAzRat) (hV0 w)).2
        rw [hD] at this
        exact this (abs_nonneg _)⟩
      ⟨_, gu.const_mul _, Eventually.of_forall fun w => by
        have := (ratEncl_aencl (halfQ - (if decide (halfQ < a - (n.ediv d.toAzInt).toAzRat) = true then
          1 - (a - (n.ediv d.toAzInt).toAzRat) else a - (n.ediv d.toAzInt).toAzRat)) (hV0 w)).2
        rw [hA'v] at this
        exact this (by linarith)⟩
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold crgamBoxRat
    dsimp only
    rw [← ha, ite_eq_right hh]
    exact hw

/-- The bracket of the loop is valid. -/
theorem crgamRatApprox_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat}
    {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (crgamRatApprox im n d b p mode w).1 (crgamRatApprox im n d b p mode w).2 p mode).isSome = true) :
    IsBracket (crgamRatApprox im n d b p mode w)
      (partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hC := crgamBoxRat_spec hbox
  refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
  cases im
  · exact hC.1
  · exact hC.2

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The loop -/

/-- **A part of `1/Γ(n/d + ib)`, `b > 0`, is correctly rounded, or `NaN` if the fuel runs out.** -/
theorem reciprocalGammaRatUpperLoop_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaRatUpperLoop im fuel n d b p mode = roundVal p mode
        (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) ∨
      reciprocalGammaRatUpperLoop im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun _ hw hs => crgamRatApprox_spec hw hs) fuel (p + zivGuardBits) (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `1/Γ(n/d + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem reciprocalGammaRatUpperLoop_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → reciprocalGammaRatUpperLoop im fuel n d b p mode = roundVal p mode
      (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := crgamBoxRat_conv n d hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w))
      (partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (crgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (crgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold crgamRatApprox
    exact firstBracket_isSome (f := fun _ => (crgamBoxRat n d b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun _ hw hs => crgamRatApprox_spec hw hs) f (p + zivGuardBits)
    (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-- **The same with the path next to the integers in front.** -/
theorem reciprocalGammaRatUpper_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaRatUpper im fuel n d b p mode = roundVal p mode
        (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) ∨
      reciprocalGammaRatUpper im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold reciprocalGammaRatUpper
  split
  · next r hr => exact Or.inl (by simpa only [↓reduceIte] using gamTayRat?_eq hr)
  · exact reciprocalGammaRatUpperLoop_eq_or im fuel n d b p mode

/-- **Enough fuel gives the correctly rounded part**, unless the exact part is a rounding boundary. -/
theorem reciprocalGammaRatUpper_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → reciprocalGammaRatUpper im fuel n d b p mode = roundVal p mode
      (some ((partC im (Complex.Gamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) := by
  obtain ⟨F, hF⟩ := reciprocalGammaRatUpperLoop_complete im n d hb0 p mode hvB
  refine ⟨F, fun fuel hf => ?_⟩
  unfold reciprocalGammaRatUpper
  split
  · next r hr => simpa only [↓reduceIte] using gamTayRat?_eq hr
  · exact hF fuel hf

/-! ### The parts -/

theorem reciprocalGamma_ratCVal_axis {w : AzGaussianRat} (h0 : w.im.num = 0) :
    CSpec.reciprocalGamma (ratCVal w) = (Spec.reciprocalGamma ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal),
      (Spec.reciprocalGamma ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal)).map fun _ => 0) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.im).mpr h0
  unfold ratCVal
  rw [hb, EReal.coe_zero]
  exact CSpec.reciprocalGamma_axis _

theorem reciprocalGamma_ratCVal_off (im : Bool) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) :
    partV im (CSpec.reciprocalGamma (ratCVal w))
      = some ((partC im (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
  unfold ratCVal
  rw [CSpec.reciprocalGamma_coe hb]
  cases im <;> rfl

/-- The imaginary part on the real axis is `0`. -/
theorem reciprocalGammaGaussianRatPart_im_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    reciprocalGammaGaussianRatPart true fuel w p mode = roundVal p mode (partV true (CSpec.reciprocalGamma (ratCVal w))) := by
  unfold reciprocalGammaGaussianRatPart
  rw [ite_eq_left h0, reciprocalGamma_ratCVal_axis h0]
  simp only [↓reduceIte, partV]
  rw [Spec.reciprocalGamma_coe, Option.map_some, roundVal_zero]

/-- The real part on the real axis is the real function. -/
theorem reciprocalGammaGaussianRatPart_re_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) (mode : RoundingMode) :
    reciprocalGammaGaussianRatPart false fuel w p mode = AzBigExpFloat.reciprocalGammaRatPrecRoundFuel fuel w.re p mode := by
  unfold reciprocalGammaGaussianRatPart
  rw [ite_eq_left h0]
  rfl

/-- A part off the real axis. -/
theorem reciprocalGammaGaussianRatPart_off (im : Bool) (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) (p : ℕ) (mode : RoundingMode) :
    reciprocalGammaGaussianRatPart im fuel w p mode = if w.im.sign = true then reciprocalGammaRatUpper im fuel w.num.re w.den w.im p mode
      else if im = true then negRounded (reciprocalGammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
      else reciprocalGammaRatUpper false fuel w.num.re w.den (-w.im) p mode := by
  unfold reciprocalGammaGaussianRatPart
  rw [ite_eq_right h0]

/-- **A part of `1/Γ(w)` is the correctly rounded part of `CSpec.gamma`, or `NaN` if the fuel runs out.** -/
theorem reciprocalGammaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    reciprocalGammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.reciprocalGamma (ratCVal w))) ∨
      reciprocalGammaGaussianRatPart im fuel w p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · rw [reciprocalGammaGaussianRatPart_re_axis fuel h0, reciprocalGamma_ratCVal_axis h0]
      exact (AzBigExpFloat.reciprocalGammaRatPrecRoundFuel_eq_or fuel w.re p mode).imp id And.left
    · exact Or.inl (reciprocalGammaGaussianRatPart_im_axis fuel h0 p mode)
  · rw [reciprocalGammaGaussianRatPart_off im fuel h0, reciprocalGamma_ratCVal_off im h0]
    by_cases hs : w.im.sign = true
    · rw [ite_eq_left hs]
      exact reciprocalGammaRatUpper_eq_or im fuel w.num.re w.den w.im p mode
    · rw [ite_eq_right hs]
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hconj : (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹
          = (starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ := by
        rw [map_inv₀, ← Complex.Gamma_conj, hneg, Rat.cast_neg]; rfl
      cases im
      · rw [ite_eq_right (by simp)]
        rcases reciprocalGammaRatUpper_eq_or false fuel w.num.re w.den (-w.im) p mode with h | h
        · left
          rw [h]
          show roundVal p mode (some ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) = _
          rw [hconj, partC_false_conj]
        · exact Or.inr h
      · rw [ite_eq_left rfl]
        rcases reciprocalGammaRatUpper_eq_or true fuel w.num.re w.den (-w.im) p (-mode) with h | h
        · left
          rw [h]
          show negRounded (roundVal p (-mode)
            (some ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal))) = _
          rw [hconj]
          have e : partC true ((starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹)
              = -partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ := partC_true_conj _
          rw [e]
          have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹)
          rw [neg_neg] at hn
          rw [hn]
          rfl
        · right
          rw [h]
          rfl

/-- **Enough fuel gives the correctly rounded part of `1/Γ(w)`**, unless the exact part is a rounding boundary. -/
theorem reciprocalGammaGaussianRatPart_complete (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ v : ℝ, partV im (CSpec.reciprocalGamma (ratCVal w)) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → reciprocalGammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.reciprocalGamma (ratCVal w))) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · obtain ⟨F, hF⟩ := AzBigExpFloat.reciprocalGammaRatPrecRoundFuel_zivSpec.complete w.re p mode (by
        have := reciprocalGamma_ratCVal_axis h0
        intro v hv
        exact hB v (by rw [this]; exact hv))
      exact ⟨F, fun fuel hfuel => by rw [reciprocalGammaGaussianRatPart_re_axis fuel h0, hF fuel hfuel, reciprocalGamma_ratCVal_axis h0]; rfl⟩
    · exact ⟨0, fun fuel _ => reciprocalGammaGaussianRatPart_im_axis fuel h0 p mode⟩
  · have hv := reciprocalGamma_ratCVal_off im h0
    have hB' := hB _ hv
    rw [hv]
    by_cases hs : w.im.sign = true
    · have hb0 : 0 < ((AzRat.toRat w.im : ℚ) : ℝ) := (toRat_sign_iff w.im h0).mp hs
      obtain ⟨F, hF⟩ := reciprocalGammaRatUpper_complete im w.num.re w.den hb0 p mode hB'
      exact ⟨F, fun fuel hfuel => by rw [reciprocalGammaGaussianRatPart_off im fuel h0, ite_eq_left hs]; exact hF fuel hfuel⟩
    · have hbn : ((AzRat.toRat w.im : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.im h0 (by simpa using hs)
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hb0 : 0 < ((AzRat.toRat (-w.im) : ℚ) : ℝ) := by rw [hneg, Rat.cast_neg]; linarith
      have hconj : (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹
          = (starRingEnd ℂ) (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ := by
        rw [map_inv₀, ← Complex.Gamma_conj, hneg, Rat.cast_neg]; rfl
      cases im
      · have e : partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹
            = partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ := by
          rw [hconj, partC_false_conj]
        obtain ⟨F, hF⟩ := reciprocalGammaRatUpper_complete false w.num.re w.den hb0 p mode (by
          show ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal) ∉ _
          rw [e]; exact hB')
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [reciprocalGammaGaussianRatPart_off false fuel h0, ite_eq_right hs, ite_eq_right (by simp), hF fuel hfuel]
        show roundVal p mode (some ((partC false (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal)) = _
        rw [e]
      · have e : partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹
            = -partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹ := by
          rw [hconj, partC_true_conj]
        obtain ⟨F, hF⟩ := reciprocalGammaRatUpper_complete true w.num.re w.den hb0 p (-mode) (by
          show ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal) ∉ _
          intro h
          have := floatSet_neg_mem (p + 1) h
          rw [e, EReal.coe_neg, neg_neg] at this
          exact hB' this)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [reciprocalGammaGaussianRatPart_off true fuel h0, ite_eq_right hs, ite_eq_left rfl, hF fuel hfuel]
        show negRounded (roundVal p (-mode)
          (some ((partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)⁻¹ : ℝ) : EReal))) = _
        rw [e]
        have hn := roundVal_neg p mode (-partC true (Complex.Gamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)⁻¹)
        rw [neg_neg] at hn
        rw [hn]
        rfl

/-! ### The two parts -/

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem reciprocalGammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) : reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
    = pair (reciprocalGammaGaussianRatPart false fuel.1 w pRe mRe) (reciprocalGammaGaussianRatPart true fuel.2 w pIm mIm) := by
  unfold reciprocalGammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`1/Γ(w)` with explicit fuel**: each part is the correctly rounded part of `CSpec.gamma`, or `NaN` if its fuel runs out. -/
theorem reciprocalGammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    (((reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.reciprocalGamma (ratCVal w)).1 ∨
      ((reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.reciprocalGamma (ratCVal w)).2 ∨
      ((reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [reciprocalGammaGaussianRatPrecRoundFuel_eq]
  exact ⟨reciprocalGammaGaussianRatPart_eq_or false fuel.1 w pRe mRe, reciprocalGammaGaussianRatPart_eq_or true fuel.2 w pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `1/Γ(w)`**, unless a part of the exact value is a rounding boundary. -/
theorem reciprocalGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.reciprocalGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.reciprocalGamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.reciprocalGamma (ratCVal w)).1) (roundVal pIm mIm (CSpec.reciprocalGamma (ratCVal w)).2) := by
  obtain ⟨F1, hF1⟩ := reciprocalGammaGaussianRatPart_complete false w pRe mRe h1
  obtain ⟨F2, hF2⟩ := reciprocalGammaGaussianRatPart_complete true w pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [reciprocalGammaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end Azurite.AzComplexBigExpFloat

