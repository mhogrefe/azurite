/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.GammaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.LnGamma
public import Azurite.AzBigExpFloat.Equiv.LnGammaRat

@[expose] public section

/-!
# The logarithm of the complex gamma function of a Gaussian rational: correctness

* `clgamBoxRat_spec`, `clgamBoxRat_conv`: the enclosure at rational parts is sound, and it converges.
* `lnGammaGaussianRatPart_eq_or`: a part of the result is the correctly rounded part of `CSpec.lnGamma` at the values of the parts of
  `w` (`ratCVal`), or `NaN` if the fuel of its loop runs out; `lnGammaGaussianRatPart_im_axis`: no fuel is involved in the imaginary
  part at a real `w`.
* `lnGammaGaussianRatPart_complete`: enough fuel gives the correctly rounded part, unless it is a rounding boundary.
* `lnGammaGaussianRatPrecRoundFuel_eq_or`, `lnGammaGaussianRatPrecRoundFuel_complete`, `lnAbsGammaGaussianRatPrecRoundFuel_eq_or`,
  `lnAbsGammaGaussianRatPrecRoundFuel_complete`: the functions.
-/

namespace Azurite.AzBigExpFloat

open Finset Filter Topology

/-! ### The enclosure -/

/-- **The reduction with its integer**: with the fractional part `f` of `a`, `a = k + d` for `k = t + 1` if `f > 1/2` and `k = t`
else, with `|d| ≤ 1/2`, the sign of `d` and the exact `|d|`. -/
theorem ratReduce_int (a f : AzRat) (t : AzInt) (hf : AzRat.toRat f = AzRat.toRat a - t.toInt)
    (h0 : 0 ≤ ((AzRat.toRat a : ℚ) : ℝ) - t.toInt) (h1 : ((AzRat.toRat a : ℚ) : ℝ) - t.toInt < 1) :
    ∃ dd : ℝ, ((AzRat.toRat a : ℚ) : ℝ) = ((if decide (halfQ < f) = true then t + 1 else t).toInt : ℝ) + dd ∧ |dd| ≤ 1 / 2 ∧
      (if decide (halfQ < f) = true then dd ≤ 0 else 0 ≤ dd) ∧
      ((AzRat.toRat (if decide (halfQ < f) = true then 1 - f else f) : ℚ) : ℝ) = |dd| := by
  have hfr : ((AzRat.toRat f : ℚ) : ℝ) = ((AzRat.toRat a : ℚ) : ℝ) - t.toInt := by rw [hf]; push_cast; ring
  by_cases hup : halfQ < f
  · have hlt : (1 / 2 : ℝ) < ((AzRat.toRat f : ℚ) : ℝ) := by
      have := (ratLt_iff _ _).mp hup
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    refine ⟨((AzRat.toRat f : ℚ) : ℝ) - 1, ?_, ?_, ?_, ?_⟩
    · rw [decide_eq_true hup, ite_eq_left rfl, AzInt.toInt_add, AzInt.toInt_one, hfr]
      push_cast
      ring
    · rw [abs_le]; constructor <;> linarith
    · rw [decide_eq_true hup, ite_eq_left rfl]; linarith
    · rw [decide_eq_true hup, ite_eq_left rfl, AzRat.toRat_sub, AzRat.toRat_one, abs_of_nonpos (by linarith)]
      push_cast
      ring
  · have hle : ((AzRat.toRat f : ℚ) : ℝ) ≤ 1 / 2 := by
      have := not_lt.mp fun h => hup ((ratLt_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_le (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    refine ⟨((AzRat.toRat f : ℚ) : ℝ), ?_, ?_, ?_, ?_⟩
    · rw [decide_eq_false hup, ite_eq_right (by simp), hfr]; ring
    · rw [abs_le]; constructor <;> linarith
    · rw [decide_eq_false hup, ite_eq_right (by simp)]; linarith
    · rw [decide_eq_false hup, ite_eq_right (by simp), abs_of_nonneg (by linarith)]

/-- **`clgamBoxRat` encloses `logGamma (n/d + ib)`.** -/
theorem clgamBoxRat_spec {n : AzInt} {d : AzNat} {b : AzRat} {w : ℕ} {q : CEncl}
    (h : clgamBoxRat n d b w = some q) :
    IsC q (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) := by
  set a := AzRat.ofAzInts n d.toAzInt with ha
  have hV : 64 ≤ cgamRatPrec a b w := by have := le_cgamRatPrec a b w; omega
  have hV0 : cgamRatPrec a b w ≠ 0 := by omega
  have hB := (ratEncl_aencl b hV0).1.isEncl
  unfold clgamBoxRat at h
  dsimp only at h
  rw [← ha] at h
  by_cases hh : halfQ ≤ a
  · rw [ite_eq_left hh] at h
    exact clgamBoxE_spec_direct hV (ratEncl_aencl a hV0).1.isEncl hB h
  · rw [ite_eq_right hh] at h
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨dd, hav, hdd, hneg, hD⟩ := ratReduce_int a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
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
    exact clgamBoxE_spec_refl hV hX hB hav hdd hneg hA (by simpa using hA') h

/-- **The enclosure of `logGamma (n/d + ib)` converges.** -/
theorem clgamBoxRat_conv (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, clgamBoxRat n d b w = some (Q w) ∧
      CW (Q w) (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) (ε w) := by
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
    obtain ⟨Q, ε, tε, h⟩ := F.lbox_direct
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h, F.lt_zero_B] with w hw hB
    unfold clgamBoxRat
    dsimp only
    rw [← ha, ite_eq_left hh]
    unfold clgamBoxE
    rw [ite_eq_left hB, ite_eq_right (by simp)]
    exact hw
  · have hx : ((AzRat.toRat a : ℚ) : ℝ) < 1 / 2 := by
      have := not_le.mp fun h => hh ((ratLe_iff _ _).mpr h)
      rw [toRat_halfQ] at this
      have h' := (Rat.cast_lt (K := ℝ)).mpr this
      rwa [ratCast_half] at h'
    obtain ⟨f0, f1⟩ := ediv_floor n d
    rw [← ha] at f0 f1
    obtain ⟨dd, hav, hdd, hneg, hD⟩ := ratReduce_int a (a - (n.ediv d.toAzInt).toAzRat) (n.ediv d.toAzInt)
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
    obtain ⟨Q, ε, tε, h⟩ := F.lbox_refl hav hdd hneg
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
    unfold clgamBoxRat
    dsimp only
    rw [← ha, ite_eq_right hh]
    exact hw

/-- The bracket of the loop is valid. -/
theorem clgamRatApprox_spec {im : Bool} {n : AzInt} {d : AzNat} {b : AzRat}
    {p : ℕ} {mode : RoundingMode} {w : ℕ} (hw : 64 ≤ w)
    (h : (roundingPossible (clgamRatApprox im n d b p mode w).1 (clgamRatApprox im n d b p mode w).2 p mode).isSome = true) :
    IsBracket (clgamRatApprox im n d b p mode w)
      (partC im (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) := by
  refine firstBracket_spec (fun f hf q hq => ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  obtain ⟨box, hbox, rfl⟩ := Option.map_eq_some_iff.mp hq
  have hC := clgamBoxRat_spec hbox
  refine isBracket_listApprox_nil (A := fun _ => CEncl.part im box) hw ?_
  cases im
  · exact hC.1
  · exact hC.2

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The loop -/

/-- **A part of `ln Γ(n/d + ib)`, `b > 0`, is correctly rounded, or `NaN` if the fuel runs out.** -/
theorem lnGammaRatUpper_eq_or (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaRatUpper im fuel n d b p mode = roundVal p mode
        (some ((partC im (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) ∨
      lnGammaRatUpper im fuel n d b p mode = (AzBigExpFloat.nan, Ordering.eq) :=
  zivLoop_sound p mode (w₀ := 64) (fun _ hw hs => clgamRatApprox_spec hw hs) fuel (p + zivGuardBits) (by unfold zivGuardBits; omega)

/-- **Enough fuel gives the correctly rounded part of `ln Γ(n/d + ib)`**, `b > 0`, unless the exact part is a rounding boundary. -/
theorem lnGammaRatUpper_complete (im : Bool) (n : AzInt) (d : AzNat) {b : AzRat} (hb0 : 0 < ((AzRat.toRat b : ℚ) : ℝ)) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hvB : ((partC im (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)
      ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnGammaRatUpper im fuel n d b p mode = roundVal p mode
      (some ((partC im (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) : ℝ) : EReal)) := by
  obtain ⟨Q, ε, tε, hQ⟩ := clgamBoxRat_conv n d hb0
  have hA : ∀ᶠ w in Filter.atTop, AEncl (CEncl.part im (Q w))
      (partC im (CGamma.logGamma ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩)) (ε w) := by
    filter_upwards [hQ] with w hw
    cases im
    · exact hw.2.1
    · exact hw.2.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQ
  obtain ⟨f, hNf, hs⟩ := enclFam_isSome_exists tε hA p mode hvB (p + zivGuardBits) (by unfold zivGuardBits; omega) N
  have hsome : (roundingPossible (clgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).1
      (clgamRatApprox im n d b p mode ((p + zivGuardBits) * 2 ^ f)).2 p mode).isSome = true := by
    unfold clgamRatApprox
    exact firstBracket_isSome (f := fun _ => (clgamBoxRat n d b ((p + zivGuardBits) * 2 ^ f)).map fun q =>
        listApprox [] (fun _ => CEncl.part im q) ((p + zivGuardBits) * 2 ^ f)) (by simp)
      (q := listApprox [] (fun w => CEncl.part im (Q w)) ((p + zivGuardBits) * 2 ^ f)) (by rw [(hN _ hNf).1]; rfl) hs
  exact ⟨f, fun fuel hfuel => zivLoop_complete p mode (w₀ := 64) (fun _ hw hs => clgamRatApprox_spec hw hs) f (p + zivGuardBits)
    (by unfold zivGuardBits; omega) hsome fuel hfuel⟩

/-! ### The parts -/

theorem lnGamma_ratCVal_axis {w : AzGaussianRat} (h0 : w.im.num = 0) :
    CSpec.lnGamma (ratCVal w) = (Spec.lnAbsGamma ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal),
      CSpec.lnGammaAxisIm ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal)) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.im).mpr h0
  unfold ratCVal
  rw [hb, EReal.coe_zero]
  exact CSpec.lnGamma_axis _

theorem lnGamma_ratCVal_off (im : Bool) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) :
    partV im (CSpec.lnGamma (ratCVal w))
      = some ((partC im (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) : ℝ) : EReal) := by
  have hb : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
  unfold ratCVal
  rw [CSpec.lnGamma_coe hb]
  cases im <;> rfl

/-- The imaginary part at a real `w` is correctly rounded. -/
theorem lnGammaRatAxisIm_eq (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaRatAxisIm w p mode = roundVal p mode (CSpec.lnGammaAxisIm ((((AzRat.toRat w.re : ℚ) : ℝ) : ℝ) : EReal)) := by
  unfold lnGammaRatAxisIm CSpec.lnGammaAxisIm
  rw [ite_eq_right (EReal.coe_ne_top _), ite_eq_right (EReal.coe_ne_bot _), EReal.toReal_coe]
  by_cases hz : w.re.num = 0
  · have h0 : ((AzRat.toRat w.re : ℚ) : ℝ) = 0 := (AzRat.toRat_eq_zero_iff w.re).mpr hz
    rw [ite_eq_left hz, h0, ite_eq_right (lt_irrefl _), ite_eq_left ⟨0, by simp⟩, roundVal_none]
  rw [ite_eq_right hz]
  by_cases hs : w.re.sign = true
  · rw [ite_eq_left hs, ite_eq_left ((toRat_sign_iff w.re hz).mp hs), roundVal_zero]
  have hneg : ((AzRat.toRat w.re : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.re hz (by simpa using hs)
  rw [ite_eq_right hs, ite_eq_right (not_lt.mpr hneg.le)]
  by_cases hd : w.re.den = 1
  · rw [ite_eq_left hd, ite_eq_left (gammaRat_pole hz ⟨hd, by simpa using hs⟩).2, roundVal_none]
  · have hint : ¬ ∃ k : ℤ, ((AzRat.toRat w.re : ℚ) : ℝ) = k := fun hk =>
      gammaRat_not_pole hz (fun hc => hd hc.1) ⟨hneg, hk⟩
    rw [ite_eq_right hd, ite_eq_right hint, piIntPrecRound_eq]
    obtain ⟨f0, f1⟩ := ediv_floor w.num.re w.den
    have hfl : ⌊((AzRat.toRat w.re : ℚ) : ℝ)⌋ = (w.num.re.ediv w.den.toAzInt).toInt := by
      rw [Int.floor_eq_iff]
      constructor
      · exact sub_nonneg.mp f0
      · have : ((AzRat.toRat w.re : ℚ) : ℝ) - ((w.num.re.ediv w.den.toAzInt).toInt : ℝ) < 1 := f1
        linarith
    rw [hfl]

/-- The imaginary part on the real axis involves no fuel. -/
theorem lnGammaGaussianRatPart_im_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaGaussianRatPart true fuel w p mode = roundVal p mode (partV true (CSpec.lnGamma (ratCVal w))) := by
  unfold lnGammaGaussianRatPart
  rw [ite_eq_left h0, lnGamma_ratCVal_axis h0]
  simp only [↓reduceIte, partV]
  exact lnGammaRatAxisIm_eq w p mode

/-- The real part on the real axis is the real function. -/
theorem lnGammaGaussianRatPart_re_axis (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num = 0) (p : ℕ) (mode : RoundingMode) :
    lnGammaGaussianRatPart false fuel w p mode = (AzBigExpFloat.lnAbsGammaRatPrecRoundFuel fuel w.re p mode).1 := by
  unfold lnGammaGaussianRatPart
  rw [ite_eq_left h0]
  rfl

/-- A part off the real axis. -/
theorem lnGammaGaussianRatPart_off (im : Bool) (fuel : ℕ) {w : AzGaussianRat} (h0 : w.im.num ≠ 0) (p : ℕ) (mode : RoundingMode) :
    lnGammaGaussianRatPart im fuel w p mode = if w.im.sign = true then lnGammaRatUpper im fuel w.num.re w.den w.im p mode
      else if im = true then negRounded (lnGammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
      else lnGammaRatUpper false fuel w.num.re w.den (-w.im) p mode := by
  unfold lnGammaGaussianRatPart
  rw [ite_eq_right h0]

/-- **A part of `ln Γ(w)` is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if the fuel runs out.** -/
theorem lnGammaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnGammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.lnGamma (ratCVal w))) ∨
      lnGammaGaussianRatPart im fuel w p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · rw [lnGammaGaussianRatPart_re_axis fuel h0, lnGamma_ratCVal_axis h0]
      exact (AzBigExpFloat.lnAbsGammaRatPrecRoundFuel_eq_or fuel w.re p mode).imp id And.left
    · exact Or.inl (lnGammaGaussianRatPart_im_axis fuel h0 p mode)
  · rw [lnGammaGaussianRatPart_off im fuel h0, lnGamma_ratCVal_off im h0]
    have hbne : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
    by_cases hs : w.im.sign = true
    · rw [ite_eq_left hs]
      exact lnGammaRatUpper_eq_or im fuel w.num.re w.den w.im p mode
    · rw [ite_eq_right hs]
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hconj : CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩
          = (starRingEnd ℂ) (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by
        rw [hneg, Rat.cast_neg]
        exact CGamma.logGamma_conj (z := ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)
          (Complex.mem_slitPlane_iff.mpr (Or.inr hbne))
      cases im
      · rw [ite_eq_right (by simp)]
        rcases lnGammaRatUpper_eq_or false fuel w.num.re w.den (-w.im) p mode with h | h
        · left
          rw [h]
          show roundVal p mode (some ((partC false (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
          rw [hconj]
          simp [partC]
        · exact Or.inr h
      · rw [ite_eq_left rfl]
        rcases lnGammaRatUpper_eq_or true fuel w.num.re w.den (-w.im) p (-mode) with h | h
        · left
          rw [h]
          show negRounded (roundVal p (-mode)
            (some ((partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
          rw [hconj]
          have e : partC true ((starRingEnd ℂ) (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
              = -partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by simp [partC]
          rw [e]
          have hn := roundVal_neg p mode (-partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
          rw [neg_neg] at hn
          rw [hn]
          rfl
        · right
          rw [h]
          rfl

/-- **Enough fuel gives the correctly rounded part of `ln Γ(w)`**, unless the exact part is a rounding boundary. -/
theorem lnGammaGaussianRatPart_complete (im : Bool) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ v : ℝ, partV im (CSpec.lnGamma (ratCVal w)) = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnGammaGaussianRatPart im fuel w p mode = roundVal p mode (partV im (CSpec.lnGamma (ratCVal w))) := by
  by_cases h0 : w.im.num = 0
  · cases im
    · obtain ⟨F, hF⟩ := AzBigExpFloat.lnAbsGammaRatPrecRoundFuel_zivSpec.complete w.re p mode (by
        have := lnGamma_ratCVal_axis h0
        intro v hv
        exact hB v (by rw [this]; exact hv))
      exact ⟨F, fun fuel hfuel => by rw [lnGammaGaussianRatPart_re_axis fuel h0, hF fuel hfuel, lnGamma_ratCVal_axis h0]; rfl⟩
    · exact ⟨0, fun fuel _ => lnGammaGaussianRatPart_im_axis fuel h0 p mode⟩
  · have hv := lnGamma_ratCVal_off im h0
    have hbne : ((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 := fun h => h0 ((AzRat.toRat_eq_zero_iff w.im).mp (by exact_mod_cast h))
    have hB' := hB _ hv
    rw [hv]
    by_cases hs : w.im.sign = true
    · have hb0 : 0 < ((AzRat.toRat w.im : ℚ) : ℝ) := (toRat_sign_iff w.im h0).mp hs
      obtain ⟨F, hF⟩ := lnGammaRatUpper_complete im w.num.re w.den hb0 p mode hB'
      exact ⟨F, fun fuel hfuel => by rw [lnGammaGaussianRatPart_off im fuel h0, ite_eq_left hs]; exact hF fuel hfuel⟩
    · have hbn : ((AzRat.toRat w.im : ℚ) : ℝ) < 0 := toRat_neg_of_sign_false w.im h0 (by simpa using hs)
      have hneg : AzRat.toRat (-w.im) = -AzRat.toRat w.im := AzRat.toRat_neg _
      have hb0 : 0 < ((AzRat.toRat (-w.im) : ℚ) : ℝ) := by rw [hneg, Rat.cast_neg]; linarith
      have hconj : CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩
          = (starRingEnd ℂ) (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by
        rw [hneg, Rat.cast_neg]
        exact CGamma.logGamma_conj (z := ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩)
          (Complex.mem_slitPlane_iff.mpr (Or.inr hbne))
      cases im
      · have e : partC false (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = partC false (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := lnGammaRatUpper_complete false w.num.re w.den hb0 p mode (by
          show ((partC false (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          rw [e]; exact hB')
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [lnGammaGaussianRatPart_off false fuel h0, ite_eq_right hs, ite_eq_right (by simp), hF fuel hfuel]
        show roundVal p mode (some ((partC false (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal)) = _
        rw [e]
      · have e : partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩)
            = -partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩) := by rw [hconj]; simp [partC]
        obtain ⟨F, hF⟩ := lnGammaRatUpper_complete true w.num.re w.den hb0 p (-mode) (by
          show ((partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal) ∉ _
          intro h
          have := floatSet_neg_mem (p + 1) h
          rw [e, EReal.coe_neg, neg_neg] at this
          exact hB' this)
        refine ⟨F, fun fuel hfuel => ?_⟩
        rw [lnGammaGaussianRatPart_off true fuel h0, ite_eq_right hs, ite_eq_left rfl, hF fuel hfuel]
        show negRounded (roundVal p (-mode)
          (some ((partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat (-w.im) : ℚ) : ℝ)⟩) : ℝ) : EReal))) = _
        rw [e]
        have hn := roundVal_neg p mode (-partC true (CGamma.logGamma ⟨((AzRat.toRat w.re : ℚ) : ℝ), ((AzRat.toRat w.im : ℚ) : ℝ)⟩))
        rw [neg_neg] at hn
        rw [hn]
        rfl

/-! ### The two parts -/

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnGammaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (w : AzGaussianRat) : lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
    = pair (lnGammaGaussianRatPart false fuel.1 w pRe mRe) (lnGammaGaussianRatPart true fuel.2 w pIm mIm) := by
  unfold lnGammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ln Γ(w)` with explicit fuel**: each part is the correctly rounded part of `CSpec.lnGamma`, or `NaN` if its fuel runs out. -/
theorem lnGammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (w : AzGaussianRat) :
    (((lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnGamma (ratCVal w)).1 ∨
      ((lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.re, (lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnGamma (ratCVal w)).2 ∨
      ((lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).1.im, (lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [lnGammaGaussianRatPrecRoundFuel_eq]
  exact ⟨lnGammaGaussianRatPart_eq_or false fuel.1 w pRe mRe, lnGammaGaussianRatPart_eq_or true fuel.2 w pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `ln Γ(w)`**, unless a part of the exact value is a rounding boundary. -/
theorem lnGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat)
    (h1 : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).2 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.lnGamma (ratCVal w)).1) (roundVal pIm mIm (CSpec.lnGamma (ratCVal w)).2) := by
  obtain ⟨F1, hF1⟩ := lnGammaGaussianRatPart_complete false w pRe mRe h1
  obtain ⟨F2, hF2⟩ := lnGammaGaussianRatPart_complete true w pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnGammaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

/-! ### `ln |Γ(w)|` -/

/-- **`ln |Γ(w)|` with explicit fuel** is the correctly rounded real part of `CSpec.lnGamma`, or `NaN` if the fuel runs out. -/
theorem lnAbsGammaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode = roundVal p mode (CSpec.lnGamma (ratCVal w)).1 ∨
      lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold lnAbsGammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact lnGammaGaussianRatPart_eq_or false fuel w p mode

/-- **Enough fuel gives the correctly rounded `ln |Γ(w)|`**, unless the exact value is a rounding boundary. -/
theorem lnAbsGammaGaussianRatPrecRoundFuel_complete (w : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ v : ℝ, (CSpec.lnGamma (ratCVal w)).1 = some (v : EReal) → ((v : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel → lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode = roundVal p mode (CSpec.lnGamma (ratCVal w)).1 := by
  obtain ⟨F, hF⟩ := lnGammaGaussianRatPart_complete false w p mode h
  refine ⟨F, fun fuel hfuel => ?_⟩
  unfold lnAbsGammaGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact hF fuel hfuel

end Azurite.AzComplexBigExpFloat
