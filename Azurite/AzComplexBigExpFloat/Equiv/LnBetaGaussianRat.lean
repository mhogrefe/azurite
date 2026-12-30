/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnBetaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.LnBeta
public import Azurite.AzComplexBigExpFloat.Equiv.BetaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.LnGammaGaussianRat
public import Azurite.AzBigExpFloat.Equiv.LnBetaRat

@[expose] public section

/-!
# The logarithm of the complex Beta function at Gaussian rationals: correctness

The value is `CSpec.lnBeta` at the values of the arguments (`ratCVal` for a Gaussian rational).

* `clgamRatAny_spec`, `clgamRatAny_conv`, `clbetaBoxRat_spec`, `clbetaBoxRat_conv`: the enclosures hold the values and converge;
* `lnBetaGaussianRatPart_cases`: a part is exact, or that of the real function, or that of the loop;
* `lnBetaGaussianRatPart_eq_or`, `lnBetaGaussianRatPart_complete`, and the theorems `…PrecRoundFuel_eq_or`,
  `…PrecRoundFuel_complete` for `lnBetaGaussianRat`, `lnAbsBetaGaussianRat`, `lnBetaFloatGaussianRat`, `lnAbsBetaFloatGaussianRat`.
-/

namespace Azurite

namespace AzBigExpFloat

open Filter Topology

theorem axisKQ_spec (z : AzGaussianRat)
    (h : 0 < ((AzRat.toRat z.re : ℚ) : ℝ) ∨ (((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k)) :
    (axisKQ z).toInt = axisKv ((AzRat.toRat z.re : ℚ) : ℝ) := by
  unfold axisKQ axisKv
  rcases h with hp | ⟨hn, -⟩
  · rw [ite_eq_left ((ratPos_iff _).mpr hp), ite_eq_left hp]
    rfl
  · have hnl : ¬ 0 < z.re := fun hc => absurd ((ratPos_iff _).mp hc) (by linarith)
    rw [ite_eq_right hnl, ite_eq_right (by linarith)]
    obtain ⟨f0, f1⟩ : 0 ≤ ((AzRat.toRat z.re : ℚ) : ℝ) - ((z.num.re.ediv z.den.toAzInt).toInt : ℝ) ∧
        ((AzRat.toRat z.re : ℚ) : ℝ) - ((z.num.re.ediv z.den.toAzInt).toInt : ℝ) < 1 := ediv_floor z.num.re z.den
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm

/-- The enclosure of the imaginary part on the real axis. -/
theorem axisImQ_spec (z : AzGaussianRat)
    (h : 0 < ((AzRat.toRat z.re : ℚ) : ℝ) ∨ (((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k)) {w : ℕ}
    (hw : 64 ≤ w) :
    AEncl (if 0 < z.re then ptEncl zero else piInt w (z.num.re.ediv z.den.toAzInt))
      (if 0 < ((AzRat.toRat z.re : ℚ) : ℝ) then 0 else Real.pi * ⌊((AzRat.toRat z.re : ℚ) : ℝ)⌋)
      (48 * |((z.num.re.ediv z.den.toAzInt).toInt : ℝ)| * (1 / 2 : ℝ) ^ w) := by
  rcases h with hp | ⟨hn, -⟩
  · rw [ite_eq_left ((ratPos_iff _).mpr hp), ite_eq_left hp]
    exact ⟨0, 0, toVal_zero_real, toVal_zero_real, le_rfl, le_rfl, by simp⟩
  · have hnl : ¬ 0 < z.re := fun hc => absurd ((ratPos_iff _).mp hc) (by linarith)
    obtain ⟨f0, f1⟩ : 0 ≤ ((AzRat.toRat z.re : ℚ) : ℝ) - ((z.num.re.ediv z.den.toAzInt).toInt : ℝ) ∧
        ((AzRat.toRat z.re : ℚ) : ℝ) - ((z.num.re.ediv z.den.toAzInt).toInt : ℝ) < 1 := ediv_floor z.num.re z.den
    have hfl : ⌊((AzRat.toRat z.re : ℚ) : ℝ)⌋ = (z.num.re.ediv z.den.toAzInt).toInt :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [ite_eq_right hnl, ite_eq_right (by linarith), hfl]
    exact piInt_aencl hw _

/-- **`clgamRatAny` encloses `ln Γ`**, away from the poles on the real axis. -/
theorem clgamRatAny_spec (z : AzGaussianRat)
    (h0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) ∨
      (((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k)) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : clgamRatAny z w = some q) :
    IsC q (CGamma.logGamma ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩) := by
  unfold clgamRatAny at h
  by_cases h1 : 0 < z.im
  · rw [ite_eq_left h1] at h
    exact clgamBoxRat_spec h
  rw [ite_eq_right h1] at h
  by_cases h2 : z.im < 0
  · rw [ite_eq_left h2] at h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have hy0 : 0 < -((AzRat.toRat z.im : ℚ) : ℝ) := by linarith [(ratNeg_iff _).mp h2]
    have := conjC_isC (clgamBoxRat_spec hq')
    rw [toRat_neg_cast, ← CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr hy0.ne'))] at this
    have e := conj_mk_neg ((AzRat.toRat z.re : ℚ) : ℝ) ((AzRat.toRat z.im : ℚ) : ℝ)
    exact e ▸ this
  rw [ite_eq_right h2] at h
  have hy0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 :=
    le_antisymm (not_lt.mp fun hc => h1 ((ratPos_iff _).mpr hc)) (not_lt.mp fun hc => h2 ((ratNeg_iff _).mpr hc))
  have hc := h0 hy0
  have hpos : decide (0 < z.re) = true → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) := fun hd => (ratPos_iff _).mp (of_decide_eq_true hd)
  have hneg : decide (0 < z.re) = false → ((AzRat.toRat z.re : ℚ) : ℝ) < 0 := fun hf => by
    rcases hc with hp | hn
    · rw [decide_eq_true ((ratPos_iff _).mpr hp)] at hf
      exact Bool.noConfusion hf
    · exact hn.1
  rw [hy0, logGamma_real hc]
  refine realLn_spec (v := Real.Gamma ((AzRat.toRat z.re : ℚ) : ℝ)) (fun neg b hnb => ?_) (axisImQ_spec z hc hw).isEncl hw h
  have := gammaRatCore_spec z.re hpos hneg hw hnb
  simp only [gammaVal, Bool.false_eq_true, ↓reduceIte] at this
  have hp := pos_of_isEnclPos this
  have e : (if neg then (-1 : ℝ) else 1) * Real.Gamma ((AzRat.toRat z.re : ℚ) : ℝ) = |Real.Gamma ((AzRat.toRat z.re : ℚ) : ℝ)| := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hp ⊢
      exact (abs_of_pos hp).symm
    · simp only [↓reduceIte, neg_mul, one_mul] at hp ⊢
      exact (abs_of_neg (by linarith)).symm
  rwa [e] at this

/-- **The enclosures `clgamRatAny` converge** away from the poles on the real axis. -/
theorem clgamRatAny_conv (z : AzGaussianRat)
    (h0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) ∨
      (((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, clgamRatAny z w = some (Q w) ∧
      CW (Q w) (CGamma.logGamma ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩) (ε w) := by
  by_cases h1 : 0 < z.im
  · obtain ⟨Q, ε, tε, h⟩ := clgamBoxRat_conv z.num.re z.den ((ratPos_iff _).mp h1)
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold clgamRatAny
    rw [ite_eq_left h1]
    exact hw
  by_cases h2 : z.im < 0
  · have hy0 : 0 < -((AzRat.toRat z.im : ℚ) : ℝ) := by linarith [(ratNeg_iff _).mp h2]
    obtain ⟨Q, ε, tε, h⟩ := clgamBoxRat_conv z.num.re z.den (b := -z.im) (by rw [toRat_neg_cast]; exact hy0)
    refine ⟨fun w => conjC (Q w), ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold clgamRatAny
    rw [ite_eq_right h1, ite_eq_left h2, hw.1]
    refine ⟨rfl, ?_⟩
    have := hw.2.conj
    rw [toRat_neg_cast, ← CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr hy0.ne'))] at this
    have e := conj_mk_neg ((AzRat.toRat z.re : ℚ) : ℝ) ((AzRat.toRat z.im : ℚ) : ℝ)
    exact e ▸ this
  have hy0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 :=
    le_antisymm (not_lt.mp fun hc => h1 ((ratPos_iff _).mpr hc)) (not_lt.mp fun hc => h2 ((ratNeg_iff _).mpr hc))
  have hc := h0 hy0
  have hpos : decide (0 < z.re) = true → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) := fun hd => (ratPos_iff _).mp (of_decide_eq_true hd)
  have hneg : decide (0 < z.re) = false → ((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k := fun hf => by
    rcases hc with hp | hn
    · rw [decide_eq_true ((ratPos_iff _).mpr hp)] at hf
      exact Bool.noConfusion hf
    · exact hn
  have hcore : CoreConv (gammaRatCore false z.re (gammaRatExp z.re) (decide (0 < z.re))) (Real.Gamma ((AzRat.toRat z.re : ℚ) : ℝ)) := by
    have := gammaRatCore_conv false z.re (gammaRatExp z.re) hpos hneg
    simp only [gammaVal, Bool.false_eq_true, ↓reduceIte] at this
    exact this
  obtain ⟨E, tE, hE⟩ := coreConv_ln hcore (gamma_ne_zero_of_nonpole hc)
  refine ⟨fun w => (realLn (gammaRatCore false z.re (gammaRatExp z.re) (decide (0 < z.re)) w)
      (if 0 < z.re then ptEncl zero else piInt w (z.num.re.ediv z.den.toAzInt)) w).getD (ptEncl zero, ptEncl zero),
    fun w => E w + 48 * |((z.num.re.ediv z.den.toAzInt).toInt : ℝ)| * (1 / 2 : ℝ) ^ w, ?_, ?_⟩
  · have t := tE.add (tendsto_half_pow.const_mul (48 * |((z.num.re.ediv z.den.toAzInt).toInt : ℝ)|))
    simp only [mul_zero, add_zero] at t
    exact t
  · filter_upwards [hE, eventually_ge_atTop 64] with w hw h64
    obtain ⟨neg, b, hcw, hA⟩ := hw
    unfold clgamRatAny
    rw [ite_eq_right h1, ite_eq_right h2, hcw, hy0, logGamma_real hc]
    have hI0 := axisImQ_spec z hc h64
    refine ⟨rfl, hA.mono (by linarith [hI0.width_nonneg]), hI0.mono (by linarith [hA.width_nonneg])⟩

theorem mk_add_cast (a b : AzGaussianRat) :
    (⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩ + ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩ : ℂ)
      = ⟨((AzRat.toRat (a + b).re : ℚ) : ℝ), ((AzRat.toRat (a + b).im : ℚ) : ℝ)⟩ := by
  rw [re_add_cast, im_add_cast]
  rfl

/-- **`clbetaBoxRat` encloses `ln B(a, b)`**, when none of `a`, `b`, `a + b` is a pole of `Γ`. -/
theorem clbetaBoxRat_spec {a b : AzGaussianRat}
    (h1 : ((AzRat.toRat a.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat a.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) ≠ k))
    (h2 : ((AzRat.toRat b.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k))
    (h3 : ((AzRat.toRat a.im : ℚ) : ℝ) + ((AzRat.toRat b.im : ℚ) : ℝ) = 0 →
      0 < ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧
        ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k)) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : clbetaBoxRat a b w = some q) :
    IsC q (lnBetaC ⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
      ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩) := by
  unfold lnBetaC
  rw [mk_add_cast]
  exact clbetaSub_spec (by omega) (fun _ hp => clgamRatAny_spec a h1 hw hp) (fun _ hp => clgamRatAny_spec b h2 hw hp)
    (fun _ hp => clgamRatAny_spec (a + b) (by rw [re_add_cast, im_add_cast]; exact h3) hw hp) h

/-- **The enclosures `clbetaBoxRat` converge** when none of `a`, `b`, `a + b` is a pole of `Γ`. -/
theorem clbetaBoxRat_conv {a b : AzGaussianRat}
    (h1 : ((AzRat.toRat a.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat a.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) ≠ k))
    (h2 : ((AzRat.toRat b.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k))
    (h3 : ((AzRat.toRat a.im : ℚ) : ℝ) + ((AzRat.toRat b.im : ℚ) : ℝ) = 0 →
      0 < ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧
        ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, clbetaBoxRat a b w = some (Q w) ∧
      CW (Q w) (lnBetaC ⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
        ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩) (ε w) := by
  unfold lnBetaC
  rw [mk_add_cast]
  exact clbetaSub_conv (V := fun w => w + 64) (fun w => le_rfl) (clgamRatAny_conv a h1) (clgamRatAny_conv b h2)
    (clgamRatAny_conv (a + b) (by rw [re_add_cast, im_add_cast]; exact h3))

end AzBigExpFloat

namespace AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

/-! ### Two Gaussian rationals -/

/-- **A part of `ln B(a, b)`** for Gaussian rationals is exact, or that of the real function, or that of the loop on enclosures that
hold the value and converge to it. -/
theorem lnBetaGaussianRatPart_cases (im : Bool) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∀ fuel, lnBetaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (ratCVal a) (ratCVal b)))) ∨
    (partV im (CSpec.lnBeta (ratCVal a) (ratCVal b))
          = Spec.lnAbsBeta (((AzRat.toRat a.re : ℚ) : ℝ) : EReal) (((AzRat.toRat b.re : ℚ) : ℝ) : EReal) ∧
        ∀ fuel, lnBetaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.lnAbsBetaRatPrecRoundFuel fuel a.re b.re p mode).1) ∨
    (∃ z : ℂ, partV im (CSpec.lnBeta (ratCVal a) (ratCVal b)) = some ((partC im z : ℝ) : EReal) ∧
        (∀ fuel, lnBetaGaussianRatPart im fuel a b p mode = boxLoop im (clbetaBoxRat a b) fuel p mode) ∧
        (∀ w q, 64 ≤ w → clbetaBoxRat a b w = some q → IsC q z) ∧
        ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ᶠ w in atTop, clbetaBoxRat a b w = some (Q w) ∧ CW (Q w) z (ε w)) := by
  unfold CSpec.lnBeta
  set x : ℝ := ((AzRat.toRat a.re : ℚ) : ℝ) with hxd
  set y : ℝ := ((AzRat.toRat a.im : ℚ) : ℝ) with hyd
  set u : ℝ := ((AzRat.toRat b.re : ℚ) : ℝ) with hud
  set v : ℝ := ((AzRat.toRat b.im : ℚ) : ℝ) with hvd
  have hcva : ratCVal a = (some (x : EReal), some (y : EReal)) := rfl
  have hcvb : ratCVal b = (some (u : EReal), some (v : EReal)) := rfl
  rw [hcva, hcvb, CSpec.fin2_coe]
  have hpa : (decide (a.im.num = 0) && isPoleQ a.re) = true ↔ CSpec.IsPole ⟨x, y⟩ := by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff]
    rfl
  have hpb : (decide (b.im.num = 0) && isPoleQ b.re) = true ↔ CSpec.IsPole ⟨u, v⟩ := by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff]
    rfl
  have hps : (decide ((a + b).im.num = 0) && isPoleQ (a + b).re) = true ↔ CSpec.IsPole (⟨x, y⟩ + ⟨u, v⟩) := by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff, re_add_cast, im_add_cast]
    rfl
  have hsz : (a + b).im.num = 0 ↔ y + v = 0 := by rw [zeroQ_iff, im_add_cast]
  by_cases hpole : ((decide (a.im.num = 0) && isPoleQ a.re) || (decide (b.im.num = 0) && isPoleQ b.re)) = true
  · left
    intro fuel
    have e : lnBetaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold lnBetaGaussianRatPart
      rw [ite_eq_left hpole]
    have e2 : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = (none, none) := by
      unfold CSpec.lnBetaFin
      rw [Bool.or_eq_true, hpa, hpb] at hpole
      rw [ite_eq_left hpole]
    rw [e, e2]
    cases im <;> rfl
  have hnp : ¬(CSpec.IsPole ⟨x, y⟩ ∨ CSpec.IsPole ⟨u, v⟩) := fun hc => hpole (by rw [Bool.or_eq_true, hpa, hpb]; exact hc)
  by_cases hsum : (decide ((a + b).im.num = 0) && isPoleQ (a + b).re) = true
  · left
    intro fuel
    have e : lnBetaGaussianRatPart im fuel a b p mode
        = if im = true then (AzBigExpFloat.nan, Ordering.eq) else (.infinity false, .eq) := by
      unfold lnBetaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_left hsum]
    have e2 : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = (some ⊥, none) := by
      unfold CSpec.lnBetaFin
      rw [ite_eq_right hnp, ite_eq_left (hps.mp hsum)]
    rw [e, e2]
    cases im
    · simp [partV]
    · simp [partV]
  set L : ℂ := lnBetaC ⟨x, y⟩ ⟨u, v⟩ with hL
  have hval : CSpec.lnBetaFin ⟨x, y⟩ ⟨u, v⟩ = CVal.ofComplex L := by
    unfold CSpec.lnBetaFin
    rw [ite_eq_right hnp, ite_eq_right (fun hc => hsum (hps.mpr hc))]
  rw [hval]
  have hpart : partV im (CVal.ofComplex L) = some ((partC im L : ℝ) : EReal) := by cases im <;> rfl
  rw [not_or] at hnp
  have c1 : y = 0 → 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k) := fun h0 => nonpole_cases fun hc => hnp.1 ⟨h0, hc⟩
  have c2 : v = 0 → 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k) := fun h0 => nonpole_cases fun hc => hnp.2 ⟨h0, hc⟩
  have c3 : y + v = 0 → 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k) := fun h0 => nonpole_cases fun hc => hsum (by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff, re_add_cast, im_add_cast]
    exact ⟨h0, hc⟩)
  have ks : ∀ h : 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k), (axisKQ (a + b)).toInt = axisKv (x + u) := fun h => by
    have := axisKQ_spec (a + b) (by rw [re_add_cast]; exact h)
    rwa [re_add_cast] at this
  by_cases haxis : (decide (a.im.num = 0) && decide (b.im.num = 0)) = true
  · have haxis' := haxis
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, zeroQ_iff, zeroQ_iff] at haxis'
    obtain ⟨hy0, hv0⟩ : y = 0 ∧ v = 0 := haxis'
    have k1 := c1 hy0
    have k2 := c2 hv0
    have k3 := c3 (by rw [hy0, hv0, add_zero])
    have hLr : L = ⟨Real.log |Real.Gamma x * Real.Gamma u / Real.Gamma (x + u)|,
        Real.pi * ((axisKv x + axisKv u - axisKv (x + u) : ℤ) : ℝ)⟩ := by
      rw [hL, hy0, hv0]
      exact lnBetaC_axis k1 k2 k3
    cases im
    · right
      left
      refine ⟨?_, fun fuel => ?_⟩
      · rw [hpart, spec_lnAbsBeta_coe k1 k2 k3, hLr]
        rfl
      · unfold lnBetaGaussianRatPart
        rw [ite_eq_right hpole, ite_eq_right hsum, ite_eq_left haxis, ite_eq_right (by simp)]
    · left
      intro fuel
      have e : lnBetaGaussianRatPart true fuel a b p mode = piIntPrecRound (axisKQ a + axisKQ b - axisKQ (a + b)) p mode := by
        unfold lnBetaGaussianRatPart
        rw [ite_eq_right hpole, ite_eq_right hsum, ite_eq_left haxis, ite_eq_left rfl]
      rw [e, hpart, piIntPrecRound_eq, AzInt.toInt_sub, AzInt.toInt_add, axisKQ_spec a k1, axisKQ_spec b k2, ks k3, hLr]
      rfl
  have hnr : ¬(y = 0 ∧ v = 0) := fun hc => haxis (by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, zeroQ_iff, zeroQ_iff]
    exact hc)
  by_cases hconj : (im && decide ((a + b).im.num = 0) && decide (a.re = b.re)) = true
  · left
    intro fuel
    have e : lnBetaGaussianRatPart im fuel a b p mode = piIntPrecRound (-axisKQ (a + b)) p mode := by
      unfold lnBetaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_left hconj]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hsz] at hconj
    obtain ⟨⟨him, hs0⟩, hre⟩ := hconj
    subst him
    have hxu : u = x := by rw [hud, hxd, hre]
    have hvy : v = -y := by linarith
    have hy0 : y ≠ 0 := fun hc => hnr ⟨hc, by rw [hvy, hc, neg_zero]⟩
    have k3 := c3 hs0
    have hLi : partC true L = Real.pi * ((-axisKv (x + u) : ℤ) : ℝ) := by
      rw [hL, hvy, hxu]
      rw [hxu] at k3
      simpa [partC] using lnBetaC_conj_im hy0 k3
    rw [e, hpart, piIntPrecRound_eq, AzInt.toInt_neg, ks k3, hLi]
  by_cases hunit : (!im && lnBetaUnitQ a.re a.im b.re b.im) = true
  · left
    intro fuel
    have e : lnBetaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold lnBetaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_right hconj, ite_eq_left hunit]
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hunit
    obtain ⟨him, hun⟩ := hunit
    subst him
    have e2 : partC false L = 0 := by
      have := lnBetaUnitQ_spec hnr hun
      simp only [partC, Bool.false_eq_true, ↓reduceIte]
      exact this
    rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  right
  right
  refine ⟨L, hpart, fun fuel => ?_, fun w q hw hq => clbetaBoxRat_spec c1 c2 c3 hw hq, clbetaBoxRat_conv c1 c2 c3⟩
  unfold lnBetaGaussianRatPart
  rw [ite_eq_right hpole, ite_eq_right hsum, ite_eq_right haxis, ite_eq_right hconj, ite_eq_right hunit]

/-- **A part of `ln B(a, b)` for Gaussian rationals is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if the fuel runs out.** -/
theorem lnBetaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnBetaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (ratCVal a) (ratCVal b))) ∨
      lnBetaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  rcases lnBetaGaussianRatPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨z, hV, h, hbox, -⟩
  · exact Or.inl (h fuel)
  · rw [hV, h fuel]
    exact AzBigExpFloat.lnAbsBetaRatPrecRoundFuel_zivSpec.sound fuel (a.re, b.re) p mode
  · rw [hV, h fuel]
    exact boxLoop_eq_or im fuel hbox p mode

/-- **Enough fuel gives the correctly rounded part of `ln B(a, b)`** for Gaussian rationals, unless the exact part is a rounding
boundary. -/
theorem lnBetaGaussianRatPart_complete (im : Bool) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.lnBeta (ratCVal a) (ratCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnBetaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (ratCVal a) (ratCVal b))) := by
  rcases lnBetaGaussianRatPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨z, hV, h, hbox, hconv⟩
  · exact ⟨0, fun fuel _ => h fuel⟩
  · rw [hV] at hB ⊢
    obtain ⟨F, hF⟩ := AzBigExpFloat.lnAbsBetaRatPrecRoundFuel_zivSpec.complete (a.re, b.re) p mode hB
    exact ⟨F, fun fuel hfuel => by rw [h fuel]; exact hF fuel hfuel⟩
  · obtain ⟨F, hF⟩ := boxLoop_complete im hbox hconv p mode (hB _ hV)
    exact ⟨F, fun fuel hfuel => by rw [h fuel, hV]; exact hF fuel hfuel⟩

/-! ### A float and a Gaussian rational -/

/-- At a finite float the function is that of the Gaussian rational that the float is. -/
theorem lnBetaFloatGaussianRatPart_finite (im : Bool) {a : AzComplexBigExpFloat} (hf : a.isFinite = true) (b : AzGaussianRat)
    (p : ℕ) (mode : RoundingMode) :
    ∃ q : AzGaussianRat, ratCVal q = toCVal a ∧
      ∀ fuel, lnBetaFloatGaussianRatPart im fuel a b p mode = lnBetaGaussianRatPart im fuel q b p mode := by
  obtain ⟨f1, f2⟩ := (isFinite_iff a).mp hf
  obtain ⟨x, hx, ex⟩ := exists_toAzRat? (toVal_of_isFinite f1)
  obtain ⟨y, hy, ey⟩ := exists_toAzRat? (toVal_of_isFinite f2)
  refine ⟨.ofParts x y, ?_, ?_⟩
  · unfold ratCVal toCVal
    rw [AzGaussianRat.re_ofParts, AzGaussianRat.im_ofParts, ex, ey, toVal_of_isFinite f1, toVal_of_isFinite f2]
  · intro fuel
    unfold lnBetaFloatGaussianRatPart
    rw [hx, hy]

/-- At a float that is not finite the result is `NaN`, and `ln B` has no value. -/
theorem lnBetaFloatGaussianRatPart_not_finite (im : Bool) (fuel : ℕ) {a : AzComplexBigExpFloat} (hf : a.isFinite = false)
    (b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnBetaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (ratCVal b))) := by
  have hv : CSpec.lnBeta (toCVal a) (ratCVal b) = (none, none) := by
    refine CSpec.fin2_none_of fun x y u v hc => ?_
    obtain ⟨h1, -⟩ := hc
    unfold toCVal at h1
    rw [Prod.mk.injEq] at h1
    have fa : a.isFinite = true := (isFinite_iff a).mpr ⟨isFinite_of_toVal_coe h1.1, isFinite_of_toVal_coe h1.2⟩
    rw [fa] at hf
    exact Bool.noConfusion hf
  have hn : lnBetaFloatGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
    unfold lnBetaFloatGaussianRatPart
    have hsome : ¬(a.re.toAzRat?.isSome = true ∧ a.im.toAzRat?.isSome = true) := fun hc => by
      rw [isSome_toAzRat?, isSome_toAzRat?] at hc
      rw [(isFinite_iff a).mpr hc] at hf
      exact Bool.noConfusion hf
    cases h1 : a.re.toAzRat? with
    | none => rfl
    | some x =>
      cases h2 : a.im.toAzRat? with
      | none => rfl
      | some y => exact absurd ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩ hsome
  rw [hn, hv]
  cases im <;> rfl

/-- **A part of `ln B(a, b)` for a float and a Gaussian rational is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if the fuel runs
out.** -/
theorem lnBetaFloatGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    lnBetaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (ratCVal b))) ∨
      lnBetaFloatGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases hf : a.isFinite = true
  · obtain ⟨q, hq, e⟩ := lnBetaFloatGaussianRatPart_finite im hf b p mode
    rw [e fuel, ← hq]
    exact lnBetaGaussianRatPart_eq_or im fuel q b p mode
  · exact Or.inl (lnBetaFloatGaussianRatPart_not_finite im fuel (by simpa using hf) b p mode)

/-- **Enough fuel gives the correctly rounded part of `ln B(a, b)`** for a float and a Gaussian rational, unless the exact part is a
rounding boundary. -/
theorem lnBetaFloatGaussianRatPart_complete (im : Bool) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.lnBeta (toCVal a) (ratCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnBetaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.lnBeta (toCVal a) (ratCVal b))) := by
  by_cases hf : a.isFinite = true
  · obtain ⟨q, hq, e⟩ := lnBetaFloatGaussianRatPart_finite im hf b p mode
    rw [← hq] at hB ⊢
    obtain ⟨F, hF⟩ := lnBetaGaussianRatPart_complete im q b p mode hB
    exact ⟨F, fun fuel hfuel => by rw [e fuel]; exact hF fuel hfuel⟩
  · exact ⟨0, fun fuel _ => lnBetaFloatGaussianRatPart_not_finite im fuel (by simpa using hf) b p mode⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem lnBetaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (lnBetaGaussianRatPart false fuel.1 a b pRe mRe) (lnBetaGaussianRatPart true fuel.2 a b pIm mIm) := by
  unfold lnBetaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ln B(a, b)` for Gaussian rationals**: each part is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if its fuel runs out. -/
theorem lnBetaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    (((lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 ∨
      ((lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnBeta (ratCVal a) (ratCVal b)).2 ∨
      ((lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [lnBetaGaussianRatPrecRoundFuel_eq]
  exact ⟨lnBetaGaussianRatPart_eq_or false fuel.1 a b pRe mRe, lnBetaGaussianRatPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`** for Gaussian rationals, unless a part of the exact value is a rounding
boundary. -/
theorem lnBetaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.lnBeta (ratCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.lnBeta (ratCVal a) (ratCVal b)).2) := by
  obtain ⟨F1, hF1⟩ := lnBetaGaussianRatPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := lnBetaGaussianRatPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnBetaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

theorem lnBetaFloatGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) :
    lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (lnBetaFloatGaussianRatPart false fuel.1 a b pRe mRe) (lnBetaFloatGaussianRatPart true fuel.2 a b pIm mIm) := by
  unfold lnBetaFloatGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`ln B(a, b)` for a float and a Gaussian rational**: each part is the correctly rounded part of `CSpec.lnBeta`, or `NaN` if its fuel
runs out. -/
theorem lnBetaFloatGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) :
    (((lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.lnBeta (toCVal a) (ratCVal b)).1 ∨
      ((lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.lnBeta (toCVal a) (ratCVal b)).2 ∨
      ((lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [lnBetaFloatGaussianRatPrecRoundFuel_eq]
  exact ⟨lnBetaFloatGaussianRatPart_eq_or false fuel.1 a b pRe mRe, lnBetaFloatGaussianRatPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **Enough fuel gives the correctly rounded `ln B(a, b)`** for a float and a Gaussian rational, unless a part of the exact value is a
rounding boundary. -/
theorem lnBetaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexBigExpFloat) (b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      lnBetaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.lnBeta (toCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.lnBeta (toCVal a) (ratCVal b)).2) := by
  obtain ⟨F1, hF1⟩ := lnBetaFloatGaussianRatPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := lnBetaFloatGaussianRatPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [lnBetaFloatGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

/-! ### `ln |B|` -/

theorem lnAbsBetaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 ∨
      lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold lnAbsBetaGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact lnBetaGaussianRatPart_eq_or false fuel a b p mode

theorem lnAbsBetaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (ratCVal a) (ratCVal b)).1 := by
  obtain ⟨F, hF⟩ := lnBetaGaussianRatPart_complete false a b p mode h
  refine ⟨F, fun fuel hfuel => ?_⟩
  unfold lnAbsBetaGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact hF fuel hfuel

theorem lnAbsBetaFloatGaussianRatPrecRoundFuel_eq_or (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (toCVal a) (ratCVal b)).1 ∨
      lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  unfold lnAbsBetaFloatGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact lnBetaFloatGaussianRatPart_eq_or false fuel a b p mode

theorem lnAbsBetaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (h : ∀ t : ℝ, (CSpec.lnBeta (toCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a b p mode = roundVal p mode (CSpec.lnBeta (toCVal a) (ratCVal b)).1 := by
  obtain ⟨F, hF⟩ := lnBetaFloatGaussianRatPart_complete false a b p mode h
  refine ⟨F, fun fuel hfuel => ?_⟩
  unfold lnAbsBetaFloatGaussianRatPrecRoundFuel
  rw [ite_eq_right (NeZero.ne p)]
  exact hF fuel hfuel


end AzComplexBigExpFloat

end Azurite
