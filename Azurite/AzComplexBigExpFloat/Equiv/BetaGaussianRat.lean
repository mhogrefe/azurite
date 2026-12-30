/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Beta
public import Azurite.AzComplexBigExpFloat.Equiv.ReciprocalGammaGaussianRat
public import Azurite.AzBigExpFloat.Equiv.BetaRat
public import Azurite.AzBigExpFloat.Equiv.GammaRatBracket

@[expose] public section

/-!
# The complex Beta function at Gaussian rationals: correctness

The value is `CSpec.beta` at the values of the arguments (`ratCVal` for a Gaussian rational).

* `cgamRatAny_spec`, `cgamRatAny_conv`, `cbetaBoxRat_spec`, `cbetaBoxRat_conv`: the enclosures hold the values and converge;
* `betaGaussianRatPart_cases`: a part is exact, or that of the real function, or that of the loop;
* `betaGaussianRatPart_eq_or`, `betaGaussianRatPart_complete`, `betaGaussianRatPrecRoundFuel_eq_or`,
  `betaGaussianRatPrecRoundFuel_complete`: two Gaussian rationals;
* `betaFloatGaussianRatPart_eq_or`, `betaFloatGaussianRatPart_complete`, `betaFloatGaussianRatPrecRoundFuel_eq_or`,
  `betaFloatGaussianRatPrecRoundFuel_complete`: a float and a Gaussian rational.
-/

namespace Azurite

namespace AzBigExpFloat

open Filter Topology

theorem zeroQ_iff (q : AzRat) : q.num = 0 ↔ ((AzRat.toRat q : ℚ) : ℝ) = 0 :=
  ⟨fun h => by
    have := (AzRat.toRat_eq_zero_iff q).mpr h
    exact_mod_cast this, fun h => (AzRat.toRat_eq_zero_iff q).mp (by exact_mod_cast h)⟩

theorem isPoleQ_iff (q : AzRat) :
    isPoleQ q = true ↔ ((AzRat.toRat q : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat q : ℚ) : ℝ) = k := by
  unfold isPoleQ
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.not_eq_true']
  have hz : q.num = 0 → ((AzRat.toRat q : ℚ) : ℝ) ≤ 0 ∧ ∃ k : ℤ, ((AzRat.toRat q : ℚ) : ℝ) = k := fun h0 => by
    have := (zeroQ_iff q).mp h0
    exact ⟨this.le, 0, by simpa using this⟩
  constructor
  · rintro (h0 | h)
    · exact hz h0
    · by_cases h0 : q.num = 0
      · exact hz h0
      · obtain ⟨h1, h2⟩ := gammaRat_pole h0 h
        exact ⟨h1.le, h2⟩
  · rintro ⟨h1, h2⟩
    by_contra hc
    rw [not_or] at hc
    have hx0 : ((AzRat.toRat q : ℚ) : ℝ) ≠ 0 := fun h' => hc.1 ((zeroQ_iff q).mpr h')
    exact gammaRat_not_pole hc.1 hc.2 ⟨lt_of_le_of_ne h1 hx0, h2⟩

theorem ratPos_iff (q : AzRat) : 0 < q ↔ 0 < ((AzRat.toRat q : ℚ) : ℝ) := by
  rw [ratLt_iff, AzRat.toRat_zero]
  exact_mod_cast Iff.rfl

theorem ratNeg_iff (q : AzRat) : q < 0 ↔ ((AzRat.toRat q : ℚ) : ℝ) < 0 := by
  rw [ratLt_iff, AzRat.toRat_zero]
  exact_mod_cast Iff.rfl

theorem toRat_neg_cast (q : AzRat) : ((AzRat.toRat (-q) : ℚ) : ℝ) = -((AzRat.toRat q : ℚ) : ℝ) := by
  rw [AzRat.toRat_neg, Rat.cast_neg]

theorem cgamRatUpper_spec {recip : Bool} {n : AzInt} {d : AzNat} {b : AzRat} {w : ℕ} {q : CEncl}
    (h : (if recip then crgamBoxRat n d b w else cgamBoxRat n d b w) = some q) :
    IsC q (gC recip ⟨((AzRat.toRat (AzRat.ofAzInts n d.toAzInt) : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) := by
  cases recip
  · simpa [gC] using cgamBoxRat_spec (by simpa using h)
  · simpa [gC] using crgamBoxRat_spec (by simpa using h)

/-- **`cgamRatAny` encloses the value**, away from `0` on the real axis. -/
theorem cgamRatAny_spec {recip : Bool} (z : AzGaussianRat)
    (h0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 → ((AzRat.toRat z.re : ℚ) : ℝ) ≠ 0) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : cgamRatAny recip z w = some q) :
    IsC q (gC recip ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩) := by
  unfold cgamRatAny at h
  by_cases h1 : 0 < z.im
  · rw [ite_eq_left h1] at h
    exact cgamRatUpper_spec h
  rw [ite_eq_right h1] at h
  by_cases h2 : z.im < 0
  · rw [ite_eq_left h2] at h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have := conjC_isC (cgamRatUpper_spec hq')
    rw [← gC_conj, toRat_neg_cast] at this
    have e : (starRingEnd ℂ) (⟨((AzRat.toRat (AzRat.ofAzInts z.num.re z.den.toAzInt) : ℚ) : ℝ), -((AzRat.toRat z.im : ℚ) : ℝ)⟩ : ℂ)
        = ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩ := by
      apply Complex.ext
      · rfl
      · simp
    rwa [e] at this
  rw [ite_eq_right h2] at h
  have hy0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 :=
    le_antisymm (not_lt.mp fun hc => h1 ((ratPos_iff _).mpr hc)) (not_lt.mp fun hc => h2 ((ratNeg_iff _).mpr hc))
  have hx0 := h0 hy0
  have hpos : decide (0 < z.re) = true → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) := fun hc => (ratPos_iff _).mp (of_decide_eq_true hc)
  have hneg : decide (0 < z.re) = false → ((AzRat.toRat z.re : ℚ) : ℝ) < 0 := fun hc => by
    refine lt_of_le_of_ne (not_lt.mp fun hcon => ?_) hx0
    rw [decide_eq_true ((ratPos_iff _).mpr hcon)] at hc
    exact Bool.noConfusion hc
  have := realC_spec (v := gammaVal recip ((AzRat.toRat z.re : ℚ) : ℝ))
    (fun neg b hnb => (gammaRatCore_spec z.re hpos hneg hw hnb).encloses0.encloses) h
  rw [hy0, gC_ofReal]
  exact this

/-- **The enclosures `cgamRatAny` converge** where the value is defined. -/
theorem cgamRatAny_conv (recip : Bool) (z : AzGaussianRat)
    (h0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) ∨
      (((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, cgamRatAny recip z w = some (Q w) ∧
      CW (Q w) (gC recip ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩) (ε w) := by
  have upper : ∀ {b : AzRat}, 0 < ((AzRat.toRat b : ℚ) : ℝ) → ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ w in atTop, (if recip then crgamBoxRat z.num.re z.den b w else cgamBoxRat z.num.re z.den b w) = some (Q w) ∧
        CW (Q w) (gC recip ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat b : ℚ) : ℝ)⟩) (ε w) := fun {b} hb => by
    cases recip
    · simp only [gC, Bool.false_eq_true, ↓reduceIte]
      exact cgamBoxRat_conv z.num.re z.den hb
    · simp only [gC, ↓reduceIte]
      exact crgamBoxRat_conv z.num.re z.den hb
  by_cases h1 : 0 < z.im
  · obtain ⟨Q, ε, tε, h⟩ := upper ((ratPos_iff _).mp h1)
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamRatAny
    rw [ite_eq_left h1]
    exact hw
  by_cases h2 : z.im < 0
  · have hy0 : 0 < ((AzRat.toRat (-z.im) : ℚ) : ℝ) := by
      rw [toRat_neg_cast]
      linarith [(ratNeg_iff _).mp h2]
    obtain ⟨Q, ε, tε, h⟩ := upper hy0
    refine ⟨fun w => conjC (Q w), ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamRatAny
    rw [ite_eq_right h1, ite_eq_left h2, hw.1]
    refine ⟨rfl, ?_⟩
    have := hw.2.conj
    rw [← gC_conj, toRat_neg_cast] at this
    have e : (starRingEnd ℂ) (⟨((AzRat.toRat z.re : ℚ) : ℝ), -((AzRat.toRat z.im : ℚ) : ℝ)⟩ : ℂ)
        = ⟨((AzRat.toRat z.re : ℚ) : ℝ), ((AzRat.toRat z.im : ℚ) : ℝ)⟩ := by
      apply Complex.ext
      · rfl
      · simp
    rwa [e] at this
  have hy0 : ((AzRat.toRat z.im : ℚ) : ℝ) = 0 :=
    le_antisymm (not_lt.mp fun hc => h1 ((ratPos_iff _).mpr hc)) (not_lt.mp fun hc => h2 ((ratNeg_iff _).mpr hc))
  have hpos : decide (0 < z.re) = true → 0 < ((AzRat.toRat z.re : ℚ) : ℝ) := fun hc => (ratPos_iff _).mp (of_decide_eq_true hc)
  have hneg : decide (0 < z.re) = false → ((AzRat.toRat z.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat z.re : ℚ) : ℝ) ≠ k := fun hc => by
    rcases h0 hy0 with hp | hn
    · rw [decide_eq_true ((ratPos_iff _).mpr hp)] at hc
      exact Bool.noConfusion hc
    · exact hn
  obtain ⟨E, tE, hE⟩ := gammaRatCore_conv recip z.re (gammaRatExp z.re) hpos hneg
  refine ⟨fun w => (realC (gammaRatCore recip z.re (gammaRatExp z.re) (decide (0 < z.re)) w)).getD (ptEncl zero, ptEncl zero), E, tE, ?_⟩
  filter_upwards [hE] with w hw
  obtain ⟨neg, b, hc, -, hA⟩ := hw
  unfold cgamRatAny
  rw [ite_eq_right h1, ite_eq_right h2, hc, hy0, gC_ofReal]
  refine ⟨rfl, ?_, ?_⟩
  · show AEncl (if neg then negE b else b) _ _
    cases neg
    · simpa using hA
    · have := hA.negE
      simpa using this
  · exact ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simpa using hA.width_nonneg⟩

theorem re_add_cast (a b : AzGaussianRat) :
    ((AzRat.toRat (a + b).re : ℚ) : ℝ) = ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) := by
  rw [AzGaussianRat.toRat_re, AzGaussianRat.toGaussianRat_add, QuadraticAlgebra.re_add, ← AzGaussianRat.toRat_re,
    ← AzGaussianRat.toRat_re]
  push_cast
  rfl

theorem im_add_cast (a b : AzGaussianRat) :
    ((AzRat.toRat (a + b).im : ℚ) : ℝ) = ((AzRat.toRat a.im : ℚ) : ℝ) + ((AzRat.toRat b.im : ℚ) : ℝ) := by
  rw [AzGaussianRat.toRat_im, AzGaussianRat.toGaussianRat_add, QuadraticAlgebra.im_add, ← AzGaussianRat.toRat_im,
    ← AzGaussianRat.toRat_im]
  push_cast
  rfl

/-- **`cbetaBoxRat` encloses `Γ(a) Γ(b) / Γ(a + b)`**, when neither `a`, `b` nor `a + b` is `0`. -/
theorem cbetaBoxRat_spec {a b : AzGaussianRat}
    (h1 : ((AzRat.toRat a.im : ℚ) : ℝ) = 0 → ((AzRat.toRat a.re : ℚ) : ℝ) ≠ 0)
    (h2 : ((AzRat.toRat b.im : ℚ) : ℝ) = 0 → ((AzRat.toRat b.re : ℚ) : ℝ) ≠ 0)
    (h3 : ((AzRat.toRat a.im : ℚ) : ℝ) + ((AzRat.toRat b.im : ℚ) : ℝ) = 0 →
      ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ≠ 0) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : cbetaBoxRat a b w = some q) :
    IsC q (Complex.Gamma ⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
      * Complex.Gamma ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩
      / Complex.Gamma (⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
        + ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩)) := by
  rw [← gC_mul_eq]
  have e : (⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩ + ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩ : ℂ)
      = ⟨((AzRat.toRat (a + b).re : ℚ) : ℝ), ((AzRat.toRat (a + b).im : ℚ) : ℝ)⟩ := by
    rw [re_add_cast, im_add_cast]
    rfl
  rw [e]
  exact cbetaMul_spec (by omega) (fun _ hp => cgamRatAny_spec a h1 hw hp) (fun _ hp => cgamRatAny_spec b h2 hw hp)
    (fun _ hp => cgamRatAny_spec (a + b) (by rw [re_add_cast, im_add_cast]; exact h3) hw hp) h

/-- **The enclosures `cbetaBoxRat` converge** when none of `a`, `b`, `a + b` is `0` or a negative integer. -/
theorem cbetaBoxRat_conv {a b : AzGaussianRat}
    (h1 : ((AzRat.toRat a.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat a.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) ≠ k))
    (h2 : ((AzRat.toRat b.im : ℚ) : ℝ) = 0 → 0 < ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧ ∀ k : ℤ, ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k))
    (h3 : ((AzRat.toRat a.im : ℚ) : ℝ) + ((AzRat.toRat b.im : ℚ) : ℝ) = 0 →
      0 < ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ∨
      (((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) < 0 ∧
        ∀ k : ℤ, ((AzRat.toRat a.re : ℚ) : ℝ) + ((AzRat.toRat b.re : ℚ) : ℝ) ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, cbetaBoxRat a b w = some (Q w) ∧
      CW (Q w) (Complex.Gamma ⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
        * Complex.Gamma ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩
        / Complex.Gamma (⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩
          + ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩)) (ε w) := by
  rw [← gC_mul_eq]
  have e : (⟨((AzRat.toRat a.re : ℚ) : ℝ), ((AzRat.toRat a.im : ℚ) : ℝ)⟩ + ⟨((AzRat.toRat b.re : ℚ) : ℝ), ((AzRat.toRat b.im : ℚ) : ℝ)⟩ : ℂ)
      = ⟨((AzRat.toRat (a + b).re : ℚ) : ℝ), ((AzRat.toRat (a + b).im : ℚ) : ℝ)⟩ := by
    rw [re_add_cast, im_add_cast]
    rfl
  rw [e]
  exact cbetaMul_conv (V := fun w => w + 64) (fun w => le_rfl) (cgamRatAny_conv false a h1) (cgamRatAny_conv false b h2)
    (cgamRatAny_conv true (a + b) (by rw [re_add_cast, im_add_cast]; exact h3))

end AzBigExpFloat

namespace AzComplexBigExpFloat

open AzBigExpFloat Filter Topology

/-! ### Two Gaussian rationals -/

/-- **A part of `B(a, b)`** for Gaussian rationals is exact, or that of the real function, or that of the loop on enclosures that hold
the value and converge to it. -/
theorem betaGaussianRatPart_cases (im : Bool) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    (∀ fuel, betaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (ratCVal a) (ratCVal b)))) ∨
    (partV im (CSpec.beta (ratCVal a) (ratCVal b)) = Spec.nanIf ((a.re.num == 0 || b.re.num == 0) = true)
          (Spec.beta (((AzRat.toRat a.re : ℚ) : ℝ) : EReal) (((AzRat.toRat b.re : ℚ) : ℝ) : EReal)) ∧
        ∀ fuel, betaGaussianRatPart im fuel a b p mode = AzBigExpFloat.betaRatPrecRoundFuel fuel a.re b.re p mode) ∨
    (∃ z : ℂ, partV im (CSpec.beta (ratCVal a) (ratCVal b)) = some ((partC im z : ℝ) : EReal) ∧
        (∀ fuel, betaGaussianRatPart im fuel a b p mode = boxLoop im (cbetaBoxRat a b) fuel p mode) ∧
        (∀ w q, 64 ≤ w → cbetaBoxRat a b w = some q → IsC q z) ∧
        ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
          ∀ᶠ w in atTop, cbetaBoxRat a b w = some (Q w) ∧ CW (Q w) z (ε w)) ∧
      betaIntArgQ a.re a.im b.re b.im = false ∧ (decide (a.im.num = 0) && decide (b.im.num = 0)) = false := by
  set x : ℝ := ((AzRat.toRat a.re : ℚ) : ℝ) with hxd
  set y : ℝ := ((AzRat.toRat a.im : ℚ) : ℝ) with hyd
  set u : ℝ := ((AzRat.toRat b.re : ℚ) : ℝ) with hud
  set v : ℝ := ((AzRat.toRat b.im : ℚ) : ℝ) with hvd
  have hcva : ratCVal a = (some (x : EReal), some (y : EReal)) := rfl
  have hcvb : ratCVal b = (some (u : EReal), some (v : EReal)) := rfl
  rw [hcva, hcvb, CSpec.beta_coe]
  have hpa : (decide (a.im.num = 0) && isPoleQ a.re) = true ↔ CSpec.IsPole ⟨x, y⟩ := by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff]
    rfl
  have hpb : (decide (b.im.num = 0) && isPoleQ b.re) = true ↔ CSpec.IsPole ⟨u, v⟩ := by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff]
    rfl
  by_cases hpole : ((decide (a.im.num = 0) && isPoleQ a.re) || (decide (b.im.num = 0) && isPoleQ b.re)) = true
  · left
    intro fuel
    have e : betaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
      unfold betaGaussianRatPart
      rw [ite_eq_left hpole]
    have e2 : CSpec.betaFin ⟨x, y⟩ ⟨u, v⟩ = (none, none) := by
      unfold CSpec.betaFin
      rw [Bool.or_eq_true, hpa, hpb] at hpole
      rw [ite_eq_left hpole]
    rw [e, e2]
    cases im <;> rfl
  have hnp : ¬(CSpec.IsPole ⟨x, y⟩ ∨ CSpec.IsPole ⟨u, v⟩) := fun hc => hpole (by rw [Bool.or_eq_true, hpa, hpb]; exact hc)
  set β : ℂ := Complex.Gamma ⟨x, y⟩ * Complex.Gamma ⟨u, v⟩ / Complex.Gamma (⟨x, y⟩ + ⟨u, v⟩) with hβ
  have hval : CSpec.betaFin ⟨x, y⟩ ⟨u, v⟩ = CVal.ofComplex β := by
    unfold CSpec.betaFin
    rw [ite_eq_right hnp]
  rw [hval]
  have hpart : partV im (CVal.ofComplex β) = some ((partC im β : ℝ) : EReal) := by cases im <;> rfl
  rw [not_or] at hnp
  have c1 : y = 0 → 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k) := fun h0 => nonpole_cases fun hc => hnp.1 ⟨h0, hc⟩
  have c2 : v = 0 → 0 < u ∨ (u < 0 ∧ ∀ k : ℤ, u ≠ k) := fun h0 => nonpole_cases fun hc => hnp.2 ⟨h0, hc⟩
  have ne_of : ∀ {t : ℝ}, (0 < t ∨ (t < 0 ∧ ∀ k : ℤ, t ≠ k)) → t ≠ 0 := fun h => by
    rcases h with h | h
    · exact h.ne'
    · exact h.1.ne
  by_cases haxis : (decide (a.im.num = 0) && decide (b.im.num = 0)) = true
  · have haxis' := haxis
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, zeroQ_iff, zeroQ_iff] at haxis'
    obtain ⟨hy0, hv0⟩ : y = 0 ∧ v = 0 := haxis'
    have hβr : β = ((Real.Gamma x * Real.Gamma u / Real.Gamma (x + u) : ℝ) : ℂ) := by
      have e1 : (⟨x, y⟩ : ℂ) = (x : ℂ) := by rw [hy0]; rfl
      have e2 : (⟨u, v⟩ : ℂ) = (u : ℂ) := by rw [hv0]; rfl
      rw [hβ, e1, e2, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast
      rfl
    cases im
    · right
      left
      refine ⟨?_, fun fuel => ?_⟩
      · have hx0 : x ≠ 0 := ne_of (c1 hy0)
        have hu0 : u ≠ 0 := ne_of (c2 hv0)
        have z1 : (a.re.num == 0) = false := by simpa using fun hc => hx0 ((zeroQ_iff a.re).mp hc)
        have z2 : (b.re.num == 0) = false := by simpa using fun hc => hu0 ((zeroQ_iff b.re).mp hc)
        have hnp' : ¬((x < 0 ∧ ∃ k : ℤ, x = k) ∨ (u < 0 ∧ ∃ k : ℤ, u = k)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hnp.1 ⟨hy0, h1.le, h2⟩
          · exact hnp.2 ⟨hv0, h1.le, h2⟩
        rw [hpart, Spec.nanIf, ite_eq_right (by simp [z1, z2]), Spec.beta_coe hnp' (by simp [hx0, hu0]), hβr]
        rfl
      · unfold betaGaussianRatPart
        rw [ite_eq_right hpole, ite_eq_left haxis, ite_eq_right (by simp)]
    · left
      intro fuel
      have e : betaGaussianRatPart true fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
        unfold betaGaussianRatPart
        rw [ite_eq_right hpole, ite_eq_left haxis, ite_eq_left rfl]
      have e2 : partC true β = 0 := by rw [hβr]; simp [partC]
      rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  have hnr : ¬(y = 0 ∧ v = 0) := fun hc => haxis (by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, zeroQ_iff, zeroQ_iff]
    exact hc)
  by_cases hsum : (decide ((a + b).im.num = 0) && isPoleQ (a + b).re) = true
  · left
    intro fuel
    have e : betaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold betaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right haxis, ite_eq_left hsum]
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff, re_add_cast, im_add_cast] at hsum
    obtain ⟨hs0, hs1, k, hk⟩ := hsum
    have hG : Complex.Gamma (⟨x, y⟩ + ⟨u, v⟩) = 0 := by
      have e3 : (⟨x, y⟩ + ⟨u, v⟩ : ℂ) = -(((-k).toNat : ℕ) : ℂ) := by
        have hk0 : k ≤ 0 := by
          have : (k : ℝ) ≤ 0 := by rw [← hk]; exact hs1
          exact_mod_cast this
        have e4 : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
          have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]
          rw [e4, ← hk]
          ring
        · simp only [Complex.add_im, Complex.neg_im, Complex.natCast_im]
          rw [hs0]
          ring
      rw [e3, Complex.Gamma_neg_nat_eq_zero]
    have e2 : partC im β = 0 := by
      rw [hβ, hG, div_zero]
      cases im <;> simp [partC]
    rw [e, hpart, e2, EReal.coe_zero, roundVal_zero]
  have c3 : y + v = 0 → 0 < x + u ∨ (x + u < 0 ∧ ∀ k : ℤ, x + u ≠ k) := fun h0 => nonpole_cases fun hc => hsum (by
    rw [Bool.and_eq_true, decide_eq_true_eq, zeroQ_iff, isPoleQ_iff, re_add_cast, im_add_cast]
    exact ⟨h0, hc⟩)
  by_cases hZ : betaZeroPartQ im a.re a.im b.re b.im = true
  · left
    intro fuel
    have e : betaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.zero, Ordering.eq) := by
      unfold betaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right haxis, ite_eq_right hsum, ite_eq_left hZ]
    rw [e, hpart, betaZeroPartQ_spec hnr hZ, EReal.coe_zero, roundVal_zero]
  cases hE : betaExactQ? im a.re a.im b.re b.im with
  | some r =>
    left
    intro fuel
    have e : betaGaussianRatPart im fuel a b p mode = ofAzRatRound r p mode := by
      unfold betaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right haxis, ite_eq_right hsum, ite_eq_right hZ, hE]
    rw [e, hpart, ofAzRatRound_eq_roundVal, betaExactQ?_spec hnr hE]
  | none =>
    have hB : ∀ w q, 64 ≤ w → cbetaBoxRat a b w = some q → IsC q β := fun w q hw hq =>
      cbetaBoxRat_spec (fun h => ne_of (c1 h)) (fun h => ne_of (c2 h)) (fun h => ne_of (c3 h)) hw hq
    by_cases hI : betaIntArgQ a.re a.im b.re b.im = true
    · left
      intro fuel
      unfold betaGaussianRatPart
      rw [ite_eq_right hpole, ite_eq_right haxis, ite_eq_right hsum, ite_eq_right hZ, hE, hpart]
      dsimp only
      rw [ite_eq_left hI]
      exact nanOrElse_eq (boxLoop_eq_or im _ hB p mode) (betaIntRoundQ_eq hnr hI p mode)
    right
    right
    refine ⟨⟨β, hpart, fun fuel => ?_, hB, cbetaBoxRat_conv c1 c2 c3⟩, Bool.eq_false_iff.mpr hI, Bool.eq_false_iff.mpr haxis⟩
    unfold betaGaussianRatPart
    rw [ite_eq_right hpole, ite_eq_right haxis, ite_eq_right hsum, ite_eq_right hZ, hE]
    dsimp only
    rw [ite_eq_right hI]

/-- **A part of `B(a, b)` for Gaussian rationals is correctly rounded at every fuel** where an argument is a positive integer, or both
are real. -/
theorem betaGaussianRatPart_eq_of_int (im : Bool) (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (h : betaIntArgQ a.re a.im b.re b.im = true ∨ (decide (a.im.num = 0) && decide (b.im.num = 0)) = true) :
    betaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (ratCVal a) (ratCVal b))) := by
  rcases betaGaussianRatPart_cases im a b p mode with h' | ⟨hV, h'⟩ | ⟨-, h1, h2⟩
  · exact h' fuel
  · rw [hV, h' fuel]
    exact AzBigExpFloat.betaRatPrecRoundFuel_eq fuel a.re b.re p mode
  · rw [h1, h2] at h
    simp at h

/-- **A part of `B(a, b)` for Gaussian rationals is the correctly rounded part of `CSpec.beta`, or `NaN` if the fuel runs out.** -/
theorem betaGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (ratCVal a) (ratCVal b))) ∨
      betaGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  rcases betaGaussianRatPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨⟨z, hV, h, hbox, -⟩, -⟩
  · exact Or.inl (h fuel)
  · rw [hV, h fuel]
    exact AzBigExpFloat.betaRatPrecRoundFuel_zivSpec.sound fuel (a.re, b.re) p mode
  · rw [hV, h fuel]
    exact boxLoop_eq_or im fuel hbox p mode

/-- **Enough fuel gives the correctly rounded part of `B(a, b)`** for Gaussian rationals, unless the exact part is a rounding
boundary. -/
theorem betaGaussianRatPart_complete (im : Bool) (a b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.beta (ratCVal a) (ratCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      betaGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (ratCVal a) (ratCVal b))) := by
  rcases betaGaussianRatPart_cases im a b p mode with h | ⟨hV, h⟩ | ⟨⟨z, hV, h, hbox, hconv⟩, -⟩
  · exact ⟨0, fun fuel _ => h fuel⟩
  · rw [hV] at hB ⊢
    obtain ⟨F, hF⟩ := AzBigExpFloat.betaRatPrecRoundFuel_zivSpec.complete (a.re, b.re) p mode hB
    exact ⟨F, fun fuel hfuel => by rw [h fuel]; exact hF fuel hfuel⟩
  · obtain ⟨F, hF⟩ := boxLoop_complete im hbox hconv p mode (hB _ hV)
    exact ⟨F, fun fuel hfuel => by rw [h fuel, hV]; exact hF fuel hfuel⟩

/-! ### A float and a Gaussian rational -/

/-- At a finite float the function is that of the Gaussian rational that the float is. -/
theorem betaFloatGaussianRatPart_finite (im : Bool) {a : AzComplexBigExpFloat} (hf : a.isFinite = true) (b : AzGaussianRat)
    (p : ℕ) (mode : RoundingMode) :
    ∃ q : AzGaussianRat, ratCVal q = toCVal a ∧
      ∀ fuel, betaFloatGaussianRatPart im fuel a b p mode = betaGaussianRatPart im fuel q b p mode := by
  obtain ⟨f1, f2⟩ := (isFinite_iff a).mp hf
  obtain ⟨x, hx, ex⟩ := exists_toAzRat? (toVal_of_isFinite f1)
  obtain ⟨y, hy, ey⟩ := exists_toAzRat? (toVal_of_isFinite f2)
  refine ⟨.ofParts x y, ?_, ?_⟩
  · unfold ratCVal toCVal
    rw [AzGaussianRat.re_ofParts, AzGaussianRat.im_ofParts, ex, ey, toVal_of_isFinite f1, toVal_of_isFinite f2]
  · intro fuel
    unfold betaFloatGaussianRatPart
    rw [hx, hy]

/-- At a float that is not finite the result is `NaN`, and `B` has no value. -/
theorem betaFloatGaussianRatPart_not_finite (im : Bool) (fuel : ℕ) {a : AzComplexBigExpFloat} (hf : a.isFinite = false)
    (b : AzGaussianRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    betaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (ratCVal b))) := by
  have hv : CSpec.beta (toCVal a) (ratCVal b) = (none, none) := by
    refine CSpec.beta_none_of fun x y u v hc => ?_
    obtain ⟨h1, -⟩ := hc
    unfold toCVal at h1
    rw [Prod.mk.injEq] at h1
    have fa : a.isFinite = true := (isFinite_iff a).mpr ⟨isFinite_of_toVal_coe h1.1, isFinite_of_toVal_coe h1.2⟩
    rw [fa] at hf
    exact Bool.noConfusion hf
  have hn : betaFloatGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
    unfold betaFloatGaussianRatPart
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

/-- **A part of `B(a, b)` for a float and a Gaussian rational is the correctly rounded part of `CSpec.beta`, or `NaN` if the fuel runs
out.** -/
theorem betaFloatGaussianRatPart_eq_or (im : Bool) (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    betaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (ratCVal b))) ∨
      betaFloatGaussianRatPart im fuel a b p mode = (AzBigExpFloat.nan, Ordering.eq) := by
  by_cases hf : a.isFinite = true
  · obtain ⟨q, hq, e⟩ := betaFloatGaussianRatPart_finite im hf b p mode
    rw [e fuel, ← hq]
    exact betaGaussianRatPart_eq_or im fuel q b p mode
  · exact Or.inl (betaFloatGaussianRatPart_not_finite im fuel (by simpa using hf) b p mode)

/-- **Enough fuel gives the correctly rounded part of `B(a, b)`** for a float and a Gaussian rational, unless the exact part is a
rounding boundary. -/
theorem betaFloatGaussianRatPart_complete (im : Bool) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode)
    (hB : ∀ t : ℝ, partV im (CSpec.beta (toCVal a) (ratCVal b)) = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (p + 1)) :
    ∃ F : ℕ, ∀ fuel, F ≤ fuel →
      betaFloatGaussianRatPart im fuel a b p mode = roundVal p mode (partV im (CSpec.beta (toCVal a) (ratCVal b))) := by
  by_cases hf : a.isFinite = true
  · obtain ⟨q, hq, e⟩ := betaFloatGaussianRatPart_finite im hf b p mode
    rw [← hq] at hB ⊢
    obtain ⟨F, hF⟩ := betaGaussianRatPart_complete im q b p mode hB
    exact ⟨F, fun fuel hfuel => by rw [e fuel]; exact hF fuel hfuel⟩
  · exact ⟨0, fun fuel _ => betaFloatGaussianRatPart_not_finite im fuel (by simpa using hf) b p mode⟩

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem betaGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (betaGaussianRatPart false fuel.1 a b pRe mRe) (betaGaussianRatPart true fuel.2 a b pIm mIm) := by
  unfold betaGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`B(a, b)` for Gaussian rationals**: each part is the correctly rounded part of `CSpec.beta`, or `NaN` if its fuel runs out. -/
theorem betaGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a b : AzGaussianRat) :
    (((betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.beta (ratCVal a) (ratCVal b)).1 ∨
      ((betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.beta (ratCVal a) (ratCVal b)).2 ∨
      ((betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [betaGaussianRatPrecRoundFuel_eq]
  exact ⟨betaGaussianRatPart_eq_or false fuel.1 a b pRe mRe, betaGaussianRatPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **`B(a, b)` for Gaussian rationals is correctly rounded at every fuel** where an argument is a positive integer, or both are
real. -/
theorem betaGaussianRatPrecRoundFuel_eq_of_int (fuel : ℕ × ℕ) (a b : AzGaussianRat)
    (h : betaIntArgQ a.re a.im b.re b.im = true ∨ (decide (a.im.num = 0) && decide (b.im.num = 0)) = true) :
    betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (roundVal pRe mRe (CSpec.beta (ratCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.beta (ratCVal a) (ratCVal b)).2) := by
  rw [betaGaussianRatPrecRoundFuel_eq, betaGaussianRatPart_eq_of_int false fuel.1 a b pRe mRe h,
    betaGaussianRatPart_eq_of_int true fuel.2 a b pIm mIm h]
  rfl

/-- **Enough fuel gives the correctly rounded `B(a, b)`** for Gaussian rationals, unless a part of the exact value is a rounding
boundary. -/
theorem betaGaussianRatPrecRoundFuel_complete (a b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.beta (ratCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (ratCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.beta (ratCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.beta (ratCVal a) (ratCVal b)).2) := by
  obtain ⟨F1, hF1⟩ := betaGaussianRatPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := betaGaussianRatPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [betaGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

theorem betaFloatGaussianRatPrecRoundFuel_eq (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) :
    betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (betaFloatGaussianRatPart false fuel.1 a b pRe mRe) (betaFloatGaussianRatPart true fuel.2 a b pIm mIm) := by
  unfold betaFloatGaussianRatPrecRoundFuel
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]

/-- **`B(a, b)` for a float and a Gaussian rational**: each part is the correctly rounded part of `CSpec.beta`, or `NaN` if its fuel
runs out. -/
theorem betaFloatGaussianRatPrecRoundFuel_eq_or (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) :
    (((betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = roundVal pRe mRe (CSpec.beta (toCVal a) (ratCVal b)).1 ∨
      ((betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.re, (betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.1)
        = (AzBigExpFloat.nan, Ordering.eq)) ∧
    (((betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = roundVal pIm mIm (CSpec.beta (toCVal a) (ratCVal b)).2 ∨
      ((betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).1.im, (betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm).2.2)
        = (AzBigExpFloat.nan, Ordering.eq)) := by
  rw [betaFloatGaussianRatPrecRoundFuel_eq]
  exact ⟨betaFloatGaussianRatPart_eq_or false fuel.1 a b pRe mRe, betaFloatGaussianRatPart_eq_or true fuel.2 a b pIm mIm⟩

/-- **`B(a, b)` for a float and a Gaussian rational is correctly rounded at every fuel** where an argument is a positive integer, or both
are real; `q` is the Gaussian rational that the float is. -/
theorem betaFloatGaussianRatPrecRoundFuel_eq_of_int (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) {x y : AzRat}
    (hx : a.re.toAzRat? = some x) (hy : a.im.toAzRat? = some y)
    (h : betaIntArgQ x y b.re b.im = true ∨ (decide (y.num = 0) && decide (b.im.num = 0)) = true) :
    betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
      = pair (roundVal pRe mRe (CSpec.beta (toCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.beta (toCVal a) (ratCVal b)).2) := by
  have hq : ratCVal (.ofParts x y) = toCVal a := by
    unfold ratCVal toCVal
    rw [AzGaussianRat.re_ofParts, AzGaussianRat.im_ofParts, toVal_of_toAzRat? _ _ hx, toVal_of_toAzRat? _ _ hy]
  have h' : betaIntArgQ (AzGaussianRat.ofParts x y).re (AzGaussianRat.ofParts x y).im b.re b.im = true ∨
      (decide ((AzGaussianRat.ofParts x y).im.num = 0) && decide (b.im.num = 0)) = true := by
    rwa [AzGaussianRat.re_ofParts, AzGaussianRat.im_ofParts]
  have e : ∀ im f p mode, betaFloatGaussianRatPart im f a b p mode = betaGaussianRatPart im f (.ofParts x y) b p mode :=
    fun im f p mode => by
      unfold betaFloatGaussianRatPart
      rw [hx, hy]
  rw [betaFloatGaussianRatPrecRoundFuel_eq, e, e, betaGaussianRatPart_eq_of_int false fuel.1 _ b pRe mRe h',
    betaGaussianRatPart_eq_of_int true fuel.2 _ b pIm mIm h', hq]
  rfl

/-- **Enough fuel gives the correctly rounded `B(a, b)`** for a float and a Gaussian rational, unless a part of the exact value is a
rounding boundary. -/
theorem betaFloatGaussianRatPrecRoundFuel_complete (a : AzComplexBigExpFloat) (b : AzGaussianRat)
    (h1 : ∀ t : ℝ, (CSpec.beta (toCVal a) (ratCVal b)).1 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pRe + 1))
    (h2 : ∀ t : ℝ, (CSpec.beta (toCVal a) (ratCVal b)).2 = some (t : EReal) → ((t : ℝ) : EReal) ∉ floatSet (pIm + 1)) :
    ∃ F : ℕ × ℕ, ∀ fuel : ℕ × ℕ, F.1 ≤ fuel.1 → F.2 ≤ fuel.2 →
      betaFloatGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm
        = pair (roundVal pRe mRe (CSpec.beta (toCVal a) (ratCVal b)).1) (roundVal pIm mIm (CSpec.beta (toCVal a) (ratCVal b)).2) := by
  obtain ⟨F1, hF1⟩ := betaFloatGaussianRatPart_complete false a b pRe mRe h1
  obtain ⟨F2, hF2⟩ := betaFloatGaussianRatPart_complete true a b pIm mIm h2
  refine ⟨(F1, F2), fun fuel f1 f2 => ?_⟩
  rw [betaFloatGaussianRatPrecRoundFuel_eq, hF1 fuel.1 f1, hF2 fuel.2 f2]
  rfl

end

end AzComplexBigExpFloat

end Azurite
