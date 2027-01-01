/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.BetaBracket
public import Azurite.AzComplexBigExpFloat.LnGammaConv
public import Azurite.AzComplexBigExpFloat.LnGammaAxis
public import Azurite.AzComplexBigExpFloat.Equiv.LnGamma
public import Azurite.AzBigExpFloat.Equiv.LnGammaCertificate

@[expose] public section

/-!
# The enclosure of the logarithm of the complex Beta function

`ln B(a, b) = ln Γ(a) + ln Γ(b) − ln Γ(a + b)` with the principal branch `CGamma.logGamma` of `ln Γ` (`lnBetaC`), as a sum of three
complex enclosures (`clbetaSub`).  A term (`clgamAny`) is

* off the real axis, the enclosure `clgamBox` of `ln Γ` in the upper half plane, conjugated in the lower one;
* on the real axis, the logarithm of the real enclosure `gammaCore` of `|Γ(x)|` with the imaginary part `0` for `x > 0` and
  `π ⌊x⌋` for `x < 0` (`realLn`): the limit from above, as `CGamma.logGamma` is defined there.

The sum `a + b` of two floats is formed exactly, as for `B` (`BetaBracket.lean`).
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- `ln B(z, w)` as the combination of the principal branches of `ln Γ`. -/
noncomputable def lnBetaC (z w : ℂ) : ℂ := CGamma.logGamma z + CGamma.logGamma w - CGamma.logGamma (z + w)

/-- The complex enclosure of `ln |v| + iθ` from a positive enclosure of `|v|` and an enclosure `I` of `θ`. -/
def realLn (c : Option (Bool × Encl)) (I : Encl) (w : ℕ) : Option CEncl := c.map fun t => (lnOfEncl t.2 w, I)

theorem realLn_spec {c : Option (Bool × Encl)} {I : Encl} {v θ : ℝ}
    (hc : ∀ neg b, c = some (neg, b) → IsEnclPos b |v|) (hI : IsEncl I θ) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : realLn c I w = some q) : IsC q ⟨Real.log |v|, θ⟩ := by
  obtain ⟨⟨neg, b⟩, hnb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨lnOfEncl_pos (hc neg b hnb) hw, hI⟩

/-- A convergent core of `v ≠ 0` gives convergent enclosures of `ln |v|`. -/
theorem coreConv_ln {c : ℕ → Option (Bool × Encl)} {v : ℝ} (hc : CoreConv c v) (hv : v ≠ 0) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ w in atTop, ∃ (neg : Bool) (b : Encl),
      c w = some (neg, b) ∧ AEncl (lnOfEncl b w) (Real.log |v|) (E w) := by
  obtain ⟨E, tE, hE⟩ := hc
  have hv0 : 0 < |v| := abs_pos.mpr hv
  set G : ℝ := |Real.log (|v|)| with hG
  refine ⟨fun w => lnW G w + 5 * (2 * E w / |v|), ?_, ?_⟩
  · have t1 : Tendsto (fun w : ℕ => lnW G w) atTop (𝓝 0) := by
      have := tendsto_lnW_add (abs_nonneg (Real.log |v|)) 0
      simp only [add_zero] at this
      exact this
    have t2 := ((tE.const_mul 2).div_const |v|).const_mul 5
    have t3 := t1.add t2
    simp only [mul_zero, zero_div, add_zero] at t3
    exact t3
  · filter_upwards [hE, tE.eventually_lt_const (show (0 : ℝ) < |v| / 4 by positivity), eventually_ge_atTop 64] with w hw hsmall h64
    obtain ⟨neg, b, hcw, hpos, hA⟩ := hw
    refine ⟨neg, b, hcw, ?_⟩
    have hsv : (if neg then -1 else 1) * v = |v| := by
      have hp := pos_of_isEnclPos hpos
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hp ⊢
        exact (abs_of_pos hp).symm
      · simp only [↓reduceIte, neg_mul, one_mul] at hp ⊢
        exact (abs_of_neg (by linarith)).symm
    rw [hsv] at hA
    obtain ⟨l, u, hl, hu, h1, h2, h3⟩ := hA
    have hE0 : 0 ≤ E w := by linarith
    have hl2 : |v| / 2 ≤ l := by linarith
    have hlam0 : 0 ≤ 2 * E w / |v| := by positivity
    have hlam1 : 2 * E w / |v| ≤ 1 / 2 := by
      rw [div_le_iff₀ hv0]
      linarith
    have hL : LEncl b |v| (2 * E w / |v|) := by
      refine ⟨l, u, hl, hu, by linarith, h1, h2, ?_⟩
      have e1 : E w ≤ l * (2 * E w / |v|) := by
        have : |v| / 2 * (2 * E w / |v|) = E w := by field_simp
        calc E w = |v| / 2 * (2 * E w / |v|) := this.symm
          _ ≤ l * (2 * E w / |v|) := mul_le_mul_of_nonneg_right hl2 hlam0
      have e2 := Real.add_one_le_exp (2 * E w / |v|)
      have hl0 : 0 ≤ l := by linarith
      nlinarith [mul_le_mul_of_nonneg_left e2 hl0]
    exact hL.lnOfEncl hlam0 hlam1 le_rfl h64

/-- **The enclosure of `ln Γ(x + iy)`** for finite floats: the complex enclosure off the real axis, the real one on it. -/
def clgamAny (x y : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if lt zero y then clgamBox x y w
  else if lt y zero then (clgamBox x (-y) w).map conjC
  else realLn (gammaCore false x (expOf x) (lt zero x) w) (if lt zero x then ptEncl zero else piInt w (truncToAzInt x - 1)) w

/-- `CGamma.logGamma` at a real number that is no pole of `Γ`: `ln |Γ(x)|`, and `π ⌊x⌋` for `x < 0`. -/
theorem logGamma_real {x : ℝ} (h : 0 < x ∨ (x < 0 ∧ ∀ k : ℤ, x ≠ k)) :
    CGamma.logGamma ⟨x, 0⟩ = ⟨Real.log |Real.Gamma x|, if 0 < x then 0 else Real.pi * ⌊x⌋⟩ := by
  have e : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  rcases h with hp | ⟨hn, hk⟩
  · rw [e, CGamma.logGamma_ofReal hp, ite_eq_left hp, abs_of_pos (Real.Gamma_pos_of_pos hp)]
    rfl
  · rw [e, CGamma.logGamma_ofReal_of_neg hn hk, ite_eq_right (by linarith)]

theorem zero_of_not_lt {y : AzBigExpFloat} {yv : ℝ} (hy : y.toVal = some (yv : EReal)) (h1 : ¬ lt zero y = true)
    (h2 : ¬ lt y zero = true) : yv = 0 := by
  have a1 : ¬ 0 < yv := fun hc => h1 ((lt_eq_true_iff toVal_zero_real hy).mpr hc)
  have a2 : ¬ yv < 0 := fun hc => h2 ((lt_eq_true_iff hy toVal_zero_real).mpr hc)
  linarith [not_lt.mp a1, not_lt.mp a2]

theorem conj_mk_neg (x y : ℝ) : (starRingEnd ℂ) (⟨x, -y⟩ : ℂ) = ⟨x, y⟩ := by apply Complex.ext <;> simp

/-- The enclosure of the imaginary part on the real axis. -/
theorem axisIm_spec {x : AzBigExpFloat} {xv : ℝ} (hx : x.toVal = some (xv : EReal))
    (h : 0 < xv ∨ (xv < 0 ∧ ∀ k : ℤ, xv ≠ k)) {w : ℕ} (hw : 64 ≤ w) :
    AEncl (if lt zero x then ptEncl zero else piInt w (truncToAzInt x - 1)) (if 0 < xv then 0 else Real.pi * ⌊xv⌋)
      (48 * |((truncToAzInt x - 1).toInt : ℝ)| * (1 / 2 : ℝ) ^ w) := by
  rcases h with hp | ⟨hn, hk⟩
  · rw [ite_eq_left ((lt_eq_true_iff toVal_zero_real hx).mpr hp), ite_eq_left hp]
    exact ⟨0, 0, toVal_zero_real, toVal_zero_real, le_rfl, le_rfl, by simp⟩
  · have hnl : ¬ lt zero x = true := fun hc => absurd ((lt_eq_true_iff toVal_zero_real hx).mp hc) (by linarith)
    rw [ite_eq_right hnl, ite_eq_right (by linarith), AzComplexBigExpFloat.floor_eq_trunc_sub_one hx hn (fun ⟨k, hk'⟩ => hk k hk')]
    exact piInt_aencl hw _

/-- **`clgamAny` encloses `ln Γ`**, away from the poles on the real axis. -/
theorem clgamAny_spec {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (h0 : yv = 0 → 0 < xv ∨ (xv < 0 ∧ ∀ k : ℤ, xv ≠ k)) {w : ℕ} (hw : 64 ≤ w) {q : CEncl} (h : clgamAny x y w = some q) :
    IsC q (CGamma.logGamma ⟨xv, yv⟩) := by
  unfold clgamAny at h
  by_cases h1 : lt zero y = true
  · rw [ite_eq_left h1] at h
    exact clgamBox_spec hx hy h
  rw [ite_eq_right h1] at h
  by_cases h2 : lt y zero = true
  · rw [ite_eq_left h2] at h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have hy0 : 0 < -yv := by
      have := (lt_eq_true_iff hy toVal_zero_real).mp h2
      linarith
    have := conjC_isC (clgamBox_spec hx (toVal_neg_of_coe hy) hq')
    rwa [← CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr hy0.ne')), conj_mk_neg] at this
  rw [ite_eq_right h2] at h
  have hy0 := zero_of_not_lt hy h1 h2
  have hc := h0 hy0
  have hpos : lt zero x = true → 0 < xv := fun hc => (lt_eq_true_iff toVal_zero_real hx).mp hc
  have hneg : lt zero x = false → xv < 0 := fun hf => by
    rcases hc with hp | hn
    · rw [(lt_eq_true_iff toVal_zero_real hx).mpr hp] at hf
      exact Bool.noConfusion hf
    · exact hn.1
  have hG0 : Real.Gamma xv ≠ 0 := by
    rcases hc with hp | hn
    · exact (Real.Gamma_pos_of_pos hp).ne'
    · exact Real.Gamma_ne_zero fun m hm => hn.2 (-(m : ℤ)) (by rw [hm]; push_cast; ring)
  rw [hy0, logGamma_real hc]
  refine realLn_spec (v := Real.Gamma xv) (fun neg b hnb => ?_) (axisIm_spec hx hc hw).isEncl hw h
  have := gammaCore_spec hx hpos hneg hw hnb
  simp only [gammaVal, Bool.false_eq_true, ↓reduceIte] at this
  have hp := pos_of_isEnclPos this
  have e : (if neg then (-1 : ℝ) else 1) * Real.Gamma xv = |Real.Gamma xv| := by
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hp ⊢
      exact (abs_of_pos hp).symm
    · simp only [↓reduceIte, neg_mul, one_mul] at hp ⊢
      exact (abs_of_neg (by linarith)).symm
  rwa [e] at this

/-- **The enclosures `clgamAny` converge** away from the poles on the real axis. -/
theorem clgamAny_conv {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal))
    (h0 : yv = 0 → 0 < xv ∨ (xv < 0 ∧ ∀ k : ℤ, xv ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      clgamAny x y w = some (Q w) ∧ CW (Q w) (CGamma.logGamma ⟨xv, yv⟩) (ε w) := by
  by_cases h1 : lt zero y = true
  · obtain ⟨Q, ε, tε, h⟩ := clgamBox_conv hx hy ((lt_eq_true_iff toVal_zero_real hy).mp h1)
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold clgamAny
    rw [ite_eq_left h1]
    exact hw
  by_cases h2 : lt y zero = true
  · have hy0 : 0 < -yv := by
      have := (lt_eq_true_iff hy toVal_zero_real).mp h2
      linarith
    obtain ⟨Q, ε, tε, h⟩ := clgamBox_conv hx (toVal_neg_of_coe hy) hy0
    refine ⟨fun w => conjC (Q w), ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold clgamAny
    rw [ite_eq_right h1, ite_eq_left h2, hw.1]
    refine ⟨rfl, ?_⟩
    have := hw.2.conj
    rwa [← CGamma.logGamma_conj (Complex.mem_slitPlane_iff.mpr (Or.inr hy0.ne')), conj_mk_neg] at this
  have hy0 := zero_of_not_lt hy h1 h2
  have hc := h0 hy0
  have hpos : lt zero x = true → 0 < xv := fun hc => (lt_eq_true_iff toVal_zero_real hx).mp hc
  have hneg : lt zero x = false → xv < 0 ∧ ∀ k : ℤ, xv ≠ k := fun hf => by
    rcases hc with hp | hn
    · rw [(lt_eq_true_iff toVal_zero_real hx).mpr hp] at hf
      exact Bool.noConfusion hf
    · exact hn
  have hG0 : Real.Gamma xv ≠ 0 := by
    rcases hc with hp | hn
    · exact (Real.Gamma_pos_of_pos hp).ne'
    · exact Real.Gamma_ne_zero fun m hm => hn.2 (-(m : ℤ)) (by rw [hm]; push_cast; ring)
  have hcore : CoreConv (gammaCore false x (expOf x) (lt zero x)) (Real.Gamma xv) := by
    simpa [gammaVal] using gammaCore_conv false hx (expOf x) hpos hneg
  obtain ⟨E, tE, hE⟩ := coreConv_ln hcore hG0
  set I : ℕ → Encl := fun w => if lt zero x then ptEncl zero else piInt w (truncToAzInt x - 1) with hI
  refine ⟨fun w => (realLn (gammaCore false x (expOf x) (lt zero x) w) (I w) w).getD (ptEncl zero, ptEncl zero),
    fun w => E w + 48 * |((truncToAzInt x - 1).toInt : ℝ)| * (1 / 2 : ℝ) ^ w, ?_, ?_⟩
  · have t := tE.add (tendsto_half_pow.const_mul (48 * |((truncToAzInt x - 1).toInt : ℝ)|))
    simp only [mul_zero, add_zero] at t
    exact t
  · filter_upwards [hE, eventually_ge_atTop 64] with w hw h64
    obtain ⟨neg, b, hcw, hA⟩ := hw
    unfold clgamAny
    rw [ite_eq_right h1, ite_eq_right h2, hcw, hy0, logGamma_real hc]
    have hI0 := axisIm_spec hx hc h64
    refine ⟨rfl, hA.mono (by linarith [hI0.width_nonneg]), hI0.mono (by linarith [hA.width_nonneg])⟩

/-! ### The sum -/

/-- `p + q − r` on enclosures; `none` if one is missing. -/
def clbetaSub (V : ℕ) (p q r : Option CEncl) : Option CEncl :=
  match p, q, r with
  | some p, some q, some r => some (cSub V (cAdd V p q) r)
  | _, _, _ => none

theorem clbetaSub_spec {V : ℕ} (hV : V ≠ 0) {p q r : Option CEncl} {z₁ z₂ z₃ : ℂ} (hp : ∀ p', p = some p' → IsC p' z₁)
    (hq : ∀ q', q = some q' → IsC q' z₂) (hr : ∀ r', r = some r' → IsC r' z₃) {t : CEncl} (h : clbetaSub V p q r = some t) :
    IsC t (z₁ + z₂ - z₃) := by
  unfold clbetaSub at h
  split at h
  · obtain rfl := Option.some.inj h
    exact cSub_isC hV (cAdd_isC hV (hp _ rfl) (hq _ rfl)) (hr _ rfl)
  · exact absurd h (by simp)

/-- **The combination of three convergent families of enclosures converges.** -/
theorem clbetaSub_conv {V : ℕ → ℕ} (hV : ∀ w, w + 64 ≤ V w) {P Q R : ℕ → Option CEncl} {z₁ z₂ z₃ : ℂ}
    (hP : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, P w = some (A w) ∧ CW (A w) z₁ (ε w))
    (hQ : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, Q w = some (A w) ∧ CW (A w) z₂ (ε w))
    (hR : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, R w = some (A w) ∧ CW (A w) z₃ (ε w)) :
    ∃ (T : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      clbetaSub (V w) (P w) (Q w) (R w) = some (T w) ∧ CW (T w) (z₁ + z₂ - z₃) (ε w) := by
  obtain ⟨A₁, ε₁, t₁, h₁⟩ := hP
  obtain ⟨A₂, ε₂, t₂, h₂⟩ := hQ
  obtain ⟨A₃, ε₃, t₃, h₃⟩ := hR
  have tu := tendsto_half_pow_of_le hV
  set ε₁₂ : ℕ → ℝ := fun w => ε₁ w + ε₂ w + 4 * (‖z₁ + z₂‖ + ε₁ w + ε₂ w) * (1 / 2 : ℝ) ^ V w with hε₁₂
  have t₁₂ : Tendsto ε₁₂ atTop (𝓝 0) := by
    have c := (t₁.add t₂).add (((((t₁.const_add ‖z₁ + z₂‖).add t₂)).const_mul 4).mul tu)
    simp only [add_zero, mul_zero] at c
    exact c
  set ε : ℕ → ℝ := fun w => ε₁₂ w + ε₃ w + 4 * (‖z₁ + z₂ - z₃‖ + ε₁₂ w + ε₃ w) * (1 / 2 : ℝ) ^ V w with hε
  have tε : Tendsto ε atTop (𝓝 0) := by
    have c := (t₁₂.add t₃).add (((((t₁₂.const_add ‖z₁ + z₂ - z₃‖).add t₃)).const_mul 4).mul tu)
    simp only [add_zero, mul_zero] at c
    exact c
  refine ⟨fun w => cSub (V w) (cAdd (V w) (A₁ w) (A₂ w)) (A₃ w), ε, tε, ?_⟩
  filter_upwards [h₁, h₂, h₃] with w hw₁ hw₂ hw₃
  have hV0 : V w ≠ 0 := by have := hV w; omega
  exact ⟨by rw [hw₁.1, hw₂.1, hw₃.1]; rfl, CW.sub hV0 (CW.add hV0 hw₁.2 hw₂.2 le_rfl) hw₃.2 le_rfl⟩

/-! ### Floats -/

/-- **The enclosure of `ln B(a, b)`** for finite complex floats `a = ar + i ai` and `b = br + i bi` at the working precision `w`;
`none` if a term is missing. -/
def clbetaBox (ar ai br bi : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  clbetaSub (w + 64) (clgamAny ar ai w) (clgamAny br bi w) (clgamAny (exactAdd ar br) (exactAdd ai bi) w)

/-- **`clbetaBox` encloses `ln B(a, b)`**, when none of `a`, `b`, `a + b` is a pole of `Γ`. -/
theorem clbetaBox_spec {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (h1 : b = 0 → 0 < a ∨ (a < 0 ∧ ∀ k : ℤ, a ≠ k)) (h2 : d = 0 → 0 < c ∨ (c < 0 ∧ ∀ k : ℤ, c ≠ k))
    (h3 : b + d = 0 → 0 < a + c ∨ (a + c < 0 ∧ ∀ k : ℤ, a + c ≠ k)) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : clbetaBox ar ai br bi w = some q) : IsC q (lnBetaC ⟨a, b⟩ ⟨c, d⟩) := by
  have e : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
  unfold lnBetaC
  rw [e]
  exact clbetaSub_spec (by omega) (fun _ hp => clgamAny_spec har hai h1 hw hp) (fun _ hp => clgamAny_spec hbr hbi h2 hw hp)
    (fun _ hp => clgamAny_spec (toVal_exactAdd_coe har hbr) (toVal_exactAdd_coe hai hbi) h3 hw hp) h

/-- **The enclosures `clbetaBox` converge** when none of `a`, `b`, `a + b` is a pole of `Γ`. -/
theorem clbetaBox_conv {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (h1 : b = 0 → 0 < a ∨ (a < 0 ∧ ∀ k : ℤ, a ≠ k)) (h2 : d = 0 → 0 < c ∨ (c < 0 ∧ ∀ k : ℤ, c ≠ k))
    (h3 : b + d = 0 → 0 < a + c ∨ (a + c < 0 ∧ ∀ k : ℤ, a + c ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, clbetaBox ar ai br bi w = some (Q w) ∧
      CW (Q w) (lnBetaC ⟨a, b⟩ ⟨c, d⟩) (ε w) := by
  have e : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
  unfold lnBetaC
  rw [e]
  exact clbetaSub_conv (V := fun w => w + 64) (fun w => le_rfl) (clgamAny_conv har hai h1) (clgamAny_conv hbr hbi h2)
    (clgamAny_conv (toVal_exactAdd_coe har hbr) (toVal_exactAdd_coe hai hbi) h3)

end Azurite.AzBigExpFloat
