/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaConv
public import Azurite.AzComplexBigExpFloat.ReciprocalGammaBracket
public import Azurite.AzBigExpFloat.Equiv.GammaWidth
public import Azurite.AzBigExpFloat.Equiv.Sum

@[expose] public section

/-!
# The enclosure of the complex Beta function

`B(a, b) = Γ(a) Γ(b) · (1/Γ)(a + b)` as a product of three complex enclosures (`cbetaMul`).  A factor (`cgamAny`) is

* off the real axis, the enclosure `cgamBox` of `Γ` or `crgamBox` of `1/Γ` in the upper half plane, conjugated in the lower one;
* on the real axis, the enclosure `gammaCore` of the real functions with its sign (`realC`), with the imaginary part `0`.

The sum `a + b` of two floats is formed exactly (`exactAdd`): it can be real when `a` and `b` are not, and then `1/Γ(a + b)` is a real
number.  The exponents are unbounded, so nothing overflows where `Γ(a) Γ(b)` is large and `1/Γ(a + b)` small.  The factors are
relatively accurate as complex numbers, so the product is accurate relative to `|B(a, b)|`; a part that is small against it costs
Ziv's loop as many bits as it is small.

`cgamAny_spec`, `cbetaBox_spec`: the enclosures hold the values.  `cgamAny_conv`, `cbetaMul_conv`, `cbetaBox_conv`: from some working
precision on they are found, and their widths tend to `0`.
-/

namespace Azurite.AzBigExpFloat

open Filter Topology

/-- `Γ(z)` (`recip = false`) or `1/Γ(z)`. -/
noncomputable def gC (recip : Bool) (z : ℂ) : ℂ := if recip then (Complex.Gamma z)⁻¹ else Complex.Gamma z

theorem gC_conj (recip : Bool) (z : ℂ) : gC recip ((starRingEnd ℂ) z) = (starRingEnd ℂ) (gC recip z) := by
  cases recip <;> simp [gC, Complex.Gamma_conj]

theorem gC_ofReal (recip : Bool) (x : ℝ) : gC recip ⟨x, 0⟩ = ((gammaVal recip x : ℝ) : ℂ) := by
  have e : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
  cases recip <;> simp [gC, gammaVal, e, Complex.Gamma_ofReal]

/-- The complex enclosure of a real number from its sign and a positive enclosure of its absolute value. -/
def realC (c : Option (Bool × Encl)) : Option CEncl := c.map fun t => (if t.1 then negE t.2 else t.2, ptEncl zero)

theorem realC_spec {c : Option (Bool × Encl)} {v : ℝ}
    (hc : ∀ neg b, c = some (neg, b) → IsEncl b ((if neg then -1 else 1) * v)) {q : CEncl} (h : realC c = some q) :
    IsC q ((v : ℝ) : ℂ) := by
  obtain ⟨⟨neg, b⟩, hnb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb := hc neg b hnb
  refine ⟨?_, by simpa using ptEncl_spec toVal_zero_real⟩
  cases neg
  · simpa using hb
  · have := isEncl_neg hb
    simpa [negE] using this

/-- **The enclosure of `Γ(x + iy)` or of `1/Γ(x + iy)`** for finite floats: the complex enclosures off the real axis, the real one on
it. -/
def cgamAny (recip : Bool) (x y : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  if lt zero y then (if recip then crgamBox x y w else cgamBox x y w)
  else if lt y zero then (if recip then crgamBox x (-y) w else cgamBox x (-y) w).map conjC
  else realC (gammaCore recip x (expOf x) (lt zero x) w)

theorem cgamUpper_spec {recip : Bool} {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (hy0 : 0 < yv) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : (if recip then crgamBox x y w else cgamBox x y w) = some q) : IsC q (gC recip ⟨xv, yv⟩) := by
  cases recip
  · simpa [gC] using cgamBox_spec hx hy hy0 hw (by simpa using h)
  · simpa [gC] using crgamBox_spec hx hy (by simpa using h)

/-- **`cgamAny` encloses the value**, away from `0` on the real axis. -/
theorem cgamAny_spec {recip : Bool} {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (h0 : yv = 0 → xv ≠ 0) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : cgamAny recip x y w = some q) : IsC q (gC recip ⟨xv, yv⟩) := by
  unfold cgamAny at h
  by_cases h1 : lt zero y = true
  · rw [ite_eq_left h1] at h
    exact cgamUpper_spec hx hy ((lt_eq_true_iff toVal_zero_real hy).mp h1) hw h
  rw [ite_eq_right h1] at h
  by_cases h2 : lt y zero = true
  · rw [ite_eq_left h2] at h
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp h
    have hy0 : 0 < -yv := by
      have := (lt_eq_true_iff hy toVal_zero_real).mp h2
      linarith
    have := conjC_isC (cgamUpper_spec hx (toVal_neg_of_coe hy) hy0 hw hq')
    rw [← gC_conj] at this
    have e : (starRingEnd ℂ) (⟨xv, -yv⟩ : ℂ) = ⟨xv, yv⟩ := by apply Complex.ext <;> simp
    rwa [e] at this
  rw [ite_eq_right h2] at h
  have hy0 : yv = 0 := by
    have a1 : ¬ 0 < yv := fun hc => h1 ((lt_eq_true_iff toVal_zero_real hy).mpr hc)
    have a2 : ¬ yv < 0 := fun hc => h2 ((lt_eq_true_iff hy toVal_zero_real).mpr hc)
    linarith [not_lt.mp a1, not_lt.mp a2]
  have hx0 := h0 hy0
  have hpos : lt zero x = true → 0 < xv := fun hc => (lt_eq_true_iff toVal_zero_real hx).mp hc
  have hneg : lt zero x = false → xv < 0 := fun hc => by
    refine lt_of_le_of_ne (not_lt.mp fun hcon => ?_) hx0
    rw [(lt_eq_true_iff toVal_zero_real hx).mpr hcon] at hc
    exact Bool.noConfusion hc
  have := realC_spec (v := gammaVal recip xv)
    (fun neg b hnb => (gammaCore_spec hx hpos hneg hw hnb).encloses0.encloses) h
  rw [hy0, gC_ofReal]
  exact this

/-- **The enclosures `cgamAny` converge** where the value is defined. -/
theorem cgamAny_conv (recip : Bool) {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal))
    (hy : y.toVal = some (yv : EReal)) (h0 : yv = 0 → 0 < xv ∨ (xv < 0 ∧ ∀ k : ℤ, xv ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cgamAny recip x y w = some (Q w) ∧ CW (Q w) (gC recip ⟨xv, yv⟩) (ε w) := by
  by_cases h1 : lt zero y = true
  · have hy0 := (lt_eq_true_iff toVal_zero_real hy).mp h1
    cases recip
    · obtain ⟨Q, ε, tε, h⟩ := cgamBox_conv hx hy hy0
      refine ⟨Q, ε, tε, ?_⟩
      filter_upwards [h] with w hw
      unfold cgamAny
      rw [ite_eq_left h1]
      simpa [gC] using hw
    · obtain ⟨Q, ε, tε, h⟩ := crgamBox_conv hx hy hy0
      refine ⟨Q, ε, tε, ?_⟩
      filter_upwards [h] with w hw
      unfold cgamAny
      rw [ite_eq_left h1]
      simpa [gC] using hw
  by_cases h2 : lt y zero = true
  · have hy0 : 0 < -yv := by
      have := (lt_eq_true_iff hy toVal_zero_real).mp h2
      linarith
    have e : (starRingEnd ℂ) (⟨xv, -yv⟩ : ℂ) = ⟨xv, yv⟩ := by apply Complex.ext <;> simp
    have key : ∀ {B : ℕ → Option CEncl}, (∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
        B w = some (Q w) ∧ CW (Q w) (gC recip ⟨xv, -yv⟩) (ε w)) →
        ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
          (B w).map conjC = some (Q w) ∧ CW (Q w) (gC recip ⟨xv, yv⟩) (ε w) := by
      rintro B ⟨Q, ε, tε, h⟩
      refine ⟨fun w => conjC (Q w), ε, tε, ?_⟩
      filter_upwards [h] with w hw
      refine ⟨by rw [hw.1]; rfl, ?_⟩
      have := hw.2.conj
      rwa [← gC_conj, e] at this
    have hb : ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
        (if recip then crgamBox x (-y) w else cgamBox x (-y) w) = some (Q w) ∧ CW (Q w) (gC recip ⟨xv, -yv⟩) (ε w) := by
      cases recip
      · simpa [gC] using cgamBox_conv hx (toVal_neg_of_coe hy) hy0
      · simpa [gC] using crgamBox_conv hx (toVal_neg_of_coe hy) hy0
    obtain ⟨Q, ε, tε, h⟩ := key hb
    refine ⟨Q, ε, tε, ?_⟩
    filter_upwards [h] with w hw
    unfold cgamAny
    rw [ite_eq_right h1, ite_eq_left h2]
    exact hw
  have hy0 : yv = 0 := by
    have a1 : ¬ 0 < yv := fun hc => h1 ((lt_eq_true_iff toVal_zero_real hy).mpr hc)
    have a2 : ¬ yv < 0 := fun hc => h2 ((lt_eq_true_iff hy toVal_zero_real).mpr hc)
    linarith [not_lt.mp a1, not_lt.mp a2]
  have hpos : lt zero x = true → 0 < xv := fun hc => (lt_eq_true_iff toVal_zero_real hx).mp hc
  have hneg : lt zero x = false → xv < 0 ∧ ∀ k : ℤ, xv ≠ k := fun hc => by
    rcases h0 hy0 with hp | hn
    · rw [(lt_eq_true_iff toVal_zero_real hx).mpr hp] at hc
      exact Bool.noConfusion hc
    · exact hn
  obtain ⟨E, tE, hE⟩ := gammaCore_conv recip hx (expOf x) hpos hneg
  refine ⟨fun w => (realC (gammaCore recip x (expOf x) (lt zero x) w)).getD (ptEncl zero, ptEncl zero), E, tE, ?_⟩
  filter_upwards [hE] with w hw
  obtain ⟨neg, b, hc, -, hA⟩ := hw
  unfold cgamAny
  rw [ite_eq_right h1, ite_eq_right h2, hc, hy0, gC_ofReal]
  refine ⟨rfl, ?_, ?_⟩
  · show AEncl (if neg then negE b else b) _ _
    cases neg
    · simpa using hA
    · have := hA.negE
      simpa using this
  · exact ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simpa using hA.width_nonneg⟩

/-! ### The product -/

/-- The product of three enclosures; `none` if one is missing. -/
def cbetaMul (V : ℕ) (p q r : Option CEncl) : Option CEncl :=
  match p, q, r with
  | some p, some q, some r => some (cMul V (cMul V p q) r)
  | _, _, _ => none

theorem cbetaMul_spec {V : ℕ} (hV : V ≠ 0) {p q r : Option CEncl} {z₁ z₂ z₃ : ℂ} (hp : ∀ p', p = some p' → IsC p' z₁)
    (hq : ∀ q', q = some q' → IsC q' z₂) (hr : ∀ r', r = some r' → IsC r' z₃) {t : CEncl} (h : cbetaMul V p q r = some t) :
    IsC t (z₁ * z₂ * z₃) := by
  unfold cbetaMul at h
  split at h
  · obtain rfl := Option.some.inj h
    exact cMul_isC hV (cMul_isC hV (hp _ rfl) (hq _ rfl)) (hr _ rfl)
  · exact absurd h (by simp)

theorem tendsto_half_pow_of_le {V : ℕ → ℕ} (hV : ∀ w, w + 64 ≤ V w) : Tendsto (fun w => (1 / 2 : ℝ) ^ V w) atTop (𝓝 0) :=
  squeeze_zero (fun w => by positivity)
    (fun w => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hV w; omega)) tendsto_half_pow

/-- **The product of three convergent families of enclosures converges.** -/
theorem cbetaMul_conv {V : ℕ → ℕ} (hV : ∀ w, w + 64 ≤ V w) {P Q R : ℕ → Option CEncl} {z₁ z₂ z₃ : ℂ}
    (hP : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, P w = some (A w) ∧ CW (A w) z₁ (ε w))
    (hQ : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, Q w = some (A w) ∧ CW (A w) z₂ (ε w))
    (hR : ∃ (A : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, R w = some (A w) ∧ CW (A w) z₃ (ε w)) :
    ∃ (T : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop,
      cbetaMul (V w) (P w) (Q w) (R w) = some (T w) ∧ CW (T w) (z₁ * z₂ * z₃) (ε w) := by
  obtain ⟨A₁, ε₁, t₁, h₁⟩ := hP
  obtain ⟨A₂, ε₂, t₂, h₂⟩ := hQ
  obtain ⟨A₃, ε₃, t₃, h₃⟩ := hR
  have tu := tendsto_half_pow_of_le hV
  set ε₁₂ : ℕ → ℝ := fun w => 2 * (ε₁ w * (‖z₂‖ + ε₂ w) + (‖z₁‖ + ε₁ w) * ε₂ w)
    + 32 * ((‖z₁‖ + ε₁ w) * (‖z₂‖ + ε₂ w)) * (1 / 2 : ℝ) ^ V w with hε₁₂
  have t₁₂ : Tendsto ε₁₂ atTop (𝓝 0) := by
    have a := ((t₁.mul (t₂.const_add ‖z₂‖)).add ((t₁.const_add ‖z₁‖).mul t₂)).const_mul 2
    have b := (((t₁.const_add ‖z₁‖).mul (t₂.const_add ‖z₂‖)).const_mul 32).mul tu
    have c := a.add b
    simp only [zero_mul, mul_zero, add_zero] at c
    exact c
  set ε : ℕ → ℝ := fun w => 2 * (ε₁₂ w * (‖z₃‖ + ε₃ w) + (‖z₁ * z₂‖ + ε₁₂ w) * ε₃ w)
    + 32 * ((‖z₁ * z₂‖ + ε₁₂ w) * (‖z₃‖ + ε₃ w)) * (1 / 2 : ℝ) ^ V w with hε
  have tε : Tendsto ε atTop (𝓝 0) := by
    have a := ((t₁₂.mul (t₃.const_add ‖z₃‖)).add ((t₁₂.const_add ‖z₁ * z₂‖).mul t₃)).const_mul 2
    have b := (((t₁₂.const_add ‖z₁ * z₂‖).mul (t₃.const_add ‖z₃‖)).const_mul 32).mul tu
    have c := a.add b
    simp only [zero_mul, mul_zero, add_zero] at c
    exact c
  refine ⟨fun w => cMul (V w) (cMul (V w) (A₁ w) (A₂ w)) (A₃ w), ε, tε, ?_⟩
  filter_upwards [h₁, h₂, h₃] with w hw₁ hw₂ hw₃
  have hV0 : V w ≠ 0 := by have := hV w; omega
  have hu : (1 / 2 : ℝ) ^ V w ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ V w ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hV w; omega)
      _ = 1 / 8 := by norm_num
  refine ⟨by rw [hw₁.1, hw₂.1, hw₃.1]; rfl, ?_⟩
  have c₁₂ : CW (cMul (V w) (A₁ w) (A₂ w)) (z₁ * z₂) (ε₁₂ w) :=
    (CW.mul hV0 hu hw₁.2 hw₂.2 le_rfl le_rfl).mono (le_of_eq (by rw [hε₁₂]; ring))
  exact (CW.mul hV0 hu c₁₂ hw₃.2 le_rfl le_rfl).mono (le_of_eq (by rw [hε]; ring))

/-! ### Floats -/

/-- **The enclosure of `B(a, b)`** for finite complex floats `a = ar + i ai` and `b = br + i bi` at the working precision `w`; `none`
if a factor is missing. -/
def cbetaBox (ar ai br bi : AzBigExpFloat) (w : ℕ) : Option CEncl :=
  cbetaMul (w + 64) (cgamAny false ar ai w) (cgamAny false br bi w) (cgamAny true (exactAdd ar br) (exactAdd ai bi) w)

theorem toVal_exactAdd_coe {x y : AzBigExpFloat} {xv yv : ℝ} (hx : x.toVal = some (xv : EReal)) (hy : y.toVal = some (yv : EReal)) :
    (exactAdd x y).toVal = some ((xv + yv : ℝ) : EReal) := by
  rw [toVal_exactAdd (isFinite_of_toVal_coe hx) (isFinite_of_toVal_coe hy), fval_of_toVal_coe hx, fval_of_toVal_coe hy]

theorem gC_mul_eq (z w : ℂ) : gC false z * gC false w * gC true (z + w) = Complex.Gamma z * Complex.Gamma w / Complex.Gamma (z + w) := by
  simp [gC, div_eq_mul_inv]

/-- **`cbetaBox` encloses `Γ(a) Γ(b) / Γ(a + b)`**, when neither `a`, `b` nor `a + b` is `0`. -/
theorem cbetaBox_spec {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (h1 : b = 0 → a ≠ 0) (h2 : d = 0 → c ≠ 0) (h3 : b + d = 0 → a + c ≠ 0) {w : ℕ} (hw : 64 ≤ w) {q : CEncl}
    (h : cbetaBox ar ai br bi w = some q) :
    IsC q (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) := by
  rw [← gC_mul_eq]
  have e : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
  rw [e]
  exact cbetaMul_spec (by omega) (fun _ hp => cgamAny_spec har hai h1 hw hp) (fun _ hp => cgamAny_spec hbr hbi h2 hw hp)
    (fun _ hp => cgamAny_spec (toVal_exactAdd_coe har hbr) (toVal_exactAdd_coe hai hbi) h3 hw hp) h

/-- **The enclosures `cbetaBox` converge** when none of `a`, `b`, `a + b` is `0` or a negative integer. -/
theorem cbetaBox_conv {ar ai br bi : AzBigExpFloat} {a b c d : ℝ} (har : ar.toVal = some (a : EReal))
    (hai : ai.toVal = some (b : EReal)) (hbr : br.toVal = some (c : EReal)) (hbi : bi.toVal = some (d : EReal))
    (h1 : b = 0 → 0 < a ∨ (a < 0 ∧ ∀ k : ℤ, a ≠ k)) (h2 : d = 0 → 0 < c ∨ (c < 0 ∧ ∀ k : ℤ, c ≠ k))
    (h3 : b + d = 0 → 0 < a + c ∨ (a + c < 0 ∧ ∀ k : ℤ, a + c ≠ k)) :
    ∃ (Q : ℕ → CEncl) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ w in atTop, cbetaBox ar ai br bi w = some (Q w) ∧
      CW (Q w) (Complex.Gamma ⟨a, b⟩ * Complex.Gamma ⟨c, d⟩ / Complex.Gamma (⟨a, b⟩ + ⟨c, d⟩)) (ε w) := by
  rw [← gC_mul_eq]
  have e : (⟨a, b⟩ + ⟨c, d⟩ : ℂ) = ⟨a + c, b + d⟩ := rfl
  rw [e]
  exact cbetaMul_conv (V := fun w => w + 64) (fun w => le_rfl) (cgamAny_conv false har hai h1) (cgamAny_conv false hbr hbi h2)
    (cgamAny_conv true (toVal_exactAdd_coe har hbr) (toVal_exactAdd_coe hai hbi) h3)

end Azurite.AzBigExpFloat
