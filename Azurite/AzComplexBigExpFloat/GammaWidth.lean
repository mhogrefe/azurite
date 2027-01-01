/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaBracket
public import Azurite.Theory.Transcendental.StirlingTermBound

@[expose] public section

/-!
# The enclosure of the complex gamma function converges

For a fixed argument the widths of the two parts of `cgamBoxE` tend to `0` as the working precision grows (`cgamBox_conv` in
`GammaConv.lean`).  This is what makes the loop of `gammaPrecRound` end with enough fuel whenever the value is no rounding boundary.
This file has the bounds at one working precision.

The shift `δ` and the number `M` of terms of Stirling's series grow with the working precision `w`, both up to about `w/2`, and the
intermediate values grow with them, so the widths are followed step by step:

* **The series** (`SeriesHyp.series_width`, `MuHyp.width`).  The enclosure of `y^(−(2k−1))` has the relative width
  `R_k ≤ 3^k (r₁ + c)`: each multiplication by the enclosure of `y^(−2)` at most triples it, and `3^M 2^(−V)` is still
  geometrically small for `M ≤ w/2 + 6`.  The terms are at most `(9/10)^(2k−1)` (`stirlingTerm_le`), so the sum has an absolute width of the same kind, and the remainder at the end of
  the table is at most a multiple of `(Ũ (9/10)²)^M`, which tends to `0` since `Ũ → 1`.
* **The rising product** (`cgamRising_rc`), in the same way, relative to its modulus.
* **The exponential** (`cgamExp_rc`) turns the absolute width of the exponent into a relative one, and the quotients keep relative
  widths (`RC.div`), down to the value `Γ(z)`, which does not depend on `w`.
* `cgamCore_at` puts these together for `cgamCore`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Complex (I)

/-! ### The series -/

/-- `c = 2r₂ + 128 · 2^(−V)`: what one multiplication by the enclosure of `y^(−2)` adds to the relative width. -/
noncomputable def serC (V : ℕ) (r₂ : ℝ) : ℝ := 2 * r₂ + 128 * (1 / 2 : ℝ) ^ V

/-- The bound `3^M (r₁ + c)` of the relative widths of the powers. -/
noncomputable def serT (V M : ℕ) (r₁ r₂ : ℝ) : ℝ := 3 ^ M * (r₁ + serC V r₂)

/-- The bound of the width of a term. -/
noncomputable def serEta (V M : ℕ) (r₁ r₂ : ℝ) : ℝ := 2 * serT V M r₁ r₂ + 40 * (1 / 2 : ℝ) ^ V

/-- The bound of what a term adds to the width of the sum. -/
noncomputable def serEta' (V M : ℕ) (r₁ r₂ : ℝ) : ℝ := serEta V M r₁ r₂ + 4 * ((M : ℝ) + 2) * (1 / 2 : ℝ) ^ V

/-- The hypotheses of `cgamSeries_width`. -/
structure SeriesHyp (V : ℕ) (y : ℂ) (inv2 : CEncl) (U xi2 bhi tol : AzBigExpFloat) (M : ℕ) (r₁ r₂ Ub tolv ρb : ℝ) : Prop where
  hV : 64 ≤ V
  hy : 1 ≤ y.re
  hM : (M : ℝ) ≤ 27 / 10 * ‖y‖
  hinv2 : RC inv2 ((y ^ 2)⁻¹) r₂
  hr2 : 0 ≤ r₂ ∧ r₂ ≤ 1 / 4
  hr1 : 0 ≤ r₁
  hU : Between U (secSq y) Ub
  hx : UpperOf xi2 ((y.re ^ 2)⁻¹)
  hb : UpperOf bhi |y.im|
  htol : tol.toVal = some (tolv : EReal)
  hT : serT V M r₁ r₂ ≤ 1 / 8
  hE : (M : ℝ) * serEta' V M r₁ r₂ ≤ 1
  hρ1 : tolv ≤ ρb
  hρ2 : (Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ M * (4 * (9 / 10 : ℝ) ^ (2 * M - 1) + 4 * serEta V M r₁ r₂) * (1 + 2 * (1 / 2 : ℝ) ^ V) ≤ ρb

section SeriesWidth

variable {V : ℕ} {y : ℂ} {inv2 : CEncl} {U xi2 bhi tol : AzBigExpFloat} {M : ℕ} {r₁ r₂ Ub tolv ρb : ℝ}

theorem half_pow_le_4096 {V : ℕ} (hV : 64 ≤ V) : (1 / 2 : ℝ) ^ V ≤ 1 / 4096 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 12 ≤ V)).trans (by norm_num)

/-- The modulus of a term of Stirling's series. -/
theorem norm_stirlingTermC (i : ℕ) (y : ℂ) : ‖CGamma.stirlingTermC i y‖ = stirlingCoeffT (i + 1) / ‖y‖ ^ (2 * i + 1) := by
  rw [CGamma.stirlingTermC, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (stirlingCoeffT_pos (by omega))]

theorem SeriesHyp.norm_pos (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) : 1 ≤ ‖y‖ :=
  H.hy.trans (Complex.re_le_norm y)

/-- The terms of the table are at most `(9/10)^(2k−1)`. -/
theorem SeriesHyp.term_le (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    stirlingCoeffT k / ‖y‖ ^ (2 * k - 1) ≤ (9 / 10 : ℝ) ^ (2 * k - 1) :=
  stirlingTerm_le hk (by linarith [H.norm_pos]) (le_trans (by exact_mod_cast hkM) H.hM)

theorem SeriesHyp.term_le_one (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    stirlingCoeffT k / ‖y‖ ^ (2 * k - 1) ≤ 1 :=
  (H.term_le hk hkM).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- The partial sums are at most the number of their terms. -/
theorem SeriesHyp.norm_sum_le (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hkM : k ≤ M) :
    ‖∑ i ∈ range k, CGamma.stirlingTermC i y‖ ≤ k := by
  calc ‖∑ i ∈ range k, CGamma.stirlingTermC i y‖ ≤ ∑ i ∈ range k, ‖CGamma.stirlingTermC i y‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ _i ∈ range k, (1 : ℝ) := sum_le_sum fun i hi => by
        rw [norm_stirlingTermC, show 2 * i + 1 = 2 * (i + 1) - 1 by omega]
        exact H.term_le_one (by omega) (by have := mem_range.mp hi; omega)
    _ = k := by simp

theorem SeriesHyp.facts (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) :
    0 ≤ serC V r₂ ∧ 0 ≤ serT V M r₁ r₂ ∧ 0 ≤ serEta V M r₁ r₂ ∧ serEta V M r₁ r₂ ≤ serEta' V M r₁ r₂ ∧ serEta V M r₁ r₂ ≤ 1 := by
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu := half_pow_le_4096 H.hV
  have hc : 0 ≤ serC V r₂ := by unfold serC; linarith [H.hr2.1]
  have hT : 0 ≤ serT V M r₁ r₂ := by unfold serT; exact mul_nonneg (by positivity) (by linarith [H.hr1])
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨hc, hT, by unfold serEta; linarith, by unfold serEta'; nlinarith, ?_⟩
  unfold serEta
  linarith [H.hT]

/-- **The width of a term**: `η`, and the term is `(a_k) y^(−(2k−1))`. -/
theorem SeriesHyp.term_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {p : CEncl} {R : ℝ} (hp : RC p ((y ^ (2 * k - 1))⁻¹) R) (hR0 : 0 ≤ R) (hR : R ≤ serT V M r₁ r₂) :
    CW (cgamTerm V (AzNat.tangentNumbers M) k p) ((stirlingCoeffT k : ℂ) * (y ^ (2 * k - 1))⁻¹) (serEta V M r₁ r₂) := by
  have : NeZero V := ⟨by have := H.hV; omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu := half_pow_le_4096 H.hV
  set u := (1 / 2 : ℝ) ^ V with hudef
  have ha := stirlingCoeffT_pos hk
  set a := stirlingCoeffT k with hadef
  set w := (y ^ (2 * k - 1))⁻¹ with hw
  have hn1 := H.norm_pos
  have hwn : ‖w‖ = 1 / ‖y‖ ^ (2 * k - 1) := by rw [hw, norm_inv, norm_pow, one_div]
  have ht : a * ‖w‖ ≤ 1 := by
    rw [hwn, mul_one_div]; exact H.term_le_one hk hkM
  have hwn0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hc := (cgamCoeff_lencl H.hV hk hkM).toA (by positivity) (by rw [← hudef]; linarith)
  rw [← hudef] at hc
  have hR8 : R ≤ 1 / 8 := hR.trans H.hT
  have key : R * ‖w‖ * (a * (1 + 12 * u)) + (1 + R) * ‖w‖ * (2 * a * (6 * u)) + 4 * ((1 + R) * ‖w‖) * (a * (1 + 12 * u)) * u
      ≤ serEta V M r₁ r₂ := by
    have e : R * ‖w‖ * (a * (1 + 12 * u)) + (1 + R) * ‖w‖ * (2 * a * (6 * u)) + 4 * ((1 + R) * ‖w‖) * (a * (1 + 12 * u)) * u
        = (a * ‖w‖) * (R * (1 + 12 * u) + (1 + R) * (12 * u) + 4 * (1 + R) * (1 + 12 * u) * u) := by ring
    rw [e]
    have k1 : R * u ≤ u / 8 := by nlinarith
    have k2 : u * u ≤ u / 4096 := by nlinarith
    have k3 : R * u * u ≤ u / 8 := by nlinarith
    have h1 : R * (1 + 12 * u) + (1 + R) * (12 * u) + 4 * (1 + R) * (1 + 12 * u) * u ≤ 2 * R + 40 * u := by
      have e' : R * (1 + 12 * u) + (1 + R) * (12 * u) + 4 * (1 + R) * (1 + 12 * u) * u
          = R + 28 * (R * u) + 16 * u + 48 * (u * u) + 48 * (R * u * u) := by ring
      rw [e']
      linarith
    have h2 : 0 ≤ 2 * R + 40 * u := by positivity
    calc (a * ‖w‖) * (R * (1 + 12 * u) + (1 + R) * (12 * u) + 4 * (1 + R) * (1 + 12 * u) * u)
        ≤ (a * ‖w‖) * (2 * R + 40 * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 * (2 * R + 40 * u) := mul_le_mul_of_nonneg_right ht h2
      _ ≤ serEta V M r₁ r₂ := by unfold serEta; rw [← hudef]; linarith
  have hBb : a + 2 * a * (6 * u) ≤ a * (1 + 12 * u) := by nlinarith
  constructor
  · have := AEncl.mulPos (W := V) hp.1 hc (Ba := (1 + R) * ‖w‖) (Bb := a * (1 + 12 * u))
      (by linarith [Complex.abs_re_le_norm w]) hBb
    rw [← hudef] at this
    rw [Complex.re_ofReal_mul, mul_comm]
    exact this.mono key
  · have := AEncl.mulPos (W := V) hp.2 hc (Ba := (1 + R) * ‖w‖) (Bb := a * (1 + 12 * u))
      (by linarith [Complex.abs_im_le_norm w]) hBb
    rw [← hudef] at this
    rw [Complex.im_ofReal_mul, mul_comm]
    exact this.mono key

/-- The width when the series is closed before the term of index `k`. -/
theorem SeriesHyp.close_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {p acc : CEncl} {uu q : AzBigExpFloat} {R e : ℝ} (hp : RC p ((y ^ (2 * k - 1))⁻¹) R)
    (hacc : CW acc (∑ i ∈ range (k - 1), CGamma.stirlingTermC i y) e) (he : e ≤ ((k - 1 : ℕ) : ℝ) * serEta' V M r₁ r₂)
    (hu : UpperOf uu (secSq y ^ k)) (hq : UpperOf q ((y.re ^ (2 * k))⁻¹))
    (hv : ∀ v : ℝ, (mulUp V uu (radE V (cgamTerm V (AzNat.tangentNumbers M) k p))).toVal = some (v : EReal) → v ≤ ρb) :
    CW (cgamClose V (AzNat.tangentNumbers M) U bhi k p acc uu q) (DLMF.stirlingJ y)
      ((M : ℝ) * serEta' V M r₁ r₂ + 2 * ρb + 4 * ((M : ℝ) + 2 + ρb) * (1 / 2 : ℝ) ^ V) := by
  have hV0 : V ≠ 0 := by have := H.hV; omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hy0 : 0 < y.re := by linarith [H.hy]
  obtain ⟨hc0, hT0, hη0, hηη', hη1⟩ := H.facts
  have hη'0 : 0 ≤ serEta' V M r₁ r₂ := hη0.trans hηη'
  obtain ⟨v, v', hvv, hvv', h1, h2, h3⟩ := cgamClose_bounds H.hV hy0 H.hU.upperOf H.hb hk hkM hp.isC hu hq
  have hvρ := hv v hvv
  have hJ := CGamma.stirlingJ_eq_sum_add hk y
  have hS : ‖∑ i ∈ range (k - 1), CGamma.stirlingTermC i y‖ ≤ M :=
    (H.norm_sum_le (k := k - 1) (by omega)).trans (by exact_mod_cast (by omega : k - 1 ≤ M))
  have hkM' : (((k - 1 : ℕ) : ℝ)) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
  have heM : e ≤ (M : ℝ) * serEta' V M r₁ r₂ := he.trans (mul_le_mul_of_nonneg_right hkM' hη'0)
  have he1 : e ≤ 1 := heM.trans H.hE
  have hv0 : 0 ≤ v := (norm_nonneg _).trans h1
  have hv'0 : 0 ≤ v' := (abs_nonneg _).trans h2
  unfold cgamClose
  constructor
  · have := AEncl.widen hV0 hacc.1 hvv (z := (DLMF.stirlingJ y).re) (B := (M : ℝ) + 2 + ρb)
      (by rw [hJ, ← Complex.sub_re, add_sub_cancel_left]; exact (Complex.abs_re_le_norm _).trans h1)
      (by linarith [(Complex.abs_re_le_norm _).trans hS])
    exact this.mono (by nlinarith)
  · have := AEncl.widen hV0 hacc.2 hvv' (z := (DLMF.stirlingJ y).im) (B := (M : ℝ) + 2 + ρb)
      (by rwa [hJ, ← Complex.sub_im, add_sub_cancel_left])
      (by linarith [(Complex.abs_im_le_norm _).trans hS])
    exact this.mono (by nlinarith)

/-- The bound of the remainder when the table ends. -/
theorem SeriesHyp.last_val (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) (hM : 1 ≤ M) {p : CEncl} {uu : AzBigExpFloat} {R : ℝ}
    (hp : RC p ((y ^ (2 * M - 1))⁻¹) R) (hR0 : 0 ≤ R) (hR : R ≤ serT V M r₁ r₂)
    (hu : Between uu (secSq y ^ M) ((Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ M)) (v : ℝ)
    (hv : (mulUp V uu (radE V (cgamTerm V (AzNat.tangentNumbers M) M p))).toVal = some (v : EReal)) : v ≤ ρb := by
  have hV0 : V ≠ 0 := by have := H.hV; omega
  have hy0 : 0 < y.re := by linarith [H.hy]
  have hU0 : 0 ≤ secSq y := by
    have := CGamma.one_le_secSq hy0
    unfold secSq
    linarith
  have hτ := H.term_width hM le_rfl hp hR0 hR
  obtain ⟨hc0, hT0, hη0, hηη', hη1⟩ := H.facts
  have ha := stirlingCoeffT_pos hM
  have hτn : ‖(stirlingCoeffT M : ℂ) * (y ^ (2 * M - 1))⁻¹‖ = stirlingCoeffT M / ‖y‖ ^ (2 * M - 1) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv]
  have hτle := H.term_le hM le_rfl
  obtain ⟨r, hr, r1, r2⟩ := radE_le H.hV
    (by obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hτ.1; exact ⟨l, h, hl, hh, h1, h2, h3⟩)
    (by obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hτ.2; exact ⟨l, h, hl, hh, h1, h2, h3⟩)
  rw [hτn] at r1 r2
  have hrad : Between (radE V (cgamTerm V (AzNat.tangentNumbers M) M p)) (stirlingCoeffT M / ‖y‖ ^ (2 * M - 1))
      (4 * (9 / 10 : ℝ) ^ (2 * M - 1) + 4 * serEta V M r₁ r₂) := ⟨r, hr, r1, by linarith⟩
  obtain ⟨v₀, hv₀, -, h2⟩ := Between.mul hV0 hu hrad (by positivity) (by have := H.norm_pos; positivity)
  rw [hv₀, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
  rw [← hv]
  exact h2.trans H.hρ2

/-- **The width of the series**: that of the sum of the terms, twice the bound of the remainder, and the rounding. -/
theorem SeriesHyp.series_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) :
    ∀ (fuel k : ℕ) (p acc : CEncl) (uu q : AzBigExpFloat) (R e : ℝ), 1 ≤ k → k + fuel = M → RC p ((y ^ (2 * k - 1))⁻¹) R → 0 ≤ R →
      R + serC V r₂ / 2 ≤ 3 ^ k * (r₁ + serC V r₂) → CW acc (∑ i ∈ range (k - 1), CGamma.stirlingTermC i y) e →
      e ≤ ((k - 1 : ℕ) : ℝ) * serEta' V M r₁ r₂ → Between uu (secSq y ^ k) ((Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ k) →
      UpperOf q ((y.re ^ (2 * k))⁻¹) →
      CW (cgamSeries V (AzNat.tangentNumbers M) inv2 U xi2 bhi tol fuel k p acc uu q) (DLMF.stirlingJ y)
        ((M : ℝ) * serEta' V M r₁ r₂ + 2 * ρb + 4 * ((M : ℝ) + 2 + ρb) * (1 / 2 : ℝ) ^ V)
  | 0, k, p, acc, uu, q, R, e, hk, hkM, hp, hR0, hR, hacc, he, hu, hq => by
    obtain rfl : k = M := by omega
    obtain ⟨hc0, -, -, -, -⟩ := H.facts
    have hRT : R ≤ serT V k r₁ r₂ := by unfold serT; linarith
    rw [cgamSeries]
    exact H.close_width hk le_rfl hp hacc he hu.upperOf hq (H.last_val hk hp hR0 hRT hu)
  | fuel + 1, k, p, acc, uu, q, R, e, hk, hkM, hp, hR0, hR, hacc, he, hu, hq => by
    have hV0 : V ≠ 0 := by have := H.hV; omega
    have hkM' : k ≤ M := by omega
    obtain ⟨hc0, hT0, hη0, hηη', hη1⟩ := H.facts
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    have hu8 := half_pow_le_4096 H.hV
    have hpow : (3 : ℝ) ^ k ≤ 3 ^ M := pow_le_pow_right₀ (by norm_num) hkM'
    have hrc0 : 0 ≤ r₁ + serC V r₂ := by linarith [H.hr1]
    have hRT : R ≤ serT V M r₁ r₂ := by
      unfold serT
      nlinarith [mul_le_mul_of_nonneg_right hpow hrc0]
    have hR8 : R ≤ 1 / 8 := hRT.trans H.hT
    rw [cgamSeries]
    by_cases hc : le (mulUp V uu (radE V (cgamTerm V (AzNat.tangentNumbers M) k p))) tol = true
    · rw [ite_eq_left hc]
      exact H.close_width hk hkM' hp hacc he hu.upperOf hq fun v hv => ((le_eq_true_iff hv H.htol).mp hc).trans H.hρ1
    · rw [ite_eq_right hc]
      have hy0 : 0 < y.re := by linarith [H.hy]
      have hU0 : 0 ≤ secSq y := by
        have := CGamma.one_le_secSq hy0
        unfold secSq
        linarith
      have hτ := H.term_width hk hkM' hp hR0 hRT
      rw [coeff_mul_inv_eq hk] at hτ
      have hS := H.norm_sum_le (k := k - 1 + 1) (by omega)
      rw [sum_range_succ] at hS
      have hSM : (((k - 1 + 1 : ℕ) : ℝ)) ≤ M := by exact_mod_cast (by omega : k - 1 + 1 ≤ M)
      have hkη : ((k - 1 : ℕ) : ℝ) * serEta' V M r₁ r₂ ≤ (M : ℝ) * serEta' V M r₁ r₂ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - 1 ≤ M)) (hη0.trans hηη')
      have he1 : e ≤ 1 := (he.trans hkη).trans H.hE
      have hacc' : CW (if k % 2 = 1 then cAdd V acc (cgamTerm V (AzNat.tangentNumbers M) k p)
          else cSub V acc (cgamTerm V (AzNat.tangentNumbers M) k p)) (∑ i ∈ range (k + 1 - 1), CGamma.stirlingTermC i y)
          (e + serEta' V M r₁ r₂) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, sum_range_succ]
        by_cases hodd : k % 2 = 1
        · rw [ite_eq_left hodd]
          have e1 : (((-1 : ℝ) ^ (k - 1) : ℝ) : ℂ) = 1 := by
            have : Even (k - 1) := by rw [Nat.even_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e1, one_mul] at hτ
          have := CW.add hV0 hacc hτ (B := (M : ℝ) + 2) (by linarith)
          exact this.mono (by unfold serEta'; linarith)
        · rw [ite_eq_right hodd]
          have e1 : (((-1 : ℝ) ^ (k - 1) : ℝ) : ℂ) = -1 := by
            have : Odd (k - 1) := by rw [Nat.odd_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e1, neg_one_mul] at hτ
          have := CW.sub hV0 hacc hτ (B := (M : ℝ) + 2) (by rw [sub_neg_eq_add]; linarith)
          rw [sub_neg_eq_add] at this
          exact this.mono (by unfold serEta'; linarith)
      have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega]; push_cast; ring
      have hp' := RC.mul hV0 (by linarith) hp H.hinv2 hR0 (by linarith) H.hr2.1 (by linarith [H.hr2.2])
      rw [← mul_inv, ← pow_add, show 2 * k - 1 + 2 = 2 * (k + 1) - 1 by omega] at hp'
      have hRr : 4 * R * r₂ ≤ R := by nlinarith [H.hr2.2, H.hr2.1]
      refine H.series_width fuel (k + 1) _ _ _ _ _ _ (by omega) (by omega) hp' (by nlinarith [H.hr2.1]) ?_ hacc'
        (by rw [hcast]; linarith) ?_ ?_
      · have e2 : (3 : ℝ) ^ (k + 1) * (r₁ + serC V r₂) = 3 * (3 ^ k * (r₁ + serC V r₂)) := by ring
        rw [e2]
        unfold serC at hR ⊢
        linarith
      · obtain ⟨v, hv, h1, h2⟩ := Between.mul hV0 hu H.hU (by positivity) hU0
        exact ⟨v, hv, by rw [pow_succ]; exact h1, by rw [pow_succ]; linarith⟩
      · have := hq.mul hV0 H.hx (by positivity) (by positivity)
        rwa [← mul_inv, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring] at this

end SeriesWidth

/-! ### The exponential -/

/-- The bound of the widths of the cosine and of the sine of an enclosure of width `ε`. -/
noncomputable def trigW (V : ℕ) (ε : ℝ) : ℝ := sinCosEpsW (V + 12) + 4 * ε + 16 * (1 / 2 : ℝ) ^ V

/-- The bound of the relative width of the exponential of an enclosure of width `ε`. -/
noncomputable def expLam (V : ℕ) (ε : ℝ) : ℝ := 80 * ((V : ℝ) + 9) * (1 / 2 : ℝ) ^ V + 24 * ε + (1 / 2 : ℝ) ^ V / 4

theorem sinCosEpsW_nonneg (V : ℕ) : 0 ≤ sinCosEpsW V := by unfold sinCosEpsW; positivity

theorem trigEncl1_width (sn : Bool) {V : ℕ} (hV : 64 ≤ V) {θ : Encl} {x ε : ℝ} (hθ : AEncl θ x ε) (hε : ε ≤ 1) :
    AEncl (trigEncl1 sn θ V) (cosSin sn x) (trigW V ε) := by
  have : NeZero V := ⟨by omega⟩
  obtain ⟨lo, hi, hlo, hhi, h1, h2, h3⟩ := hθ
  have hb := abs_fval_lt_expOf (isFinite_of_toVal_coe hlo)
  rw [fval_of_toVal_coe hlo] at hb
  have hat : AEncl (cosSinAt sn θ.1 (expOf θ.1) V) (cosSin sn lo) (sinCosEpsW (V + 12)) := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := cosSinAt_spec sn hlo hb hV
    refine ⟨l, h, hl, hh, k1, k2, k3.trans (le_of_eq ?_)⟩
    unfold cosSinEps sinEps cosEps sinCosEps
    split_ifs <;> rfl
  have hc1 : sinCosEpsW (V + 12) ≤ 1 := by
    have := sinCosEps_le_one 0 hV
    unfold sinCosEps at this
    exact this
  obtain ⟨r, hr, r1, r2⟩ := subCeiling_abs hhi hlo 64
  have hw0 : 0 ≤ hi - lo := by linarith
  rw [abs_of_nonneg hw0] at r2
  have hr2 : r ≤ 2 * ε := by
    have : (1 / 2 : ℝ) ^ 64 ≤ 1 / 2 := by norm_num
    nlinarith
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hz : |cosSin sn x - cosSin sn lo| ≤ r := by
    refine (abs_cosSin_sub_le sn x lo).trans ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  have := AEncl.widen (by omega : V ≠ 0) hat hr hz (B := 4) (by linarith [abs_cosSin_le_one sn lo])
  exact this.mono (by unfold trigW; nlinarith)

theorem cgamCis_width {V : ℕ} (hV : 64 ≤ V) {θ : Encl} {x ε : ℝ} (hθ : AEncl θ x ε) (hε : ε ≤ 1) :
    AEncl (cgamCis V θ).1 (Real.cos x) (trigW V ε) ∧ AEncl (cgamCis V θ).2 (Real.sin x) (trigW V ε) := by
  have hV0 : V ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hs := sinCosEpsW_nonneg (V + 12)
  have hε0 := hθ.width_nonneg
  unfold cgamCis
  split_ifs with hc
  · rw [Bool.and_eq_true] at hc
    have hS : EndsIn θ x (Set.Icc (0 : ℝ) 1) := endsIn_unit hθ.isEncl hc.1 hc.2
    have h1 := antiEncl_w (roundsOn_cos.mono (Set.subset_univ _)) (Real.strictAntiOn_cos.antitoneOn.mono icc_zero_one_subset_cos) hθ hS
      hV0 (K := 1) (Bf := 1) (fun a _ b _ hab => by
        have := abs_cosSin_sub_le false a b
        rw [abs_sub_comm a b, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
        simpa [cosSin] using (le_abs_self _).trans this) zero_le_one fun a _ => Real.abs_cos_le_one a
    have h2 := monoEncl_w (roundsOn_sin.mono (Set.subset_univ _)) (Real.strictMonoOn_sin.monotoneOn.mono icc_zero_one_subset_sin) hθ hS
      hV0 (K := 1) (Bf := 1) (fun a _ b _ hab => by
        have := abs_cosSin_sub_le true b a
        rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
        simpa [cosSin] using (le_abs_self _).trans this) zero_le_one fun a _ => Real.abs_sin_le_one a
    exact ⟨h1.mono (by unfold trigW; linarith), h2.mono (by unfold trigW; linarith)⟩
  · exact ⟨by simpa [cosSin] using trigEncl1_width false hV hθ hε, by simpa [cosSin] using trigEncl1_width true hV hθ hε⟩

/-- **The exponential**: an absolute width of the exponent gives a relative width of the value. -/
theorem cgamExp_rc {V : ℕ} (hV : 64 ≤ V) {S : CEncl} {s : ℂ} {ε : ℝ} (hS : CW S s ε) (hε : ε ≤ 1 / 2) (hlam : expLam V ε ≤ 1 / 2)
    (hτ : trigW V ε ≤ 1) :
    ∃ E, cgamExp V S = some E ∧ RC E (Complex.exp s) (2 * trigW V ε + 2 * expLam V ε + 12 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hε0 := hS.nonneg
  have hm0 := Real.exp_pos s.re
  have heps : expOfBracketEps s.re ε V = Real.exp s.re * expLam V ε := by
    unfold expOfBracketEps expEps expLam
    ring
  obtain ⟨b, hb, hpos, hA⟩ := expEnclPos?_width hS.1 hε hV (by rw [heps]; nlinarith)
  rw [heps] at hA
  have hm : AEncl0 b (Real.exp s.re) (Real.exp s.re * expLam V ε) := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := hA
    obtain ⟨l', h', hl', hh', k0, -, -⟩ := hpos
    rw [hl, Option.some.injEq, EReal.coe_eq_coe_iff] at hl'
    subst hl'
    exact ⟨l, h, hl, hh, k0.le, k1, k2, k3⟩
  have hlam0 : 0 ≤ expLam V ε := by unfold expLam; positivity
  obtain ⟨c1, c2⟩ := cgamCis_width hV hS.2 (by linarith)
  have hτ0 := c1.width_nonneg
  refine ⟨_, by unfold cgamExp; rw [hb, Option.map_some], ?_⟩
  have key : trigW V ε * (3 / 2 * Real.exp s.re) + 2 * (Real.exp s.re * expLam V ε) + 4 * 2 * (3 / 2 * Real.exp s.re) * (1 / 2 : ℝ) ^ V
      ≤ (2 * trigW V ε + 2 * expLam V ε + 12 * (1 / 2 : ℝ) ^ V) * ‖Complex.exp s‖ := by
    rw [Complex.norm_exp]
    nlinarith [mul_nonneg hτ0 hm0.le]
  have hBb : Real.exp s.re + Real.exp s.re * expLam V ε ≤ 3 / 2 * Real.exp s.re := by nlinarith
  constructor
  · have := AEncl.mulPos (W := V) c1 hm (Ba := 2) (Bb := 3 / 2 * Real.exp s.re) (by linarith [Real.abs_cos_le_one s.im]) hBb
    rw [Complex.exp_re, mul_comm (Real.exp s.re)]
    exact this.mono key
  · have := AEncl.mulPos (W := V) c2 hm (Ba := 2) (Bb := 3 / 2 * Real.exp s.re) (by linarith [Real.abs_sin_le_one s.im]) hBb
    rw [Complex.exp_im, mul_comm (Real.exp s.re)]
    exact this.mono key

/-! ### The rising product -/

/-- **The relative width of the rising product**: each factor has the relative width `r`, and a multiplication at most triples the
width. -/
theorem cgamRising_rc {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hf : ∀ j : ℕ, RC (Encl.add V X (Encl.nat j), B) ((⟨x, bv⟩ : ℂ) + j) r) :
    ∀ δ : ℕ, 3 ^ δ * (r + 64 * (1 / 2 : ℝ) ^ V) ≤ 1 / 8 →
      ∃ R : ℝ, 0 ≤ R ∧ R ≤ (3 ^ δ - 1) * (r + 64 * (1 / 2 : ℝ) ^ V) ∧ RC (cgamRising V X B δ) (∏ j ∈ range δ, ((⟨x, bv⟩ : ℂ) + j)) R
  | 0, _ => by
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    refine ⟨0, le_rfl, by simp, ?_⟩
    rw [prod_range_zero, cgamRising]
    unfold RC
    rw [zero_mul]
    exact ⟨⟨1, 1, toVal_one', toVal_one', by simp, by simp, by simp⟩, ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩⟩
  | δ + 1, h => by
    have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
    have hu := half_pow_le_4096 hV
    have hc0 : 0 ≤ r + 64 * (1 / 2 : ℝ) ^ V := by positivity
    have h3 : (3 : ℝ) ^ (δ + 1) = 3 * 3 ^ δ := by ring
    have hprev : (3 : ℝ) ^ δ * (r + 64 * (1 / 2 : ℝ) ^ V) ≤ 1 / 8 := by
      rw [h3] at h
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) δ]
    obtain ⟨R, hR0, hR, hP⟩ := cgamRising_rc hV hr0 hr hf δ hprev
    have hR8 : R ≤ 1 / 8 := by nlinarith
    have hmul := RC.mul (by omega : V ≠ 0) (by linarith) hP (hf δ) hR0 (by linarith) hr0 (by linarith)
    rw [prod_range_succ, cgamRising]
    refine ⟨_, by positivity, ?_, hmul⟩
    rw [h3]
    have h4 : 4 * R * r ≤ R := by nlinarith
    nlinarith

/-! ### The factors and the shift -/

/-- **The relative widths of the factors** `x + j + ib` from enclosures of `x` and `b > 0` whose widths are multiples of `2^(−V)`. -/
theorem factor_rc {V : ℕ} (hV : 64 ≤ V) {X B : Encl} {x bv Cx Cb : ℝ} (hX : AEncl X x (Cx * (1 / 2 : ℝ) ^ V))
    (hB : AEncl B bv (Cb * (1 / 2 : ℝ) ^ V)) (hb : 0 < bv) (hCx : 0 ≤ Cx) (hCb : 0 ≤ Cb) (j : ℕ) :
    RC (Encl.add V X (Encl.nat j), B) ((⟨x, bv⟩ : ℂ) + j) (((5 * Cx + Cb) / bv + 4) * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  set u := (1 / 2 : ℝ) ^ V with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set z : ℂ := (⟨x, bv⟩ : ℂ) + j with hz
  have hre : z.re = x + j := by simp [hz]
  have him : z.im = bv := by simp [hz]
  have hn1 : |x + j| ≤ ‖z‖ := by rw [← hre]; exact Complex.abs_re_le_norm z
  have hn2 : bv ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [him, abs_of_pos hb] at this
    exact this
  have hq : 1 ≤ ‖z‖ / bv := by rw [le_div_iff₀ hb]; linarith
  have e : ((5 * Cx + Cb) / bv + 4) * u * ‖z‖ = (5 * Cx + Cb) * u * (‖z‖ / bv) + 4 * u * ‖z‖ := by
    field_simp
  have k1 : (5 * Cx + Cb) * u ≤ (5 * Cx + Cb) * u * (‖z‖ / bv) :=
    le_mul_of_one_le_right (by positivity) hq
  unfold RC
  rw [e]
  constructor
  · have := hX.add (w := V) (AEncl.natEncl j) (B := ‖z‖ + Cx) (by nlinarith)
    rw [hre]
    exact this.mono (by nlinarith [mul_nonneg hCb hu0, mul_nonneg hCx hu0, norm_nonneg z])
  · rw [him]
    exact hB.mono (by nlinarith [mul_nonneg hCb hu0, mul_nonneg hCx hu0, norm_nonneg z])

/-- **The shift** when the argument is below the threshold: `2^L − x < δ ≤ (2^L − x) (1 + 2 · 2^(−V)) + 1`. -/
theorem cgamShift_spec {V L : ℕ} (hV : V ≠ 0) {xf bf : AzBigExpFloat} {xl bl : ℝ} (hx : xf.toVal = some (xl : EReal))
    (hb : bf.toVal = some (bl : EReal)) (h1 : bl ≤ 2 ^ (L + 1)) (h2 : xl < 2 ^ L) :
    (2 : ℝ) ^ L - xl < (cgamShift V xf bf L : ℝ) ∧
      (cgamShift V xf bf L : ℝ) ≤ ((2 : ℝ) ^ L - xl) * (1 + 2 * (1 / 2 : ℝ) ^ V) + 1 := by
  have : NeZero V := ⟨hV⟩
  have hp : ∀ n : ℕ, (powerOf2 (AzNat.ofNat n).toAzInt).toVal = some (((2 : ℝ) ^ n : ℝ) : EReal) := fun n => by
    rw [toVal_powerOf2, show (AzNat.ofNat n).toAzInt.toInt = ((AzNat.ofNat n).toNat : ℤ) from rfl, AzNat.toNat_ofNat, zpow_natCast]
  have c1 : lt (powerOf2 (AzNat.ofNat (L + 1)).toAzInt) bf = false := by
    rw [Bool.eq_false_iff, ne_eq, lt_eq_true_iff (hp _) hb]
    exact not_lt.mpr h1
  have c2 : le (powerOf2 (AzNat.ofNat L).toAzInt) xf = false := by
    rw [Bool.eq_false_iff, ne_eq, le_eq_true_iff (hp _) hx]
    exact not_le.mpr h2
  unfold cgamShift
  rw [c1, c2, Bool.or_false, ite_eq_right (by simp)]
  obtain ⟨r, hr, r1, r2⟩ := subCeiling_abs (hp L) hx V
  have hd : 0 < (2 : ℝ) ^ L - xl := by linarith
  rw [abs_of_pos hd] at r2
  obtain ⟨t1, t2⟩ := truncToAzInt_spec hr
  set t := truncToAzInt (subPrecRound (powerOf2 (AzNat.ofNat L).toAzInt) xf V .Ceiling).1 with ht
  have ht0 : 0 ≤ t.toInt := by
    have h' := (abs_lt.mp t1).1
    have : (-1 : ℝ) < t.toInt := by linarith
    have : (-1 : ℤ) < t.toInt := by exact_mod_cast this
    omega
  have htoInt : t.toInt = if t.sign then (t.abs.toNat : ℤ) else -(t.abs.toNat : ℤ) := rfl
  have hnat : (t.abs.toNat : ℤ) = t.toInt := by
    rw [htoInt] at ht0 ⊢
    split_ifs at ht0 ⊢
    · rfl
    · omega
  have hcast : ((t.abs.toNat : ℕ) : ℝ) = (t.toInt : ℝ) := by exact_mod_cast hnat
  push_cast
  rw [hcast]
  have h3 := abs_lt.mp t1
  have hr0 : 0 ≤ r := by linarith
  have h4 : (t.toInt : ℝ) ≤ r := by
    have := t2
    rw [abs_of_nonneg hr0, abs_of_nonneg (by exact_mod_cast ht0)] at this
    exact this
  constructor
  · linarith
  · nlinarith

/-! ### Binet's function -/

/-- The relative width of the enclosure of `1/y`. -/
noncomputable def muR1 (V : ℕ) (r : ℝ) : ℝ := 38 * r + 138 * (1 / 2 : ℝ) ^ V

/-- The relative width of the enclosure of `1/y²`. -/
noncomputable def muR2 (V : ℕ) (r : ℝ) : ℝ := 5 * muR1 V r + 128 * (1 / 2 : ℝ) ^ V

/-- The bound of the width of the enclosure of Binet's function. -/
noncomputable def muSigma (V M : ℕ) (r ρb : ℝ) : ℝ :=
  (M : ℝ) * serEta' V M (muR1 V r) (muR2 V r) + 2 * ρb + 4 * ((M : ℝ) + 2 + ρb) * (1 / 2 : ℝ) ^ V

/-- The bound of the remainder when the table ends. -/
noncomputable def muRho (V M : ℕ) (r : ℝ) : ℝ :=
  (11 / 10 * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ M * (4 * (9 / 10 : ℝ) ^ (2 * M - 1) + 4 * serEta V M (muR1 V r) (muR2 V r))
    * (1 + 2 * (1 / 2 : ℝ) ^ V)

/-- The hypotheses of `cgamMu_width`. -/
structure MuHyp (V w M : ℕ) (y : CEncl) (yv : ℂ) (r ρb : ℝ) : Prop where
  hV : 64 ≤ V
  hy : RC y yv r
  hr0 : 0 ≤ r
  hr : muR1 V r ≤ 1 / 40
  hre : 20 * yv.im + 1 ≤ yv.re
  him : 0 ≤ yv.im
  hM1 : 1 ≤ M
  hM : (M : ℝ) ≤ 27 / 10 * ‖yv‖
  hU : ∀ v : ℝ, (cgamU V y).toVal = some (v : EReal) → v ≤ 11 / 10
  hT : serT V M (muR1 V r) (muR2 V r) ≤ 1 / 8
  hE : (M : ℝ) * serEta' V M (muR1 V r) (muR2 V r) ≤ 1
  hρ1 : (2 : ℝ) ^ (-((w + 16 : ℕ) : ℤ)) ≤ ρb
  hρ2 : muRho V M r ≤ ρb

/-- **The width of the enclosure of Binet's function**; the tests on `y` succeed, and `|J(y)| ≤ 21/10`. -/
theorem MuHyp.width {V w M : ℕ} {y : CEncl} {yv : ℂ} {r ρb : ℝ} (H : MuHyp V w M y yv r ρb) :
    lt zero y.1.1 = true ∧ lt zero (cNorm V y).1 = true ∧ ‖DLMF.stirlingJ yv‖ ≤ 21 / 10 ∧
      CW (cgamMu V w M y) (DLMF.stirlingJ yv) (muSigma V M r ρb) := by
  have hV := H.hV
  have hV0 : V ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu := half_pow_le_4096 hV
  have hr0 := H.hr0
  have hr1 := H.hr
  have hr1' : 38 * r + 138 * (1 / 2 : ℝ) ^ V ≤ 1 / 40 := hr1
  have hre0 : 1 ≤ yv.re := by linarith [H.hre, H.him]
  have hy0 : yv ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre0; linarith
  have hn : ‖yv‖ ≤ 2 * yv.re := by
    have := Complex.norm_le_abs_re_add_abs_im yv
    rw [abs_of_nonneg (by linarith : 0 ≤ yv.re), abs_of_nonneg H.him] at this
    linarith [H.hre]
  -- the real part
  have hyre : IsEnclPos y.1 yv.re := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := H.hy.1
    exact ⟨l, h, hl, hh, by nlinarith, k1, k2⟩
  have h2 : lt zero y.1.1 = true := by
    obtain ⟨l, h, hl, hh, k0, -, -⟩ := hyre
    exact (lt_eq_true_iff toVal_zero_real hl).mpr k0
  obtain ⟨h3, hinv⟩ := RC.inv hV0 (by linarith) H.hy hy0 hr0 (by linarith)
  have hinv' : RC (cInv V y) yv⁻¹ (muR1 V r) := hinv
  have hR10 : 0 ≤ muR1 V r := by unfold muR1; positivity
  have hinv2 : RC (cMul V (cInv V y) (cInv V y)) ((yv ^ 2)⁻¹) (muR2 V r) := by
    have := RC.mul hV0 (by linarith) hinv' hinv' hR10 (by linarith) hR10 (by linarith)
    rw [← mul_inv, ← sq] at this
    exact this.mono (by unfold muR2; nlinarith)
  have hnE := isEnclPos_of_lt' (cNorm_isEncl hV0 H.hy.isC) h3
  have hUs := cgamU_spec hV hyre hnE
  have hU : Between (cgamU V y) (secSq yv) (11 / 10) := by
    obtain ⟨v, hv, hv1⟩ := hUs
    exact ⟨v, hv, hv1, H.hU v hv⟩
  have hbU : UpperOf y.2.2 |yv.im| := by
    have := H.hy.isC.2.upperOf
    rwa [abs_of_nonneg H.him]
  have htol : (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)).toVal = some (((2 : ℝ) ^ (-((w + 16 : ℕ) : ℤ)) : ℝ) : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_neg, show (AzNat.ofNat (w + 16)).toAzInt.toInt = ((AzNat.ofNat (w + 16)).toNat : ℤ) from rfl,
      AzNat.toNat_ofNat]
  have hS : SeriesHyp V yv (cMul V (cInv V y) (cInv V y)) (cgamU V y) (cgamXi V y) y.2.2 (powerOf2 (-(AzNat.ofNat (w + 16)).toAzInt)) M
      (muR1 V r) (muR2 V r) (11 / 10) ((2 : ℝ) ^ (-((w + 16 : ℕ) : ℤ))) ρb :=
    { hV := hV, hy := hre0, hM := H.hM, hinv2 := hinv2, hr2 := ⟨by unfold muR2; positivity, by unfold muR2; linarith⟩, hr1 := hR10,
      hU := hU, hx := cgamXi_spec hV hyre, hb := hbU, htol := htol, hT := H.hT, hE := H.hE, hρ1 := H.hρ1, hρ2 := H.hρ2 }
  obtain ⟨hc0, -, -, -, -⟩ := hS.facts
  refine ⟨h2, h3, ?_, ?_⟩
  · have hJ := CGamma.stirlingJ_eq_sum_add (le_refl 1) yv
    have hys := CGamma.mem_slitPlane_of_re_pos (by linarith : 0 < yv.re)
    have hR : ‖DLMF.stirlingSeriesRem 1 yv‖ ≤ secSq yv ^ 1 * (stirlingCoeffT 1 / ‖yv‖ ^ (2 * 1 - 1)) :=
      CGamma.norm_stirlingSeriesRem_le (le_refl 1) hys
    have hterm := hS.term_le_one (le_refl 1) H.hM1
    obtain ⟨v, hv, hv1, hv2⟩ := hU
    have hs0 : 0 ≤ secSq yv := by
      have := CGamma.one_le_secSq (by linarith : 0 < yv.re)
      unfold secSq
      linarith
    have hR' : ‖DLMF.stirlingSeriesRem 1 yv‖ ≤ 11 / 10 := by
      refine hR.trans ?_
      rw [pow_one]
      have h0 : 0 ≤ stirlingCoeffT 1 / ‖yv‖ ^ (2 * 1 - 1) := by
        have := stirlingCoeffT_pos (le_refl 1)
        positivity
      nlinarith
    rw [hJ, show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty, zero_add]
    linarith
  · unfold cgamMu muSigma
    refine hS.series_width (M - 1) 1 _ _ _ _ (muR1 V r) 0 le_rfl (by have := H.hM1; omega) (by simpa using hinv') hR10 ?_ ?_ (by simp) ?_ ?_
    · rw [pow_one]; linarith
    · rw [show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty]
      exact ⟨⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩,
        ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩⟩
    · obtain ⟨v, hv, hv1, hv2⟩ := hU
      exact ⟨v, hv, by rw [pow_one]; exact hv1, by rw [pow_one]; nlinarith⟩
    · simpa using cgamXi_spec hV hyre

/-! ### The core at one precision -/

/-- **The core at one working precision**: the tests succeed, and `E` and `P` have small relative widths. -/
theorem cgamCore_at {V w : ℕ} {X B : Encl} {x bv K ρb εS εe : ℝ} {S : CEncl} (hX : IsEncl X x) (hxl : lt zero X.1 = true)
    (hf : ∀ j : ℕ, RC (cgamY V X B j) ((⟨x, bv⟩ : ℂ) + j) (K * (1 / 2 : ℝ) ^ V))
    (Hμ : MuHyp V w (cgamTermCount w X B) (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))
      ((⟨x, bv⟩ : ℂ) + (cgamShift V X.1 B.1 (lnGammaShiftExp w) : ℕ)) (K * (1 / 2 : ℝ) ^ V) ρb)
    (hS : cgamMain V (cgamY V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))) = some S)
    (hSw : CW S (CGamma.stirlingMain ((⟨x, bv⟩ : ℂ) + (cgamShift V X.1 B.1 (lnGammaShiftExp w) : ℕ))) εS)
    (hεe : εS + muSigma V (cgamTermCount w X B) (K * (1 / 2 : ℝ) ^ V) ρb
      + 4 * (‖CGamma.stirlingMain ((⟨x, bv⟩ : ℂ) + (cgamShift V X.1 B.1 (lnGammaShiftExp w) : ℕ))‖ + 21 / 10 + εS
        + muSigma V (cgamTermCount w X B) (K * (1 / 2 : ℝ) ^ V) ρb) * (1 / 2 : ℝ) ^ V ≤ εe)
    (h1 : εe ≤ 1 / 2) (h2 : expLam V εe ≤ 1 / 2) (h3 : trigW V εe ≤ 1) (hK : K * (1 / 2 : ℝ) ^ V ≤ 1 / 4)
    (hP : 3 ^ cgamShift V X.1 B.1 (lnGammaShiftExp w) * (K * (1 / 2 : ℝ) ^ V + 64 * (1 / 2 : ℝ) ^ V) ≤ 1 / 8) :
    ∃ (E : CEncl) (R : ℝ), cgamCore V w X B = some (E, cgamRising V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w))) ∧
      RC E (Complex.Gamma ⟨x, bv⟩ * ∏ j ∈ range (cgamShift V X.1 B.1 (lnGammaShiftExp w)), ((⟨x, bv⟩ : ℂ) + j))
        (2 * trigW V εe + 2 * expLam V εe + 12 * (1 / 2 : ℝ) ^ V) ∧
      0 ≤ R ∧ R ≤ (3 ^ cgamShift V X.1 B.1 (lnGammaShiftExp w) - 1) * (K * (1 / 2 : ℝ) ^ V + 64 * (1 / 2 : ℝ) ^ V) ∧
      RC (cgamRising V X B (cgamShift V X.1 B.1 (lnGammaShiftExp w)))
        (∏ j ∈ range (cgamShift V X.1 B.1 (lnGammaShiftExp w)), ((⟨x, bv⟩ : ℂ) + j)) R := by
  have hV := Hμ.hV
  have hV0 : V ≠ 0 := by omega
  set δ := cgamShift V X.1 B.1 (lnGammaShiftExp w) with hδ
  have hx : 0 < x := pos_of_isEnclPos (isEnclPos_of_lt' hX hxl)
  obtain ⟨t2, t3, hJ, hμ⟩ := Hμ.width
  obtain ⟨R, hR0, hR, hRC⟩ := cgamRising_rc hV Hμ.hr0 hK (fun j => hf j) δ hP
  have htri := norm_add_le (CGamma.stirlingMain ((⟨x, bv⟩ : ℂ) + (δ : ℕ))) (DLMF.stirlingJ ((⟨x, bv⟩ : ℂ) + (δ : ℕ)))
  have hadd := CW.add hV0 hSw hμ (B := ‖CGamma.stirlingMain ((⟨x, bv⟩ : ℂ) + (δ : ℕ))‖ + 21 / 10 + εS
    + muSigma V (cgamTermCount w X B) (K * (1 / 2 : ℝ) ^ V) ρb) (by linarith)
  obtain ⟨E, hE, hrc⟩ := cgamExp_rc hV (hadd.mono hεe) h1 h2 h3
  refine ⟨E, R, ?_, ?_, hR0, hR, hRC⟩
  · unfold cgamCore
    dsimp only
    rw [← hδ, ite_eq_left (by rw [hxl, t2, t3]; rfl), hS]
    dsimp only
    rw [hE, Option.map_some]
  · rw [CGamma.gamma_mul_prod_eq_exp (by simpa using hx) δ]
    exact hrc

end Azurite.AzBigExpFloat
