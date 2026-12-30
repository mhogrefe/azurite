/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaBracket

@[expose] public section

/-!
# The enclosure of the complex digamma function: the width of the series

The series of `ν(y) = ψ(y) − Log y + 1/(2y)` is that of Binet's function with the coefficients `c_k = (2k − 1) a_k` and one more
power of `1/y`, so its enclosure has a small width under the hypotheses of the series of `Γ` (`SeriesHyp`, `MuHyp` of
`GammaWidth.lean`): a term `c_k/|y|^(2k)` is at most `6 (9/10)^(2k−1)` when the table has at most `2.7 |y|` terms, and the bound of the
remainder, with one more factor `U`, is at most `7` times that of Binet's function.

* `psiSeries_width`: the width of `cpsiSeries`;
* `MuHyp.psiNu_width`: `cpsiNu` has the width `7 muSigma`.
-/

namespace Azurite.AzBigExpFloat

open Finset
open Complex (I)

/-- The coefficient `c_k` with a relative width. -/
theorem cpsiCoeff_lencl {V : ℕ} (hV : 64 ≤ V) {M k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    LEncl (cpsiCoeff V (AzNat.tangentNumbers M) k) (psiCoeffT k) (6 * (1 / 2 : ℝ) ^ V) := by
  have : NeZero V := ⟨by omega⟩
  have hu : (1 / 2 : ℝ) ^ V ≤ 1 / 8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ V)).trans (by norm_num)
  have hT := AzNat.toNat_tangentNumbers hk hkM
  have hTr : ((((AzNat.tangentNumbers M).getD (k - 1) 0).toNat : ℕ) : ℝ) = (BZ.tangentNumber k : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (BZ.tangentNumber k : ℝ) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact_mod_cast BZ.tangentNumber_pos j
  have hle : 2 ^ (2 * k) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : (((((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k))).toNat : ℕ) : ℝ) = (4 : ℝ) ^ (2 * k) - 2 ^ (2 * k) := by
    rw [AzNat.toNat_sub, AzNat.toNat_hShiftLeft, AzNat.toNat_hShiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, AzNat.toNat_one,
      one_mul, one_mul]
    push_cast [Nat.cast_sub hle]
    rw [show (4 : ℝ) ^ (2 * k) = 2 ^ (4 * k) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf]
  have hDpos := four_pow_sub_two_pow_pos hk
  have hnum : LEncl (Encl.exact (ofAzNat ((AzNat.tangentNumbers M).getD (k - 1) 0))) (BZ.tangentNumber k : ℝ) 0 := by
    rw [← hTr]
    exact LEncl.exact (toVal_ofAzNat _) (by rw [hTr]; exact hTpos)
  have hden : LEncl (Encl.exact (ofAzNat (((1 : AzNat) <<< (4 * k)) - ((1 : AzNat) <<< (2 * k)))))
      ((4 : ℝ) ^ (2 * k) - 2 ^ (2 * k)) 0 := by
    rw [← hD]
    exact LEncl.exact (toVal_ofAzNat _) (by rw [hD]; exact hDpos)
  have := hnum.div (w := V) hu hden
  rw [zero_add, zero_add] at this
  exact this

section SeriesWidth

variable {V : ℕ} {y : ℂ} {inv2 : CEncl} {U xi2 bhi tol : AzBigExpFloat} {M : ℕ} {r₁ r₂ Ub tolv ρb : ℝ}

/-- The terms of the table are at most `6 (9/10)^(2k−1)`. -/
theorem SeriesHyp.psiTerm_le (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    psiCoeffT k / ‖y‖ ^ (2 * k) ≤ 6 * (9 / 10 : ℝ) ^ (2 * k - 1) := by
  have hn1 := H.norm_pos
  have hn0 : 0 < ‖y‖ := by linarith
  have h := H.term_le hk hkM
  have ha := stirlingCoeffT_pos hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have hM := H.hM
  have e : psiCoeffT k / ‖y‖ ^ (2 * k) = (2 * (k : ℝ) - 1) / ‖y‖ * (stirlingCoeffT k / ‖y‖ ^ (2 * k - 1)) := by
    have hp : ‖y‖ ^ (2 * k) = ‖y‖ ^ (2 * k - 1) * ‖y‖ := by
      rw [← pow_succ]
      congr 1
      omega
    rw [psiCoeffT_eq hk, hp]
    field_simp
  have h2 : (2 * (k : ℝ) - 1) / ‖y‖ ≤ 6 := by
    rw [div_le_iff₀ hn0]
    linarith
  rw [e]
  have h0 : 0 ≤ stirlingCoeffT k / ‖y‖ ^ (2 * k - 1) := by positivity
  have h3 : (0 : ℝ) ≤ (2 * (k : ℝ) - 1) / ‖y‖ := div_nonneg (by linarith) hn0.le
  calc (2 * (k : ℝ) - 1) / ‖y‖ * (stirlingCoeffT k / ‖y‖ ^ (2 * k - 1))
      ≤ 6 * (stirlingCoeffT k / ‖y‖ ^ (2 * k - 1)) := mul_le_mul_of_nonneg_right h2 h0
    _ ≤ 6 * (9 / 10 : ℝ) ^ (2 * k - 1) := mul_le_mul_of_nonneg_left h (by norm_num)

theorem SeriesHyp.psiTerm_le_six (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    psiCoeffT k / ‖y‖ ^ (2 * k) ≤ 6 :=
  (H.psiTerm_le hk hkM).trans (by
    have : (9 / 10 : ℝ) ^ (2 * k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith)

/-- The partial sums are at most six times the number of their terms. -/
theorem SeriesHyp.norm_psiSum_le (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hkM : k ≤ M) :
    ‖∑ i ∈ range k, CGamma.psiTermC i y‖ ≤ 6 * k := by
  calc ‖∑ i ∈ range k, CGamma.psiTermC i y‖ ≤ ∑ i ∈ range k, ‖CGamma.psiTermC i y‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ _i ∈ range k, (6 : ℝ) := sum_le_sum fun i hi => by
        rw [CGamma.norm_psiTermC, show 2 * i + 2 = 2 * (i + 1) by ring]
        exact H.psiTerm_le_six (by omega) (by have := mem_range.mp hi; omega)
    _ = 6 * k := by simp [mul_comm]

/-- **The width of a term**: `6η`, and the term is `c_k y^(−2k)`. -/
theorem SeriesHyp.psiTerm_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {p : CEncl} {R : ℝ} (hp : RC p ((y ^ (2 * k))⁻¹) R) (hR0 : 0 ≤ R) (hR : R ≤ serT V M r₁ r₂) :
    CW (cpsiTerm V (AzNat.tangentNumbers M) k p) ((psiCoeffT k : ℂ) * (y ^ (2 * k))⁻¹) (6 * serEta V M r₁ r₂) := by
  have : NeZero V := ⟨by have := H.hV; omega⟩
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu := half_pow_le_4096 H.hV
  set u := (1 / 2 : ℝ) ^ V with hudef
  have ha := psiCoeffT_pos hk
  set a := psiCoeffT k with hadef
  set w := (y ^ (2 * k))⁻¹ with hw
  have hwn : ‖w‖ = 1 / ‖y‖ ^ (2 * k) := by rw [hw, norm_inv, norm_pow, one_div]
  have ht : a * ‖w‖ ≤ 6 := by
    rw [hwn, mul_one_div]; exact H.psiTerm_le_six hk hkM
  have hwn0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hc := (cpsiCoeff_lencl H.hV hk hkM).toA (by positivity) (by rw [← hudef]; linarith)
  rw [← hudef] at hc
  have hR8 : R ≤ 1 / 8 := hR.trans H.hT
  have key : R * ‖w‖ * (a * (1 + 12 * u)) + (1 + R) * ‖w‖ * (2 * a * (6 * u)) + 4 * ((1 + R) * ‖w‖) * (a * (1 + 12 * u)) * u
      ≤ 6 * serEta V M r₁ r₂ := by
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
      _ ≤ 6 * (2 * R + 40 * u) := mul_le_mul_of_nonneg_right ht h2
      _ ≤ 6 * serEta V M r₁ r₂ := by unfold serEta; rw [← hudef]; linarith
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
theorem SeriesHyp.psiClose_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {p acc : CEncl} {uu : AzBigExpFloat} {R e : ℝ} (hp : RC p ((y ^ (2 * k))⁻¹) R)
    (hacc : CW acc (∑ i ∈ range (k - 1), CGamma.psiTermC i y) e) (he : e ≤ ((k - 1 : ℕ) : ℝ) * (6 * serEta' V M r₁ r₂))
    (hu : UpperOf uu (secSq y ^ (k + 1)))
    (hv : ∀ v : ℝ, (mulUp V uu (radE V (cpsiTerm V (AzNat.tangentNumbers M) k p))).toVal = some (v : EReal) → v ≤ 7 * ρb) :
    CW (cpsiClose V (AzNat.tangentNumbers M) k p acc uu) (CGamma.psiNuC y)
      (6 * ((M : ℝ) * serEta' V M r₁ r₂) + 2 * (7 * ρb) + 4 * (6 * (M : ℝ) + 6 + 7 * ρb) * (1 / 2 : ℝ) ^ V) := by
  have hV0 : V ≠ 0 := by have := H.hV; omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hy0 : 0 < y.re := by linarith [H.hy]
  obtain ⟨hc0, hT0, hη0, hηη', hη1⟩ := H.facts
  have hη'0 : 0 ≤ serEta' V M r₁ r₂ := hη0.trans hηη'
  have hys := CGamma.mem_slitPlane_of_re_pos hy0
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hys)
  have hU1 : 1 ≤ secSq y := CGamma.one_le_secSq hy0
  have hc := psiCoeffT_pos hk
  have hτ := cpsiTerm_spec H.hV hk hkM hp.isC
  have hτn : ‖(psiCoeffT k : ℂ) * (y ^ (2 * k))⁻¹‖ = psiCoeffT k / ‖y‖ ^ (2 * k) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_eq_mul_inv]
  have hRn : ‖DLMF.psiRem k y‖ ≤ secSq y ^ (k + 1) * (psiCoeffT k / ‖y‖ ^ (2 * k)) := CGamma.norm_psiRem_le hk hy0
  obtain ⟨r, hr, hr1⟩ := radE_spec H.hV hτ
  rw [hτn] at hr1
  obtain ⟨v, hvv, hv1⟩ := hu.mul hV0 ⟨r, hr, hr1⟩ (by positivity) (by positivity)
  have hvρ := hv v hvv
  have h1 : ‖DLMF.psiRem k y‖ ≤ v := hRn.trans hv1
  have hN := CGamma.psiNuC_eq_sum_add hk y
  have hS : ‖∑ i ∈ range (k - 1), CGamma.psiTermC i y‖ ≤ 6 * M :=
    (H.norm_psiSum_le (k := k - 1) (by omega)).trans (by
      have : (((k - 1 : ℕ) : ℝ)) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
      linarith)
  have hkM' : (((k - 1 : ℕ) : ℝ)) ≤ M := by exact_mod_cast (by omega : k - 1 ≤ M)
  have heM : e ≤ 6 * ((M : ℝ) * serEta' V M r₁ r₂) := by
    have := mul_le_mul_of_nonneg_right hkM' (by linarith : (0 : ℝ) ≤ 6 * serEta' V M r₁ r₂)
    linarith
  have he6 : e ≤ 6 := by linarith [H.hE]
  have hv0 : 0 ≤ v := (norm_nonneg _).trans h1
  unfold cpsiClose
  constructor
  · have := AEncl.widen hV0 hacc.1 hvv (z := (CGamma.psiNuC y).re) (B := 6 * (M : ℝ) + 6 + 7 * ρb)
      (by rw [hN, ← Complex.sub_re, add_sub_cancel_left]; exact (Complex.abs_re_le_norm _).trans h1)
      (by linarith [(Complex.abs_re_le_norm _).trans hS])
    exact this.mono (by nlinarith)
  · have := AEncl.widen hV0 hacc.2 hvv (z := (CGamma.psiNuC y).im) (B := 6 * (M : ℝ) + 6 + 7 * ρb)
      (by rw [hN, ← Complex.sub_im, add_sub_cancel_left]; exact (Complex.abs_im_le_norm _).trans h1)
      (by linarith [(Complex.abs_im_le_norm _).trans hS])
    exact this.mono (by nlinarith)

/-- The bound of the remainder when the table ends. -/
theorem SeriesHyp.psiLast_val (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) (hUb : Ub ≤ 11 / 10) (hM : 1 ≤ M)
    {p : CEncl} {uu : AzBigExpFloat} {R : ℝ} (hp : RC p ((y ^ (2 * M))⁻¹) R) (hR0 : 0 ≤ R) (hR : R ≤ serT V M r₁ r₂)
    (hu : Between uu (secSq y ^ (M + 1)) ((Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ (M + 1))) (v : ℝ)
    (hv : (mulUp V uu (radE V (cpsiTerm V (AzNat.tangentNumbers M) M p))).toVal = some (v : EReal)) : v ≤ 7 * ρb := by
  have hV0 : V ≠ 0 := by have := H.hV; omega
  have hy0 : 0 < y.re := by linarith [H.hy]
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu8 := half_pow_le_4096 H.hV
  have hU1 : 1 ≤ secSq y := CGamma.one_le_secSq hy0
  have hUb1 : 1 ≤ Ub := by
    obtain ⟨t, -, t1, t2⟩ := H.hU
    linarith
  have hτ := H.psiTerm_width hM le_rfl hp hR0 hR
  obtain ⟨hc0, hT0, hη0, hηη', hη1⟩ := H.facts
  have ha := psiCoeffT_pos hM
  have hτn : ‖(psiCoeffT M : ℂ) * (y ^ (2 * M))⁻¹‖ = psiCoeffT M / ‖y‖ ^ (2 * M) := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv]
  have hτle := H.psiTerm_le hM le_rfl
  obtain ⟨r, hr, r1, r2⟩ := radE_le H.hV
    (by obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hτ.1; exact ⟨l, h, hl, hh, h1, h2, h3⟩)
    (by obtain ⟨l, h, hl, hh, h1, h2, h3⟩ := hτ.2; exact ⟨l, h, hl, hh, h1, h2, h3⟩)
  rw [hτn] at r1 r2
  have hrad : Between (radE V (cpsiTerm V (AzNat.tangentNumbers M) M p)) (psiCoeffT M / ‖y‖ ^ (2 * M))
      (6 * (4 * (9 / 10 : ℝ) ^ (2 * M - 1) + 4 * serEta V M r₁ r₂)) := ⟨r, hr, r1, by linarith⟩
  obtain ⟨v₀, hv₀, -, h2⟩ := Between.mul hV0 hu hrad (by positivity) (by have := H.norm_pos; positivity)
  rw [hv₀, Option.some.injEq, EReal.coe_eq_coe_iff] at hv
  rw [← hv]
  refine h2.trans ?_
  have hρ2 := H.hρ2
  set q := Ub * (1 + 2 * (1 / 2 : ℝ) ^ V) with hq
  set t := 4 * (9 / 10 : ℝ) ^ (2 * M - 1) + 4 * serEta V M r₁ r₂ with ht
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 7 / 6 := by
    rw [hq]
    nlinarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hA0 : 0 ≤ q ^ M * t * (1 + 2 * (1 / 2 : ℝ) ^ V) := by positivity
  calc q ^ (M + 1) * (6 * t) * (1 + 2 * (1 / 2 : ℝ) ^ V)
      = 6 * q * (q ^ M * t * (1 + 2 * (1 / 2 : ℝ) ^ V)) := by rw [pow_succ]; ring
    _ ≤ 6 * (7 / 6) * (q ^ M * t * (1 + 2 * (1 / 2 : ℝ) ^ V)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 (by norm_num)) hA0
    _ ≤ 7 * ρb := by nlinarith

/-- **The width of the series of `ν`**: that of the sum of the terms, twice the bound of the remainder, and the rounding. -/
theorem SeriesHyp.psiSeries_width (H : SeriesHyp V y inv2 U xi2 bhi tol M r₁ r₂ Ub tolv ρb) (hUb : Ub ≤ 11 / 10) :
    ∀ (fuel k : ℕ) (p acc : CEncl) (uu : AzBigExpFloat) (R e : ℝ), 1 ≤ k → k + fuel = M → RC p ((y ^ (2 * k))⁻¹) R → 0 ≤ R →
      R + serC V r₂ / 2 ≤ 3 ^ k * (r₁ + serC V r₂) → CW acc (∑ i ∈ range (k - 1), CGamma.psiTermC i y) e →
      e ≤ ((k - 1 : ℕ) : ℝ) * (6 * serEta' V M r₁ r₂) →
      Between uu (secSq y ^ (k + 1)) ((Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) ^ (k + 1)) →
      CW (cpsiSeries V (AzNat.tangentNumbers M) inv2 U tol fuel k p acc uu) (CGamma.psiNuC y)
        (6 * ((M : ℝ) * serEta' V M r₁ r₂) + 2 * (7 * ρb) + 4 * (6 * (M : ℝ) + 6 + 7 * ρb) * (1 / 2 : ℝ) ^ V)
  | 0, k, p, acc, uu, R, e, hk, hkM, hp, hR0, hR, hacc, he, hu => by
    obtain rfl : k = M := by omega
    obtain ⟨hc0, -, -, -, -⟩ := H.facts
    have hRT : R ≤ serT V k r₁ r₂ := by unfold serT; linarith
    rw [cpsiSeries]
    exact H.psiClose_width hk le_rfl hp hacc he hu.upperOf (H.psiLast_val hUb hk hp hR0 hRT hu)
  | fuel + 1, k, p, acc, uu, R, e, hk, hkM, hp, hR0, hR, hacc, he, hu => by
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
    have hρb0 : 0 ≤ ρb := by
      have := H.hρ2
      have hUb0 : 0 ≤ Ub := by
        obtain ⟨t, -, t1, t2⟩ := H.hU
        have := CGamma.one_le_secSq (by linarith [H.hy] : 0 < y.re)
        unfold secSq at t1
        linarith
      exact le_trans (by positivity) this
    rw [cpsiSeries]
    by_cases hc : le (mulUp V uu (radE V (cpsiTerm V (AzNat.tangentNumbers M) k p))) tol = true
    · rw [ite_eq_left hc]
      exact H.psiClose_width hk hkM' hp hacc he hu.upperOf fun v hv =>
        (((le_eq_true_iff hv H.htol).mp hc).trans H.hρ1).trans (by linarith)
    · rw [ite_eq_right hc]
      have hy0 : 0 < y.re := by linarith [H.hy]
      have hU0 : 0 ≤ secSq y := by
        have := CGamma.one_le_secSq hy0
        unfold secSq
        linarith
      have hτ := H.psiTerm_width hk hkM' hp hR0 hRT
      rw [psiCoeff_mul_inv_eq hk] at hτ
      have hS := H.norm_psiSum_le (k := k - 1 + 1) (by omega)
      rw [sum_range_succ] at hS
      have hSM : (((k - 1 + 1 : ℕ) : ℝ)) ≤ M := by exact_mod_cast (by omega : k - 1 + 1 ≤ M)
      have hη'0 : 0 ≤ serEta' V M r₁ r₂ := hη0.trans hηη'
      have hkη : ((k - 1 : ℕ) : ℝ) * (6 * serEta' V M r₁ r₂) ≤ 6 * ((M : ℝ) * serEta' V M r₁ r₂) := by
        have := mul_le_mul_of_nonneg_right (show ((k - 1 : ℕ) : ℝ) ≤ M by exact_mod_cast (by omega : k - 1 ≤ M))
          (by linarith : (0 : ℝ) ≤ 6 * serEta' V M r₁ r₂)
        linarith
      have he6 : e ≤ 6 := by linarith [H.hE]
      have hacc' : CW (if k % 2 = 1 then cSub V acc (cpsiTerm V (AzNat.tangentNumbers M) k p)
          else cAdd V acc (cpsiTerm V (AzNat.tangentNumbers M) k p)) (∑ i ∈ range (k + 1 - 1), CGamma.psiTermC i y)
          (e + 6 * serEta' V M r₁ r₂) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, sum_range_succ]
        by_cases hodd : k % 2 = 1
        · rw [ite_eq_left hodd]
          have e1 : (((-1 : ℝ) ^ k : ℝ) : ℂ) = -1 := by
            have : Odd k := by rw [Nat.odd_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e1, neg_one_mul] at hτ
          have := CW.sub hV0 hacc hτ (B := 6 * (M : ℝ) + 12) (by rw [sub_neg_eq_add]; linarith)
          rw [sub_neg_eq_add] at this
          exact this.mono (by unfold serEta'; nlinarith)
        · rw [ite_eq_right hodd]
          have e1 : (((-1 : ℝ) ^ k : ℝ) : ℂ) = 1 := by
            have : Even k := by rw [Nat.even_iff]; omega
            rw [this.neg_one_pow]; simp
          rw [e1, one_mul] at hτ
          have := CW.add hV0 hacc hτ (B := 6 * (M : ℝ) + 12) (by linarith)
          exact this.mono (by unfold serEta'; nlinarith)
      have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega]; push_cast; ring
      have hp' := RC.mul hV0 (by linarith) hp H.hinv2 hR0 (by linarith) H.hr2.1 (by linarith [H.hr2.2])
      rw [← mul_inv, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring] at hp'
      have hRr : 4 * R * r₂ ≤ R := by nlinarith [H.hr2.2, H.hr2.1]
      refine H.psiSeries_width hUb fuel (k + 1) _ _ _ _ _ (by omega) (by omega) hp' (by nlinarith [H.hr2.1]) ?_ hacc'
        (by rw [hcast]; linarith) ?_
      · have e2 : (3 : ℝ) ^ (k + 1) * (r₁ + serC V r₂) = 3 * (3 ^ k * (r₁ + serC V r₂)) := by ring
        rw [e2]
        unfold serC at hR ⊢
        linarith
      · obtain ⟨v, hv, h1, h2⟩ := Between.mul hV0 hu H.hU (by positivity) hU0
        exact ⟨v, hv, by rw [pow_succ]; exact h1, by rw [pow_succ (Ub * (1 + 2 * (1 / 2 : ℝ) ^ V)) (k + 1)]; linarith⟩

end SeriesWidth

/-- **The width of the enclosure of `ν`** under the hypotheses of that of Binet's function. -/
theorem MuHyp.psiNu_width {V w M : ℕ} {y : CEncl} {yv : ℂ} {r ρb : ℝ} (H : MuHyp V w M y yv r ρb) :
    CW (cpsiNu V w M y) (CGamma.psiNuC yv) (7 * muSigma V M r ρb) := by
  have hV := H.hV
  have hV0 : V ≠ 0 := by omega
  have hu0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ V := by positivity
  have hu := half_pow_le_4096 hV
  have hr0 := H.hr0
  have hr1 := H.hr
  have hr1' : 38 * r + 138 * (1 / 2 : ℝ) ^ V ≤ 1 / 40 := hr1
  have hre0 : 1 ≤ yv.re := by linarith [H.hre, H.him]
  have hy0 : yv ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre0; linarith
  have hyre : IsEnclPos y.1 yv.re := by
    obtain ⟨l, h, hl, hh, k1, k2, k3⟩ := H.hy.1
    have hn : ‖yv‖ ≤ 2 * yv.re := by
      have := Complex.norm_le_abs_re_add_abs_im yv
      rw [abs_of_nonneg (by linarith : 0 ≤ yv.re), abs_of_nonneg H.him] at this
      linarith [H.hre]
    exact ⟨l, h, hl, hh, by nlinarith, k1, k2⟩
  obtain ⟨h3, hinv⟩ := RC.inv hV0 (by linarith) H.hy hy0 hr0 (by linarith)
  have hinv' : RC (cInv V y) yv⁻¹ (muR1 V r) := hinv
  have hR10 : 0 ≤ muR1 V r := by unfold muR1; positivity
  have hinv2 : RC (cMul V (cInv V y) (cInv V y)) ((yv ^ 2)⁻¹) (muR2 V r) := by
    have := RC.mul hV0 (by linarith) hinv' hinv' hR10 (by linarith) hR10 (by linarith)
    rw [← mul_inv, ← sq] at this
    exact this.mono (by unfold muR2; nlinarith)
  have hR20 : 0 ≤ muR2 V r := by unfold muR2; positivity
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
    { hV := hV, hy := hre0, hM := H.hM, hinv2 := hinv2, hr2 := ⟨hR20, by unfold muR2; linarith⟩, hr1 := hR10,
      hU := hU, hx := cgamXi_spec hV hyre, hb := hbU, htol := htol, hT := H.hT, hE := H.hE, hρ1 := H.hρ1, hρ2 := H.hρ2 }
  obtain ⟨hc0, -, hη0, hηη', -⟩ := hS.facts
  have hU0 : 0 ≤ secSq yv := by
    have := CGamma.one_le_secSq (by linarith : 0 < yv.re)
    unfold secSq
    linarith
  have hρb0 : 0 ≤ ρb := le_trans (by positivity) H.hρ1
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have key := hS.psiSeries_width le_rfl (M - 1) 1 (cMul V (cInv V y) (cInv V y)) (ptEncl zero, ptEncl zero)
    (mulUp V (cgamU V y) (cgamU V y)) (muR2 V r) 0 le_rfl (by have := H.hM1; omega) (by simpa using hinv2) hR20
    (by rw [pow_one]; unfold serC; linarith)
    (by
      rw [show (1 : ℕ) - 1 = 0 from rfl, range_zero, sum_empty]
      exact ⟨⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩,
        ⟨0, 0, toVal_zero_real, toVal_zero_real, by simp, by simp, by simp⟩⟩)
    (by simp)
    (by
      obtain ⟨v, hv, h1, h2⟩ := Between.mul hV0 hU hU hU0 hU0
      refine ⟨v, hv, by rw [show 1 + 1 = 2 from rfl, sq]; exact h1, ?_⟩
      rw [show 1 + 1 = 2 from rfl]
      nlinarith)
  unfold cpsiNu
  refine key.mono ?_
  unfold muSigma
  have hη'0 : 0 ≤ serEta' V M (muR1 V r) (muR2 V r) := hη0.trans hηη'
  nlinarith [mul_nonneg hM0 hη'0, mul_nonneg hM0 hu0, mul_nonneg hρb0 hu0]

end Azurite.AzBigExpFloat
