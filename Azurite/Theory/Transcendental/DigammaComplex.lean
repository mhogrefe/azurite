/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.LogGammaComplex
public import Azurite.Theory.Transcendental.DigammaStirling
public import Azurite.Theory.Transcendental.PolygammaStirling

@[expose] public section

/-!
# The digamma function at a complex argument

The facts behind the enclosure of `ψ(a + ib)` (`AzComplexBigExpFloat/DigammaBracket.lean`).

* **The asymptotic series** (DLMF 5.11.2) with the positive coefficients `c_k = |B_{2k}|/(2k)` (`psiCoeffT`):
  `ν(y) = ψ(y) − Log y + 1/(2y) = ∑_{i<n−1} (−1)^(i+1) c_{i+1}/y^(2i+2) + R_n(y)` (`psiNuC_eq_sum_add`) and, for `Re y > 0`,
  `|R_n(y)| ≤ U^(n+1) c_n/|y|^(2n)` with `U = 2|y|/(|y| + Re y)` (`norm_psiRem_le`, from DLMF §5.11(ii)).
* **The shift** (`digamma_add_nat`): `ψ(u + δ) = ψ(u) + ∑_{j<δ} 1/(u + j)` in the right half plane.
* **The reflection formula in parts** (`digamma_reflect_parts`): for `a = k + d` and `b > 0`,
  `Re ψ(a + ib) = Re ψ(1 − a + ib) − π sin(πd) cos(πd)/(sin²(πd) + sinh²(πb))`,
  `Im ψ(a + ib) = −Im ψ(1 − a + ib) + π sinh(πb) cosh(πb)/(sin²(πd) + sinh²(πb))`:
  `cot(π(d + ib)) = (sin(πd) cos(πd) − i sinh(πb) cosh(πb))/(sin²(πd) + sinh²(πb))`, with no cancellation.
* **Next to the real axis** (`digamma_near_axis`): if every `|k + a|`, `k = 0, 1, …`, is at least `D > 0`, then
  `b ψ′(a) (1 − b²/D²) ≤ Im ψ(a + ib) ≤ b ψ′(a)` and `|Re ψ(a + ib) − ψ(a)| ≤ b² ψ′(a)/D`, from the series
  `ψ(z) = −γ + ∑ (1/(k + 1) − 1/(k + z))`.
-/

namespace Azurite.CGamma

open Complex Finset
open scoped Real

/-! ### The asymptotic series -/

/-- The term of index `i + 1` of the series of `ψ` at a complex argument, `(−1)^(i+1) c_{i+1}/y^(2i+2)`. -/
noncomputable def psiTermC (i : ℕ) (y : ℂ) : ℂ := (((-1 : ℝ) ^ (i + 1) * psiCoeffT (i + 1) : ℝ) : ℂ) / y ^ (2 * i + 2)

/-- The first neglected term in terms of the positive coefficients. -/
theorem psiFirst_eq_term {n : ℕ} (hn : 1 ≤ n) (y : ℂ) : DLMF.psiFirst n y = psiTermC (n - 1) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb := bernoulli_div_eq_psiCoeffT (k := m + 1) (by omega)
  have hb' : (bernoulli (2 * (m + 1)) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))
      = (((-1 : ℝ) ^ (m + 1 + 1) * psiCoeffT (m + 1) : ℝ) : ℂ) := by
    rw [← hb]; push_cast; ring
  rw [DLMF.psiFirst_eq (by omega), psiTermC, show m + 1 - 1 = m by omega, show 2 * (m + 1) = 2 * m + 2 by ring,
    show (-1 : ℝ) ^ (m + 1) = -(-1) ^ (m + 1 + 1) by rw [pow_succ (-1 : ℝ) (m + 1)]; ring]
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hb'
  push_cast at hb' ⊢
  rw [neg_mul, neg_div, ← hb', neg_div, div_div]

/-- `ν(y) = ψ(y) − Log y + 1/(2y)`. -/
noncomputable def psiNuC (y : ℂ) : ℂ := Complex.digamma y - Complex.log y + 1 / (2 * y)

/-- **The series of `ψ` with its remainder**, for every `n ≥ 1`. -/
theorem psiNuC_eq_sum_add {n : ℕ} (hn : 1 ≤ n) (y : ℂ) :
    psiNuC y = ∑ i ∈ range (n - 1), psiTermC i y + DLMF.psiRem n y := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [DLMF.psiRem, show 2 * 1 = 1 + 1 by norm_num, sum_range_succ, sum_range_one, DLMF.psiCoeff, DLMF.psiCoeff]
    simp only [↓reduceIte, one_ne_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.cast_one, zpow_neg, zpow_one,
      Nat.sub_self, range_zero, sum_empty, zero_add, psiNuC]
    rw [one_div, mul_inv]
    ring
  | succ n hn ih =>
    rw [ih, DLMF.psiRem_succ hn, psiFirst_eq_term hn, show n + 1 - 1 = (n - 1) + 1 by omega, sum_range_succ]
    ring

theorem norm_psiTermC (i : ℕ) (y : ℂ) : ‖psiTermC i y‖ = psiCoeffT (i + 1) / ‖y‖ ^ (2 * i + 2) := by
  rw [psiTermC, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (psiCoeffT_pos (by omega))]

/-- **The remainder of the series of `ψ`**: `|R_n(y)| ≤ U^(n+1) c_n / |y|^(2n)` for `Re y > 0`. -/
theorem norm_psiRem_le {n : ℕ} (hn : 1 ≤ n) {y : ℂ} (hy : 0 < y.re) :
    ‖DLMF.psiRem n y‖ ≤ (2 * ‖y‖ / (‖y‖ + y.re)) ^ (n + 1) * (psiCoeffT n / ‖y‖ ^ (2 * n)) := by
  have hys := mem_slitPlane_of_re_pos hy
  have h := DLMF.dlmf_5_11_ii_psi_complex hn hys
  have e : ‖DLMF.psiFirst n y‖ = psiCoeffT n / ‖y‖ ^ (2 * n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [psiFirst_eq_term (by omega), norm_psiTermC, show m + 1 - 1 = m by omega, show 2 * (m + 1) = 2 * m + 2 by ring]
  have hc := DLMF.cos_half_arg_pos hys
  have hs1 : 1 ≤ (Real.cos (arg y / 2))⁻¹ := (one_le_inv₀ hc).mpr (Real.cos_le_one _)
  have hsq := inv_cos_half_arg_sq hys
  have hpow : (Real.cos (arg y / 2))⁻¹ ^ (2 * n + 1) ≤ (2 * ‖y‖ / (‖y‖ + y.re)) ^ (n + 1) := by
    rw [← hsq, ← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ ((Real.cos (arg y / 2))⁻¹) (2 * n + 1)]
    exact le_mul_of_one_le_right (by positivity) hs1
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right hpow (div_nonneg (psiCoeffT_pos hn).le (by positivity)))

/-! ### The shift -/

/-- **`ψ(u + δ) = ψ(u) + ∑_{j<δ} 1/(u + j)`** in the right half plane. -/
theorem digamma_add_nat {u : ℂ} (hu : 0 < u.re) (δ : ℕ) :
    Complex.digamma (u + δ) = Complex.digamma u + ∑ j ∈ range δ, 1 / (u + j) := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    have hp : u + (δ : ℂ) ∉ DLMF.gammaPoles := DLMF.not_mem_gammaPoles_of_re_pos (by
      simp only [add_re, natCast_re]
      have : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
      linarith)
    rw [sum_range_succ, show u + ((δ + 1 : ℕ) : ℂ) = u + δ + 1 by push_cast; ring, DLMF.dlmf_5_5_2 hp, ih]
    ring

/-! ### The reflection formula -/

/-- The parts of `cot (x + iy)`, `y ≠ 0`: `(sin x cos x − i sinh y cosh y)/(sin² x + sinh² y)`. -/
theorem cot_add_mul_I {x y : ℝ} (hy : y ≠ 0) :
    Complex.cot ((x : ℂ) + y * I) = ⟨Real.sin x * Real.cos x / (Real.sin x ^ 2 + Real.sinh y ^ 2),
      -(Real.sinh y * Real.cosh y) / (Real.sin x ^ 2 + Real.sinh y ^ 2)⟩ := by
  have hsh : Real.sinh y ≠ 0 := fun h => hy (Real.sinh_eq_zero.mp h)
  have hD : 0 < Real.sin x ^ 2 + Real.sinh y ^ 2 := by positivity
  have hs : Complex.sin ((x : ℂ) + y * I) = ⟨Real.sin x * Real.cosh y, Real.cos x * Real.sinh y⟩ := by
    rw [Complex.sin_add_mul_I]
    apply Complex.ext <;>
      simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
        Complex.cos_ofReal_im, Complex.cosh_ofReal_im, Complex.sinh_ofReal_im]
  have hc : Complex.cos ((x : ℂ) + y * I) = ⟨Real.cos x * Real.cosh y, -(Real.sin x * Real.sinh y)⟩ := by
    rw [Complex.cos_add_mul_I]
    apply Complex.ext <;>
      simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.cosh_ofReal_re, Complex.sinh_ofReal_re, Complex.sin_ofReal_im,
        Complex.cos_ofReal_im, Complex.cosh_ofReal_im, Complex.sinh_ofReal_im]
  have hch := Real.cosh_sq y
  have hcs := Real.cos_sq' x
  have hN : (Real.sin x * Real.cosh y) ^ 2 + (Real.cos x * Real.sinh y) ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
    rw [mul_pow, mul_pow, hch, hcs]
    ring
  have hN' : Real.sin x * Real.cosh y * (Real.sin x * Real.cosh y) + Real.cos x * Real.sinh y * (Real.cos x * Real.sinh y)
      = Real.sin x ^ 2 + Real.sinh y ^ 2 := by rw [← hN]; ring
  rw [Complex.cot_eq_cos_div_sin, hs, hc]
  apply Complex.ext
  · rw [Complex.div_re]
    simp only [Complex.normSq_mk, hN']
    rw [← add_div, div_left_inj₀ hD.ne']
    have e : Real.cos x * Real.cosh y * (Real.sin x * Real.cosh y) + -(Real.sin x * Real.sinh y) * (Real.cos x * Real.sinh y)
        = Real.sin x * Real.cos x * (Real.cosh y ^ 2 - Real.sinh y ^ 2) := by ring
    rw [e, hch]
    ring
  · rw [Complex.div_im]
    simp only [Complex.normSq_mk, hN']
    rw [← sub_div, div_left_inj₀ hD.ne']
    have e : -(Real.sin x * Real.sinh y) * (Real.sin x * Real.cosh y) - Real.cos x * Real.cosh y * (Real.cos x * Real.sinh y)
        = -(Real.sinh y * Real.cosh y) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
    rw [e, Real.sin_sq_add_cos_sq]
    ring

/-- `cot (πz)` has the period `1`. -/
theorem cot_pi_add_int (k : ℤ) (w : ℂ) : Complex.cot (π * ((k : ℂ) + w)) = Complex.cot (π * w) := by
  have e : (π : ℂ) * ((k : ℂ) + w) = π * w + k * π := by ring
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, e, Complex.cos_antiperiodic.add_int_mul_eq,
    Complex.sin_antiperiodic.add_int_mul_eq]
  have h1 : ((Int.negOnePow k : ℤˣ) : ℂ) ≠ 0 := by
    rw [Int.cast_negOnePow]
    exact zpow_ne_zero k (by norm_num)
  rw [mul_div_mul_left _ _ h1]

/-- **The reflection formula in parts**: `a = k + d`, `b > 0`. -/
theorem digamma_reflect_parts {a b d : ℝ} {k : ℤ} (hb : 0 < b) (hav : a = k + d) :
    (Complex.digamma ⟨a, b⟩).re = (Complex.digamma ⟨1 - a, b⟩).re
        - π * (Real.sin (π * d) * Real.cos (π * d) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2)) ∧
      (Complex.digamma ⟨a, b⟩).im = -(Complex.digamma ⟨1 - a, b⟩).im
        + π * (Real.sinh (π * b) * Real.cosh (π * b) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2)) := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hni : ∀ m : ℤ, z ≠ m := fun m hm => by
    have := congrArg Complex.im hm
    simp [hz] at this
    exact hb.ne' this
  have h := Complex.digamma_one_sub hni
  have hconj : (1 : ℂ) - z = (starRingEnd ℂ) ⟨1 - a, b⟩ := by
    apply Complex.ext <;> simp [hz]
  rw [hconj, DLMF.digamma_conj] at h
  have hzk : z = (k : ℂ) + ((d : ℂ) + b * I) := by
    apply Complex.ext <;> simp [hz, hav]
  have hcot : Complex.cot (π * z) = ⟨Real.sin (π * d) * Real.cos (π * d) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2),
      -(Real.sinh (π * b) * Real.cosh (π * b)) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2)⟩ := by
    rw [hzk, cot_pi_add_int, show (π : ℂ) * ((d : ℂ) + b * I) = ((π * d : ℝ) : ℂ) + ((π * b : ℝ) : ℝ) * I by push_cast; ring]
    exact cot_add_mul_I (mul_pos Real.pi_pos hb).ne'
  rw [hcot] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at hre him
  constructor
  · linarith only [hre]
  · have e : π * (-(Real.sinh (π * b) * Real.cosh (π * b)) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2))
        = -(π * (Real.sinh (π * b) * Real.cosh (π * b) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2))) := by ring
    rw [e] at him
    linarith only [him]

/-! ### Next to the real axis -/

/-- **`ψ(a + ib)` next to the real axis**, `b > 0`, when every `|k + a|` is at least `D > 0`. -/
theorem digamma_near_axis {a b D : ℝ} (hb : 0 < b) (hD : 0 < D) (hDa : ∀ k : ℕ, D ≤ |(k : ℝ) + a|) :
    b * polygammaR 1 a * (1 - b ^ 2 / D ^ 2) ≤ (Complex.digamma ⟨a, b⟩).im ∧
      (Complex.digamma ⟨a, b⟩).im ≤ b * polygammaR 1 a ∧
      |(Complex.digamma ⟨a, b⟩).re - DLMF.psiR a| ≤ b ^ 2 * polygammaR 1 a / D := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hzp : z ∉ DLMF.gammaPoles := by
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    simp [hz] at this
    exact hb.ne this
  have hane : ∀ m : ℕ, a ≠ -m := fun m hm => by
    have := hDa m
    rw [hm] at this
    simp at this
    linarith
  have hap : (a : ℂ) ∉ DLMF.gammaPoles := DLMF.ofReal_not_mem_gammaPoles hane
  have hSz := DLMF.dlmf_5_7_6 hzp
  have hSa := DLMF.dlmf_5_7_6 hap
  rw [DLMF.digamma_ofReal] at hSa
  have hT := hasSum_polygammaR (n := 1) le_rfl hane
  have hT' : HasSum (fun k : ℕ => 1 / ((k : ℝ) + a) ^ 2) (polygammaR 1 a) := by
    refine hT.congr_fun fun k => ?_
    norm_num [Nat.factorial]
  have hka : ∀ k : ℕ, (k : ℝ) + a ≠ 0 := fun k h0 => by
    have := hDa k
    rw [h0, abs_zero] at this
    linarith
  have hsq : ∀ k : ℕ, D ^ 2 ≤ ((k : ℝ) + a) ^ 2 := fun k => by
    have h := hDa k
    rw [← sq_abs ((k : ℝ) + a)]
    exact pow_le_pow_left₀ hD.le h 2
  have hkz : ∀ k : ℕ, (k : ℂ) + z = ⟨(k : ℝ) + a, b⟩ := fun k => by apply Complex.ext <;> simp [hz]
  have hinv : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + z) =
      ⟨((k : ℝ) + a) / (((k : ℝ) + a) ^ 2 + b ^ 2), -b / (((k : ℝ) + a) ^ 2 + b ^ 2)⟩ := fun k => by
    rw [hkz, one_div]
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_mk, sq]
    · simp [Complex.inv_im, Complex.normSq_mk, sq]
  have hone : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := fun k => by push_cast; rfl
  -- the imaginary part
  have hIm : HasSum (fun k : ℕ => b / (((k : ℝ) + a) ^ 2 + b ^ 2)) (Complex.digamma z).im := by
    have h := Complex.hasSum_im hSz
    have e : (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ)).im = (Complex.digamma z).im := by simp
    rw [e] at h
    refine h.congr_fun fun k => ?_
    rw [Complex.sub_im, hinv, hone, Complex.ofReal_im]
    simp only []
    ring
  have hpos : ∀ k : ℕ, 0 < ((k : ℝ) + a) ^ 2 := fun k => lt_of_lt_of_le (by positivity) (hsq k)
  refine ⟨?_, ?_, ?_⟩
  · have hL := (hT'.mul_left (b * (1 - b ^ 2 / D ^ 2)))
    have := hasSum_le (fun k => ?_) hL hIm
    · linarith only [this]
    · have ht := hpos k
      set t := ((k : ℝ) + a) ^ 2 with htd
      have h1 : 1 - b ^ 2 / D ^ 2 ≤ 1 - b ^ 2 / t := by
        have : b ^ 2 / t ≤ b ^ 2 / D ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (hsq k)
        linarith
      have h2 : (1 - b ^ 2 / t) * (1 / t) ≤ 1 / (t + b ^ 2) := by
        rw [show (1 - b ^ 2 / t) * (1 / t) = (t - b ^ 2) / t ^ 2 by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (b ^ 2)]
      calc b * (1 - b ^ 2 / D ^ 2) * (1 / t) ≤ b * ((1 - b ^ 2 / t) * (1 / t)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hb.le
        _ ≤ b * (1 / (t + b ^ 2)) := mul_le_mul_of_nonneg_left h2 hb.le
        _ = b / (t + b ^ 2) := by ring
  · have hU := hT'.mul_left b
    refine hasSum_le (fun k => ?_) hIm hU
    have ht := hpos k
    rw [show b * (1 / ((k : ℝ) + a) ^ 2) = b / ((k : ℝ) + a) ^ 2 by ring]
    exact div_le_div_of_nonneg_left hb.le ht (by nlinarith [sq_nonneg b])
  · have hRe : HasSum (fun k : ℕ => 1 / ((k : ℝ) + a) - ((k : ℝ) + a) / (((k : ℝ) + a) ^ 2 + b ^ 2))
        ((Complex.digamma z).re - DLMF.psiR a) := by
      have h := Complex.hasSum_re (hSz.sub hSa)
      have e : (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) - ((DLMF.psiR a : ℂ) + Real.eulerMascheroniConstant)).re
          = (Complex.digamma z).re - DLMF.psiR a := by simp
      rw [e] at h
      refine h.congr_fun fun k => ?_
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, hinv, hone, Complex.ofReal_re,
        show (1 : ℂ) / ((k : ℂ) + (a : ℂ)) = ((1 / ((k : ℝ) + a) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      simp only []
      ring
    have hB := hT'.mul_left (b ^ 2 / D)
    have := hRe.norm_le_of_bounded hB fun k => ?_
    · rw [Real.norm_eq_abs] at this
      linarith only [this, show b ^ 2 / D * polygammaR 1 a = b ^ 2 * polygammaR 1 a / D by ring]
    · have ht := hpos k
      have hk0 := hka k
      have e : 1 / ((k : ℝ) + a) - ((k : ℝ) + a) / (((k : ℝ) + a) ^ 2 + b ^ 2)
          = b ^ 2 / (((k : ℝ) + a) * (((k : ℝ) + a) ^ 2 + b ^ 2)) := by
        field_simp
        ring
      rw [e, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (show 0 < b ^ 2 by positivity),
        abs_of_pos (show 0 < ((k : ℝ) + a) ^ 2 + b ^ 2 by positivity)]
      have hD' := hDa k
      have habs : 0 < |(k : ℝ) + a| := abs_pos.mpr hk0
      calc b ^ 2 / (|(k : ℝ) + a| * (((k : ℝ) + a) ^ 2 + b ^ 2))
          ≤ b ^ 2 / (D * ((k : ℝ) + a) ^ 2) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul hD' (by nlinarith [sq_nonneg b]) ht.le habs.le
        _ = b ^ 2 / D * (1 / ((k : ℝ) + a) ^ 2) := by field_simp

/-! ### Next to the pole at `0` -/

/-- **`ψ(a + ib)` next to the pole at `0`**: `Re ψ = −a/|z|² − γ` up to `4 (|a| + b)`, and `Im ψ − b/|z|²` is between `b` and
`2b`, from `ψ(z) = ψ(z + 1) − 1/z` and the series of `ψ(z + 1)`. -/
theorem digamma_tiny {a b : ℝ} (hb : 0 < b) (ha : |a| ≤ 1 / 16) (hb1 : b ≤ 1 / 16) :
    |(Complex.digamma ⟨a, b⟩).re + a / (a * a + b * b) + Real.eulerMascheroniConstant| ≤ 4 * (|a| + b) ∧
      b / (a * a + b * b) + b ≤ (Complex.digamma ⟨a, b⟩).im ∧
      (Complex.digamma ⟨a, b⟩).im ≤ b / (a * a + b * b) + 2 * b := by
  set z : ℂ := ⟨a, b⟩ with hz
  have ha' := abs_le.mp ha
  have hzp : z ∉ DLMF.gammaPoles := by
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    simp [hz] at this
    exact hb.ne this
  have hz1p : z + 1 ∉ DLMF.gammaPoles := DLMF.not_mem_gammaPoles_of_re_pos (by simp [hz]; linarith)
  have hrec := DLMF.dlmf_5_5_2 hzp
  have hS := DLMF.dlmf_5_7_6 hz1p
  have hNpos : 0 < a * a + b * b := by nlinarith
  have hinvz : (1 : ℂ) / z = ⟨a / (a * a + b * b), -b / (a * a + b * b)⟩ := by
    rw [one_div]
    apply Complex.ext
    · simp [hz, Complex.inv_re, Complex.normSq_mk]
    · simp [hz, Complex.inv_im, Complex.normSq_mk]
  -- the zeta sum
  have hZ : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      sub_zero] at h
    refine h.congr_fun fun k => ?_
    push_cast
    rfl
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  have hζlo : (290 / 256 : ℝ) ≤ π ^ 2 / 6 := by nlinarith
  have hζhi : π ^ 2 / 6 ≤ (5 / 3 : ℝ) := by nlinarith
  -- the terms
  have hk1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlow : ∀ k : ℕ, 225 / 256 * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1 + a) ^ 2 + b ^ 2 := fun k => by
    have h1 := hk1 k
    have h2 : 15 / 16 * ((k : ℝ) + 1) ≤ (k : ℝ) + 1 + a := by linarith
    have h3 : (15 / 16 * ((k : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) + 1 + a) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg b]
  have hupp : ∀ k : ℕ, ((k : ℝ) + 1 + a) ^ 2 + b ^ 2 ≤ 290 / 256 * ((k : ℝ) + 1) ^ 2 := fun k => by
    have h1 := hk1 k
    have h2 : (k : ℝ) + 1 + a ≤ 17 / 16 * ((k : ℝ) + 1) := by linarith
    have h0 : 0 ≤ (k : ℝ) + 1 + a := by linarith
    have h3 : ((k : ℝ) + 1 + a) ^ 2 ≤ (17 / 16 * ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ h0 h2 2
    have h4 : b ^ 2 ≤ 1 / 256 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hNk : ∀ k : ℕ, 0 < ((k : ℝ) + 1 + a) ^ 2 + b ^ 2 := fun k => lt_of_lt_of_le (by have := hk1 k; positivity) (hlow k)
  have hterm : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + (z + 1)) =
      ⟨((k : ℝ) + 1 + a) / (((k : ℝ) + 1 + a) ^ 2 + b ^ 2), -b / (((k : ℝ) + 1 + a) ^ 2 + b ^ 2)⟩ := fun k => by
    have e : (k : ℂ) + (z + 1) = ⟨(k : ℝ) + 1 + a, b⟩ := by
      apply Complex.ext <;> simp [hz]
      ring
    rw [e, one_div]
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_mk, sq]
    · simp [Complex.inv_im, Complex.normSq_mk, sq]
  have hone : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := fun k => by push_cast; rfl
  have hIm : HasSum (fun k : ℕ => b / (((k : ℝ) + 1 + a) ^ 2 + b ^ 2)) (Complex.digamma (z + 1)).im := by
    have h := Complex.hasSum_im hS
    have e : (Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ)).im = (Complex.digamma (z + 1)).im := by simp
    rw [e] at h
    refine h.congr_fun fun k => ?_
    rw [Complex.sub_im, hterm, hone, Complex.ofReal_im]
    simp only []
    ring
  have hRe : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - ((k : ℝ) + 1 + a) / (((k : ℝ) + 1 + a) ^ 2 + b ^ 2))
      ((Complex.digamma (z + 1)).re + Real.eulerMascheroniConstant) := by
    have h := Complex.hasSum_re hS
    have e : (Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ)).re
        = (Complex.digamma (z + 1)).re + Real.eulerMascheroniConstant := by simp
    rw [e] at h
    refine h.congr_fun fun k => ?_
    rw [Complex.sub_re, hterm, hone, Complex.ofReal_re]
  have hre1 : (Complex.digamma z).re = (Complex.digamma (z + 1)).re - a / (a * a + b * b) := by
    have := congrArg Complex.re hrec
    rw [Complex.add_re, hinvz] at this
    simp only [] at this
    linarith
  have him1 : (Complex.digamma z).im = (Complex.digamma (z + 1)).im + b / (a * a + b * b) := by
    have := congrArg Complex.im hrec
    rw [Complex.add_im, hinvz] at this
    simp only [] at this
    rw [neg_div] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hre1, show (Complex.digamma (z + 1)).re - a / (a * a + b * b) + a / (a * a + b * b) + Real.eulerMascheroniConstant
      = (Complex.digamma (z + 1)).re + Real.eulerMascheroniConstant by ring]
    have hB := hZ.mul_left (2 * (|a| + b))
    have := hRe.norm_le_of_bounded hB fun k => ?_
    · rw [Real.norm_eq_abs] at this
      have h0 : 0 ≤ |a| + b := by positivity
      nlinarith
    · have h1 := hk1 k
      have hN := hNk k
      have hl := hlow k
      have e : 1 / ((k : ℝ) + 1) - ((k : ℝ) + 1 + a) / (((k : ℝ) + 1 + a) ^ 2 + b ^ 2)
          = (a * ((k : ℝ) + 1 + a) + b ^ 2) / (((k : ℝ) + 1) * (((k : ℝ) + 1 + a) ^ 2 + b ^ 2)) := by
        field_simp
        ring
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < ((k : ℝ) + 1) * (((k : ℝ) + 1 + a) ^ 2 + b ^ 2) by positivity)]
      have hnum : |a * ((k : ℝ) + 1 + a) + b ^ 2| ≤ 17 / 16 * ((k : ℝ) + 1) * (|a| + b) := by
        have h2 : |a * ((k : ℝ) + 1 + a)| ≤ |a| * (17 / 16 * ((k : ℝ) + 1)) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
          rw [abs_of_nonneg (by linarith)]
          linarith
        have h3 : b ^ 2 ≤ 17 / 16 * ((k : ℝ) + 1) * b := by nlinarith
        calc |a * ((k : ℝ) + 1 + a) + b ^ 2| ≤ |a * ((k : ℝ) + 1 + a)| + |b ^ 2| := abs_add_le _ _
          _ ≤ |a| * (17 / 16 * ((k : ℝ) + 1)) + 17 / 16 * ((k : ℝ) + 1) * b := by
              rw [abs_of_nonneg (sq_nonneg b)]
              linarith
          _ = 17 / 16 * ((k : ℝ) + 1) * (|a| + b) := by ring
      have hden : 225 / 256 * ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1 + a) ^ 2 + b ^ 2) := by nlinarith
      have h0 : 0 ≤ |a| + b := by positivity
      calc |a * ((k : ℝ) + 1 + a) + b ^ 2| / (((k : ℝ) + 1) * (((k : ℝ) + 1 + a) ^ 2 + b ^ 2))
          ≤ 17 / 16 * ((k : ℝ) + 1) * (|a| + b) / (225 / 256 * ((k : ℝ) + 1) ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ 2 * (|a| + b) * (1 / ((k : ℝ) + 1) ^ 2) := by
            rw [div_le_iff₀ (by positivity)]
            have e2 : 2 * (|a| + b) * (1 / ((k : ℝ) + 1) ^ 2) * (225 / 256 * ((k : ℝ) + 1) ^ 3)
                = 450 / 256 * ((k : ℝ) + 1) * (|a| + b) := by
              field_simp
              norm_num
            rw [e2]
            nlinarith
  · rw [him1]
    have hL := hZ.mul_left (b * (256 / 290))
    have := hasSum_le (fun k => ?_) hL hIm
    · nlinarith
    · have hN := hNk k
      have hu := hupp k
      have h1 := hk1 k
      rw [show b * (256 / 290) * (1 / ((k : ℝ) + 1) ^ 2) = b / (290 / 256 * ((k : ℝ) + 1) ^ 2) by field_simp]
      exact div_le_div_of_nonneg_left hb.le hN hu
  · rw [him1]
    have hU := hZ.mul_left (b * (256 / 225))
    have := hasSum_le (fun k => ?_) hIm hU
    · nlinarith
    · have hN := hNk k
      have hl := hlow k
      have h1 := hk1 k
      rw [show b * (256 / 225) * (1 / ((k : ℝ) + 1) ^ 2) = b / (225 / 256 * ((k : ℝ) + 1) ^ 2) by field_simp]
      exact div_le_div_of_nonneg_left hb.le (by positivity) hl

end Azurite.CGamma
