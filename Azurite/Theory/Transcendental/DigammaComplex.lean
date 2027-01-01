/-
Copyright © 2027 Mikhail Hogrefe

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

/-! ### Next to a pole `−n` -/

theorem sum_inv_sq_le (n : ℕ) : ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 5 / 3 := by
  have hZ : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      sub_zero] at h
    refine h.congr_fun fun k => ?_
    push_cast
    rfl
  have hπ4 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have : π ^ 2 / 6 ≤ (5 / 3 : ℝ) := by nlinarith
  exact (sum_le_hasSum (range n) (fun k _ => by positivity) hZ).trans this

/-- The recurrence downwards: `ψ(t − n) = ψ(t) + ∑_{m=1}^{n} 1/(m − t)` off the real axis. -/
theorem digamma_sub_nat {t : ℂ} (ht : t.im ≠ 0) (n : ℕ) :
    Complex.digamma (t - n) = Complex.digamma t + ∑ m ∈ range n, 1 / (((m : ℂ) + 1) - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : t - ((n + 1 : ℕ) : ℂ) ∉ DLMF.gammaPoles := by
      rintro ⟨m, hm⟩
      have := congrArg Complex.im hm
      simp at this
      exact ht this.symm
    have hrec := DLMF.dlmf_5_5_2 hp
    have e : t - ((n + 1 : ℕ) : ℂ) + 1 = t - (n : ℂ) := by push_cast; ring
    rw [e, ih] at hrec
    rw [sum_range_succ, ← add_assoc, hrec]
    have e2 : (1 : ℂ) / (((n : ℂ) + 1) - t) = -(1 / (t - ((n + 1 : ℕ) : ℂ))) := by
      rw [← one_div_neg_eq_neg_one_div]
      congr 1
      push_cast
      ring
    rw [e2]
    ring

/-- **`ψ` next to the pole `−n`**: with `t = u + ib = z + n`, `Re ψ(z) = −u/|t|² + ψ(n + 1)` up to `7 (|u| + b)`, and `Im ψ(z)` is
`b/|t|²` plus between `b` and `5b`. -/
theorem digamma_pole (n : ℕ) {u b : ℝ} (hb : 0 < b) (hu : |u| ≤ 1 / 16) (hb1 : b ≤ 1 / 16) :
    |(Complex.digamma ⟨u - n, b⟩).re + u / (u * u + b * b) - DLMF.psiR (n + 1)| ≤ 7 * (|u| + b) ∧
      b / (u * u + b * b) + b ≤ (Complex.digamma ⟨u - n, b⟩).im ∧
      (Complex.digamma ⟨u - n, b⟩).im ≤ b / (u * u + b * b) + 5 * b := by
  obtain ⟨h1, h2, h3⟩ := digamma_tiny hb hu hb1
  have hu' := abs_le.mp hu
  have e : (⟨u - n, b⟩ : ℂ) = (⟨u, b⟩ : ℂ) - (n : ℂ) := by apply Complex.ext <;> simp
  rw [e, digamma_sub_nat (by simpa using hb.ne') n]
  have hterm : ∀ m : ℕ, (1 : ℂ) / (((m : ℂ) + 1) - (⟨u, b⟩ : ℂ)) =
      ⟨((m : ℝ) + 1 - u) / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2), b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2)⟩ := fun m => by
    have e1 : ((m : ℂ) + 1) - (⟨u, b⟩ : ℂ) = ⟨(m : ℝ) + 1 - u, -b⟩ := by apply Complex.ext <;> simp
    rw [e1, one_div]
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_mk, sq]
    · simp [Complex.inv_im, Complex.normSq_mk, sq]
  have hc1 : ∀ m : ℕ, (1 : ℝ) ≤ (m : ℝ) + 1 := fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hD : ∀ m : ℕ, 225 / 256 * ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1 - u) ^ 2 + b ^ 2 := fun m => by
    have hc := hc1 m
    have h4 : 15 / 16 * ((m : ℝ) + 1) ≤ (m : ℝ) + 1 - u := by linarith
    have h5 : (15 / 16 * ((m : ℝ) + 1)) ^ 2 ≤ ((m : ℝ) + 1 - u) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg b]
  have hDpos : ∀ m : ℕ, 0 < ((m : ℝ) + 1 - u) ^ 2 + b ^ 2 := fun m => lt_of_lt_of_le (by have := hc1 m; positivity) (hD m)
  -- the imaginary parts of the terms
  have hI : ∀ m : ℕ, 0 ≤ b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) ∧
      b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) ≤ 256 / 225 * b * (1 / ((m : ℝ) + 1) ^ 2) := fun m => by
    have hc := hc1 m
    refine ⟨div_nonneg hb.le (hDpos m).le, ?_⟩
    rw [div_le_iff₀ (hDpos m)]
    have h6 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    have h7 : 256 / 225 * b * (1 / ((m : ℝ) + 1) ^ 2) * (225 / 256 * ((m : ℝ) + 1) ^ 2) = b := by field_simp
    calc b = 256 / 225 * b * (1 / ((m : ℝ) + 1) ^ 2) * (225 / 256 * ((m : ℝ) + 1) ^ 2) := h7.symm
      _ ≤ 256 / 225 * b * (1 / ((m : ℝ) + 1) ^ 2) * (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_left (hD m) (by positivity)
  -- the real parts of the terms
  have hR : ∀ m : ℕ, |((m : ℝ) + 1 - u) / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) - 1 / ((m : ℝ) + 1)|
      ≤ 272 / 225 * (|u| + b) * (1 / ((m : ℝ) + 1) ^ 2) := fun m => by
    have hc := hc1 m
    set c : ℝ := (m : ℝ) + 1 with hcd
    set D : ℝ := (c - u) ^ 2 + b ^ 2 with hDd
    have hDp : 0 < D := hDpos m
    have e3 : (c - u) / D - 1 / c = ((c - u) * u - b ^ 2) / (c * D) := by
      field_simp
      rw [hDd]
      ring
    rw [e3, abs_div, abs_of_pos (by positivity : 0 < c * D), div_le_iff₀ (by positivity)]
    have h8 : |(c - u) * u - b ^ 2| ≤ 17 / 16 * c * (|u| + b) := by
      have a1 : |(c - u) * u| ≤ 17 / 16 * c * |u| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c - u)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
      have a2 : b ^ 2 ≤ 17 / 16 * c * b := by nlinarith
      calc |(c - u) * u - b ^ 2| ≤ |(c - u) * u| + |b ^ 2| := abs_sub _ _
        _ ≤ 17 / 16 * c * |u| + 17 / 16 * c * b := by rw [abs_of_nonneg (sq_nonneg b)]; linarith
        _ = 17 / 16 * c * (|u| + b) := by ring
    have h9 : 17 / 16 * c * (|u| + b) ≤ 272 / 225 * (|u| + b) * (1 / c ^ 2) * (c * (225 / 256 * c ^ 2)) := by
      have : 272 / 225 * (|u| + b) * (1 / c ^ 2) * (c * (225 / 256 * c ^ 2)) = 17 / 16 * c * (|u| + b) := by field_simp; ring
      rw [this]
    have h10 : 272 / 225 * (|u| + b) * (1 / c ^ 2) * (c * (225 / 256 * c ^ 2)) ≤ 272 / 225 * (|u| + b) * (1 / c ^ 2) * (c * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD m) (by positivity)) (by positivity)
    linarith
  have hS := sum_inv_sq_le n
  have hpsi : DLMF.psiR ((n : ℝ) + 1) = ∑ m ∈ range n, 1 / ((m : ℝ) + 1) - Real.eulerMascheroniConstant := by
    rw [DLMF.psiR_nat_add_one, harmonic]
    push_cast
    simp only [one_div]
  simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, hterm]
  refine ⟨?_, ?_, ?_⟩
  · have hsum : |∑ m ∈ range n, (((m : ℝ) + 1 - u) / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) - 1 / ((m : ℝ) + 1))|
        ≤ 272 / 225 * (|u| + b) * (5 / 3) := by
      calc |∑ m ∈ range n, (((m : ℝ) + 1 - u) / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) - 1 / ((m : ℝ) + 1))|
          ≤ ∑ m ∈ range n, |((m : ℝ) + 1 - u) / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) - 1 / ((m : ℝ) + 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ range n, 272 / 225 * (|u| + b) * (1 / ((m : ℝ) + 1) ^ 2) := sum_le_sum fun m _ => hR m
        _ = 272 / 225 * (|u| + b) * ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 2 := by rw [mul_sum]
        _ ≤ 272 / 225 * (|u| + b) * (5 / 3) := mul_le_mul_of_nonneg_left hS (by positivity)
    rw [sum_sub_distrib] at hsum
    rw [hpsi]
    have k1 := abs_le.mp h1
    have k2 := abs_le.mp hsum
    have hp : 0 ≤ |u| + b := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have : 0 ≤ ∑ m ∈ range n, b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) := sum_nonneg fun m _ => (hI m).1
    linarith
  · have : ∑ m ∈ range n, b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) ≤ 256 / 225 * b * (5 / 3) := by
      calc ∑ m ∈ range n, b / (((m : ℝ) + 1 - u) ^ 2 + b ^ 2) ≤ ∑ m ∈ range n, 256 / 225 * b * (1 / ((m : ℝ) + 1) ^ 2) :=
            sum_le_sum fun m _ => (hI m).2
        _ = 256 / 225 * b * ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 2 := by rw [mul_sum]
        _ ≤ 256 / 225 * b * (5 / 3) := mul_le_mul_of_nonneg_left hS (by positivity)
    linarith

/-! ### A large real part -/

/-- **The trigamma function on the positive axis**: `1/x + 1/(2x²) ≤ ψ′(x) ≤ 1/x + 1/(2x²) + 1/(6x³)`, by telescoping. -/
theorem trigamma_bounds {x : ℝ} (hx : 0 < x) :
    1 / x + 1 / (2 * x ^ 2) ≤ polygammaR 1 x ∧ polygammaR 1 x ≤ 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
  have hx' : ∀ m : ℕ, x ≠ -m := fun m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hS : HasSum (fun k : ℕ => 1 / ((k : ℝ) + x) ^ 2) (polygammaR 1 x) := by
    have h := hasSum_polygammaR (le_refl 1) hx'
    refine h.congr_fun fun k => ?_
    norm_num
  have hpos : ∀ k : ℕ, 0 < (k : ℝ) + x := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have key1 : ∀ y : ℝ, 0 < y → (1 / y + 1 / (2 * y ^ 2)) - (1 / (y + 1) + 1 / (2 * (y + 1) ^ 2)) ≤ 1 / y ^ 2 := fun y hy => by
    have e : 1 / y ^ 2 - ((1 / y + 1 / (2 * y ^ 2)) - (1 / (y + 1) + 1 / (2 * (y + 1) ^ 2))) = 1 / (2 * y ^ 2 * (y + 1) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ 1 / (2 * y ^ 2 * (y + 1) ^ 2) := by positivity
    linarith
  have key2 : ∀ y : ℝ, 0 < y → 1 / y ^ 2 ≤ (1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3))
      - (1 / (y + 1) + 1 / (2 * (y + 1) ^ 2) + 1 / (6 * (y + 1) ^ 3)) := fun y hy => by
    have e : (1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3)) - (1 / (y + 1) + 1 / (2 * (y + 1) ^ 2) + 1 / (6 * (y + 1) ^ 3))
        - 1 / y ^ 2 = 1 / (6 * y ^ 3 * (y + 1) ^ 3) := by
      field_simp
      ring
    have : 0 ≤ 1 / (6 * y ^ 3 * (y + 1) ^ 3) := by positivity
    linarith
  have tele : ∀ (f : ℝ → ℝ) (n : ℕ), ∑ k ∈ range n, (f ((k : ℝ) + x) - f ((k : ℝ) + x + 1)) = f x - f ((n : ℝ) + x) := fun f n => by
    have := Finset.sum_range_sub' (fun i : ℕ => f ((i : ℝ) + x)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    congr 2
    ring
  have hpart : ∀ n : ℕ, ∑ k ∈ range n, 1 / ((k : ℝ) + x) ^ 2 ≤ polygammaR 1 x :=
    fun n => sum_le_hasSum (range n) (fun k _ => by positivity) hS
  constructor
  · have hlow : ∀ n : ℕ, (1 / x + 1 / (2 * x ^ 2)) - (1 / ((n : ℝ) + x) + 1 / (2 * ((n : ℝ) + x) ^ 2)) ≤ polygammaR 1 x := fun n => by
      rw [← tele (fun y => 1 / y + 1 / (2 * y ^ 2)) n]
      exact (sum_le_sum fun k _ => key1 _ (hpos k)).trans (hpart n)
    have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + x) + 1 / (2 * ((n : ℝ) + x) ^ 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + x)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ x tendsto_natCast_atTop_atTop)
      have h2 := h1.add ((h1.pow 2).const_mul (1 / 2 : ℝ))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
      refine h2.congr fun n => ?_
      have := (hpos n).ne'
      field_simp
    have := le_of_tendsto' (tendsto_const_nhds.sub ht) hlow
    simpa using this
  · refine le_of_tendsto' hS.tendsto_sum_nat fun n => ?_
    have h1 : ∑ k ∈ range n, 1 / ((k : ℝ) + x) ^ 2 ≤ (1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3))
        - (1 / ((n : ℝ) + x) + 1 / (2 * ((n : ℝ) + x) ^ 2) + 1 / (6 * ((n : ℝ) + x) ^ 3)) := by
      rw [← tele (fun y => 1 / y + 1 / (2 * y ^ 2) + 1 / (6 * y ^ 3)) n]
      exact sum_le_sum fun k _ => key2 _ (hpos k)
    have h2 : 0 ≤ 1 / ((n : ℝ) + x) + 1 / (2 * ((n : ℝ) + x) ^ 2) + 1 / (6 * ((n : ℝ) + x) ^ 3) := by
      have := hpos n
      positivity
    linarith

/-- **The imaginary part of `ψ(a + ib)` for a large `a`**: between `b/a + b/(4a²)` and `b/a + b/(2a²) + b/(5a³)`, for `a ≥ 4` and
`5b² ≤ a`. -/
theorem digamma_im_large {a b : ℝ} (ha : 4 ≤ a) (hb : 0 < b) (hab : 5 * b ^ 2 ≤ a) :
    b / a + b / (4 * a ^ 2) ≤ (Complex.digamma ⟨a, b⟩).im ∧
      (Complex.digamma ⟨a, b⟩).im ≤ b / a + b / (2 * a ^ 2) + b / (5 * a ^ 3) := by
  have ha0 : 0 < a := by linarith
  have hDa : ∀ k : ℕ, a ≤ |(k : ℝ) + a| := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨k1, k2, -⟩ := digamma_near_axis hb ha0 hDa
  obtain ⟨t1, t2⟩ := trigamma_bounds ha0
  have hT0 : 0 ≤ polygammaR 1 a := le_trans (by positivity) t1
  constructor
  · have hr : b ^ 2 / a ^ 2 ≤ 1 / (5 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hr0 : 0 ≤ b ^ 2 / a ^ 2 := by positivity
    have h1 : 0 ≤ 1 - b ^ 2 / a ^ 2 := by
      have : 1 / (5 * a) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have h2 : b * (1 / a + 1 / (2 * a ^ 2)) * (1 - b ^ 2 / a ^ 2) ≤ b * polygammaR 1 a * (1 - b ^ 2 / a ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 hb.le) h1
    have h3 : b / a + b / (4 * a ^ 2) ≤ b * (1 / a + 1 / (2 * a ^ 2)) * (1 - b ^ 2 / a ^ 2) := by
      have h4 : (1 / a + 1 / (2 * a ^ 2)) * (b ^ 2 / a ^ 2) ≤ 1 / (4 * a ^ 2) := by
        have h5 : (1 / a + 1 / (2 * a ^ 2)) * (b ^ 2 / a ^ 2) ≤ (1 / a + 1 / (2 * a ^ 2)) * (1 / (5 * a)) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
        have h6 : (1 / a + 1 / (2 * a ^ 2)) * (1 / (5 * a)) ≤ 1 / (4 * a ^ 2) := by
          have e : 1 / (4 * a ^ 2) - (1 / a + 1 / (2 * a ^ 2)) * (1 / (5 * a)) = (a - 2) / (20 * a ^ 3) := by
            field_simp
            ring
          have : 0 ≤ (a - 2) / (20 * a ^ 3) := div_nonneg (by linarith) (by positivity)
          linarith
        linarith
      have e : b * (1 / a + 1 / (2 * a ^ 2)) * (1 - b ^ 2 / a ^ 2) - (b / a + b / (4 * a ^ 2))
          = b * (1 / (4 * a ^ 2) - (1 / a + 1 / (2 * a ^ 2)) * (b ^ 2 / a ^ 2)) := by
        field_simp
        ring
      have : 0 ≤ b * (1 / (4 * a ^ 2) - (1 / a + 1 / (2 * a ^ 2)) * (b ^ 2 / a ^ 2)) := mul_nonneg hb.le (by linarith)
      linarith
    linarith
  · have h1 : b * polygammaR 1 a ≤ b * (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3)) := mul_le_mul_of_nonneg_left t2 hb.le
    have h2 : b * (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3)) ≤ b / a + b / (2 * a ^ 2) + b / (5 * a ^ 3) := by
      have e : b / a + b / (2 * a ^ 2) + b / (5 * a ^ 3) - b * (1 / a + 1 / (2 * a ^ 2) + 1 / (6 * a ^ 3)) = b / (30 * a ^ 3) := by
        field_simp
        ring
      have : 0 ≤ b / (30 * a ^ 3) := by positivity
      linarith
    linarith

/-! ### The reflection formula for a large imaginary part -/

/-- **The trigonometric factors of the reflection formula for `b ≥ V ≥ 64`**: up to `2^(−V)`, the factor of the real part is `0`
and that of the imaginary part is `1`. -/
theorem refl_factors_big (d : ℝ) {b : ℝ} {V : ℕ} (hV : 64 ≤ V) (hb : (V : ℝ) ≤ b) :
    |π * (Real.sin (π * d) * Real.cos (π * d) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2))| ≤ (1 / 2 : ℝ) ^ V ∧
      |Real.sinh (π * b) * Real.cosh (π * b) / (Real.sin (π * d) ^ 2 + Real.sinh (π * b) ^ 2) - 1| ≤ (1 / 2 : ℝ) ^ V := by
  set u : ℝ := (1 / 2 : ℝ) ^ V with hu
  have hu0 : 0 < u := by positivity
  have hu64 : u ≤ (1 / 2 : ℝ) ^ 64 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hV
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  set E : ℝ := Real.exp (π * b) with hE
  have hπ3 := Real.pi_gt_three
  -- `E ≥ 2^(3V)`
  have hE1 : (2 : ℝ) ^ (3 * V) ≤ E := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h2 : (2 : ℝ) ^ (3 * V) ≤ Real.exp 1 ^ (3 * V) := pow_le_pow_left₀ (by norm_num) h1 _
    have h3 : Real.exp 1 ^ (3 * V) = Real.exp ((3 * V : ℕ) * 1) := (Real.exp_natCast_mul (3 * V) 1).symm
    have h4 : Real.exp ((3 * V : ℕ) * 1) ≤ E := by
      rw [hE]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    linarith
  have hEu : 1 / E ^ 2 ≤ u ^ 6 := by
    have h1 : ((2 : ℝ) ^ (3 * V)) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hE1 2
    have h2 : u ^ 6 = 1 / ((2 : ℝ) ^ (3 * V)) ^ 2 := by
      rw [hu, ← pow_mul, ← pow_mul, one_div_pow]
      congr 2
      ring
    rw [h2]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hE2 : (2 : ℝ) ≤ E := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (3 * V) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hE0 : 0 < E := by linarith
  have hinv : Real.exp (-(π * b)) = E⁻¹ := by rw [Real.exp_neg]
  have hEi : E⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hE0 (by norm_num)]
    norm_num
    exact hE2
  have hEi0 : 0 < E⁻¹ := inv_pos.mpr hE0
  set S : ℝ := Real.sinh (π * b) with hS
  set C : ℝ := Real.cosh (π * b) with hC
  have eS : S = (E - E⁻¹) / 2 := by rw [hS, Real.sinh_eq, hinv]
  have eC : C = (E + E⁻¹) / 2 := by rw [hC, Real.cosh_eq, hinv]
  have hS4 : E / 4 ≤ S := by rw [eS]; linarith
  have hS0 : 0 < S := by linarith
  have hSq : E ^ 2 / 16 ≤ S ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ E / 4) hS4 2
    calc E ^ 2 / 16 = (E / 4) ^ 2 := by ring
      _ ≤ S ^ 2 := this
  set s : ℝ := Real.sin (π * d) with hs
  set c : ℝ := Real.cos (π * d) with hc
  have hs1 : s ^ 2 ≤ 1 := by rw [hs]; exact Real.sin_sq_le_one _
  have hsc : |s * c| ≤ 1 := by
    rw [abs_mul]
    calc |s| * |c| ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  set N : ℝ := s ^ 2 + S ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNinv : 1 / N ≤ 16 * u ^ 6 := by
    have h1 : E ^ 2 / 16 ≤ N := by rw [hN]; nlinarith [sq_nonneg s]
    have h2 : 1 / N ≤ 1 / (E ^ 2 / 16) := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (E ^ 2 / 16) = 16 * (1 / E ^ 2) := by field_simp
    rw [h3] at h2
    nlinarith
  have hu5 : 64 * u ^ 6 ≤ u := by
    have h1 : u ^ 5 ≤ ((1 / 2 : ℝ) ^ 64) ^ 5 := pow_le_pow_left₀ hu0.le hu64 5
    have h2 : ((1 / 2 : ℝ) ^ 64) ^ 5 ≤ 1 / 64 := by norm_num
    have : u ^ 6 = u * u ^ 5 := by ring
    nlinarith
  constructor
  · rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hN0]
    have h1 : |s * c| / N ≤ 1 / N := div_le_div_of_nonneg_right hsc hN0.le
    have h2 : π * (|s * c| / N) ≤ 4 * (1 / N) := by
      have := Real.pi_lt_four
      have h3 : 0 ≤ |s * c| / N := by positivity
      nlinarith
    nlinarith
  · have e : S * C / N - 1 = (S * C - S ^ 2 - s ^ 2) / N := by
      rw [hN]
      field_simp
      ring
    have e2 : S * C - S ^ 2 = (1 - E⁻¹ ^ 2) / 2 := by
      rw [eS, eC]
      field_simp
      ring
    have ht0 : 0 ≤ E⁻¹ ^ 2 := by positivity
    have ht1 : E⁻¹ ^ 2 ≤ 1 := by nlinarith
    have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
    have h1 : |S * C - S ^ 2 - s ^ 2| ≤ 1 := by
      rw [e2, abs_le]
      constructor <;> linarith
    have h6 : 0 ≤ u ^ 6 := by positivity
    have key : |(S * C - S ^ 2 - s ^ 2) / N| ≤ u := by
      rw [abs_div, abs_of_pos hN0]
      calc |S * C - S ^ 2 - s ^ 2| / N ≤ 1 / N := by
            rw [div_le_div_iff_of_pos_right hN0]
            exact h1
        _ ≤ 16 * u ^ 6 := hNinv
        _ ≤ u := by linarith
    rw [e]
    exact key

end Azurite.CGamma
