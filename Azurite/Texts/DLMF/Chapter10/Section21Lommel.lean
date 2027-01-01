/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Rho
public import Azurite.Texts.DLMF.Chapter10.Section4

@[expose] public section

/-!
# §10.21(i): the zeros of `J_ν` (`ν ≥ −1`) and of `J′_ν` (`ν ≥ 0`) are real

`J_ν(z) = (½z)^ν E_ν(z)`, `E_ν(z) = G(¼z²)`, `G(u) = ∑ c_k uᵏ` with real coefficients and
`uG″ + (ν + 1)G′ + G = 0`. For `α` off both axes put `A(t) = G(¼α²t²)`, `B(t) = G′(¼α²t²)` and
`R(t) = t^{2ν+2} ℑ(α²B(t)conj A(t))` (`lommelR`, from the holomorphic `lommelPsi`); then
`R′(t) = −2ℑ(α²)t^{2ν+1}|A(t)|²` (Lommel). If `aE_ν(α) + bαE′_ν(α) = 0` for real `(a, b) ≠ 0`
then `R(1) = 0`, and `R(0+) = 0` for `ν > −1`, so `ℑ(α²)∫₀¹t^{2ν+1}|E_ν(αt)|² dt = 0` —
impossible since `E_ν(0) = 1/Γ(ν + 1) ≠ 0` and `ℑ(α²) = 2ℜαℑα ≠ 0` (`lommel_false`). On the
imaginary axis every term of `E_ν(iy) = ∑(y²/4)ᵏ/(k!Γ(ν+k+1))` is positive, and `G′_ν = −G_{ν+1}`.
**`dlmf_10_21_i_real_J`**, **`dlmf_10_21_i_real_Jd`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate
open Nat

namespace Azurite.DLMF

/-! ### Real coefficients -/

theorem besselC_ofReal (ν : ℝ) (k : ℕ) :
    besselC (ν : ℂ) k = (((-1) ^ k / (k ! * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
  rw [besselC, show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  push_cast; ring

theorem conj_besselC (ν : ℝ) (k : ℕ) : conj (besselC (ν : ℂ) k) = besselC (ν : ℂ) k := by
  rw [besselC_ofReal, conj_ofReal]

theorem pseries_neg (a : ℕ → ℂ) (w : ℂ) : pseries (fun k => -a k) w = -pseries a w := by
  simp only [pseries, neg_mul, tsum_neg]

theorem pseries_conj {a : ℕ → ℂ} (h : ∀ k, conj (a k) = a k) (w : ℂ) :
    pseries a (conj w) = conj (pseries a w) := by
  rw [pseries, pseries, Complex.conj_tsum]
  congr 1; funext k; rw [map_mul, map_pow, h]

theorem conj_pshift {a : ℕ → ℂ} (h : ∀ k, conj (a k) = a k) (k : ℕ) :
    conj (pshift a k) = pshift a k := by
  simp only [pshift, map_mul, map_add, map_natCast, map_one, h]

/-! ### `E_ν` on the imaginary axis -/

theorem besselE_imag_eq (ν y : ℝ) :
    pseries (besselC (ν : ℂ)) (1 / 4 * ((y : ℂ) * I) ^ 2) =
      ((∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
  rw [pseries, Complex.ofReal_tsum]
  congr 1; funext k
  rw [besselC_ofReal, show 1 / 4 * ((y : ℂ) * I) ^ 2 = ((-(y ^ 2 / 4) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← ofReal_pow, ← ofReal_mul]
  congr 1
  rw [div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg]

/-- `E_ν(iy) > 0` for `ν > −1`. -/
theorem besselE_imag_pos {ν : ℝ} (hν : -1 < ν) (y : ℝ) :
    0 < ∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) := by
  have hs : Summable fun k : ℕ => (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) := by
    have h := (besselC_entire (ν : ℂ)).summable (1 / 4 * ((y : ℂ) * I) ^ 2)
    refine Complex.summable_ofReal.1 (h.congr fun k => ?_)
    rw [besselC_ofReal, show 1 / 4 * ((y : ℂ) * I) ^ 2 = ((-(y ^ 2 / 4) : ℝ) : ℂ) by
      push_cast; ring_nf; rw [I_sq]; ring, ← ofReal_pow, ← ofReal_mul]
    congr 1
    rw [div_mul_eq_mul_div, ← mul_pow, neg_one_mul, neg_neg]
  have hG : ∀ k : ℕ, 0 < Real.Gamma (ν + k + 1) := fun k =>
    Real.Gamma_pos_of_pos (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  refine hs.tsum_pos (fun k => ?_) 0 ?_
  · have := hG k; positivity
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, CharP.cast_eq_zero, add_zero]
    exact one_div_pos.2 (by simpa using hG 0)

/-! ### Lommel -/

/-- `Ψ(z) = α²G′_ν(¼(αz)²)G_ν(¼(ᾱz)²)`, holomorphic; `Ψ(t) = α²B(t)conj A(t)` for real `t`. -/
noncomputable def lommelPsi (ν : ℝ) (α z : ℂ) : ℂ :=
  α ^ 2 * pseries (pshift (besselC (ν : ℂ))) (1 / 4 * (α * z) ^ 2) *
    pseries (besselC (ν : ℂ)) (1 / 4 * (conj α * z) ^ 2)

/-- `R(t) = t^{2ν+2} ℑΨ(t)`. -/
noncomputable def lommelR (ν : ℝ) (α : ℂ) (t : ℝ) : ℝ := t ^ (2 * ν + 2) * (lommelPsi ν α t).im

theorem hasDerivAt_pseries_sq {a : ℕ → ℂ} (ha : IsEntireCoeff a) (β z : ℂ) :
    HasDerivAt (fun z => pseries a (1 / 4 * (β * z) ^ 2))
      (pseries (pshift a) (1 / 4 * (β * z) ^ 2) * (1 / 2 * β ^ 2 * z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => β * z) β z := by
    simpa using (hasDerivAt_id z).const_mul β
  have hq : HasDerivAt (fun z : ℂ => 1 / 4 * (β * z) ^ 2) (1 / 2 * β ^ 2 * z) z :=
    ((h1.pow 2).const_mul (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)
  exact (ha.hasDerivAt _).comp z hq

theorem hasDerivAt_lommelPsi (ν : ℝ) (α z : ℂ) :
    HasDerivAt (lommelPsi ν α)
      (α ^ 2 * (pseries (pshift (pshift (besselC (ν : ℂ)))) (1 / 4 * (α * z) ^ 2) *
          (1 / 2 * α ^ 2 * z)) * pseries (besselC (ν : ℂ)) (1 / 4 * (conj α * z) ^ 2) +
        α ^ 2 * pseries (pshift (besselC (ν : ℂ))) (1 / 4 * (α * z) ^ 2) *
          (pseries (pshift (besselC (ν : ℂ))) (1 / 4 * (conj α * z) ^ 2) *
            (1 / 2 * conj α ^ 2 * z))) z :=
  ((hasDerivAt_pseries_sq (besselC_entire (ν : ℂ)).shift α z).const_mul (α ^ 2)).mul
    (hasDerivAt_pseries_sq (besselC_entire (ν : ℂ)) (conj α) z)

theorem continuous_lommelPsi (ν : ℝ) (α : ℂ) : Continuous (lommelPsi ν α) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_lommelPsi ν α z).continuousAt

theorem hasDerivAt_im_comp_ofReal {f : ℂ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).im) f'.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal

theorem conj_quarter_sq (α : ℂ) (t : ℝ) :
    1 / 4 * (conj α * (t : ℂ)) ^ 2 = conj (1 / 4 * (α * (t : ℂ)) ^ 2) := by
  simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat, conj_ofReal]

/-- **Lommel's identity** `R′(t) = −2ℑ(α²)t^{2ν+1}|A(t)|²`. -/
theorem hasDerivAt_lommelR (ν : ℝ) (α : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lommelR ν α)
      ((-2 * (α ^ 2).im) * (t ^ (2 * ν + 1) *
        ‖pseries (besselC (ν : ℂ)) (1 / 4 * (α * t) ^ 2)‖ ^ 2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := 2 * ν + 2) (x := t) (Or.inl ht.ne')).mul
    (hasDerivAt_im_comp_ofReal (hasDerivAt_lommelPsi ν α (t : ℂ)))
  refine h.congr_deriv ?_
  set u := 1 / 4 * (α * (t : ℂ)) ^ 2
  set a0 := pseries (besselC (ν : ℂ)) u
  set a1 := pseries (pshift (besselC (ν : ℂ))) u
  set a2 := pseries (pshift (pshift (besselC (ν : ℂ)))) u
  have hc0 : ∀ k, conj (besselC (ν : ℂ) k) = besselC (ν : ℂ) k := conj_besselC ν
  have e0 : pseries (besselC (ν : ℂ)) (1 / 4 * (conj α * t) ^ 2) = conj a0 := by
    rw [conj_quarter_sq, pseries_conj hc0]
  have e1 : pseries (pshift (besselC (ν : ℂ))) (1 / 4 * (conj α * t) ^ 2) = conj a1 := by
    rw [conj_quarter_sq, pseries_conj (conj_pshift hc0)]
  have hode : u * a2 + ((ν : ℂ) + 1) * a1 + a0 = 0 := besselG_ode (ν : ℂ) u
  have hu : u = 1 / 4 * (α * t) ^ 2 := rfl
  have hPsi : lommelPsi ν α t = α ^ 2 * a1 * conj a0 := by rw [lommelPsi, e0]
  rw [e0, e1, hPsi]
  -- the complex identity
  have hN0 : a0 * conj a0 = ((normSq a0 : ℝ) : ℂ) := Complex.mul_conj a0
  have key : (t : ℂ) * (α ^ 2 * (a2 * (1 / 2 * α ^ 2 * t)) * conj a0 +
      α ^ 2 * a1 * (conj a1 * (1 / 2 * conj α ^ 2 * t))) +
      ((2 * (ν + 1) : ℝ) : ℂ) * (α ^ 2 * a1 * conj a0) +
      ((2 * normSq a0 : ℝ) : ℂ) * α ^ 2 =
      (((normSq α) ^ 2 * t ^ 2 / 2 * normSq a1 : ℝ) : ℂ) := by
    have h1 : α * conj α = ((normSq α : ℝ) : ℂ) := Complex.mul_conj α
    have h2 : a1 * conj a1 = ((normSq a1 : ℝ) : ℂ) := Complex.mul_conj a1
    push_cast
    rw [← hN0]
    linear_combination (2 * α ^ 2 * conj a0) * hode - 2 * α ^ 2 * a2 * conj a0 * hu +
      (t : ℂ) ^ 2 / 2 * (α * conj α + ((normSq α : ℝ) : ℂ)) * (a1 * conj a1) * h1 +
      (t : ℂ) ^ 2 / 2 * ((normSq α : ℝ) : ℂ) ^ 2 * h2
  have keyim := congrArg Complex.im key
  rw [add_im, add_im, im_ofReal_mul, im_ofReal_mul, im_ofReal_mul, ofReal_im] at keyim
  have hn : ‖a0‖ ^ 2 = normSq a0 := (normSq_eq_norm_sq a0).symm
  rw [hn, show 2 * ν + 2 - 1 = 2 * ν + 1 by ring,
    show (2 * ν + 2 : ℝ) = (2 * ν + 1) + 1 by ring, Real.rpow_add_one ht.ne' (2 * ν + 1)]
  linear_combination t ^ (2 * ν + 1) * keyim

theorem lommel_false {ν : ℝ} (hν : -1 < ν) {α : ℂ} (hre : α.re ≠ 0) (him : α.im ≠ 0)
    (h1 : (lommelPsi ν α 1).im = 0) : False := by
  set A := fun t : ℝ => pseries (besselC (ν : ℂ)) (1 / 4 * (α * t) ^ 2)
  have hAc : Continuous A := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hasDerivAt_pseries_sq (besselC_entire (ν : ℂ)) α (t : ℂ)).comp_ofReal).continuousAt
  set g := fun t : ℝ => t ^ (2 * ν + 1) * ‖A t‖ ^ 2
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      ((continuous_norm.comp hAc).pow 2).continuousOn
  -- FTC
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (f := lommelR ν α) (fa := 0) (fb := lommelR ν α 1)
    (fun t ht => hasDerivAt_lommelR ν α ht.1) (hgi.const_mul (-2 * (α ^ 2).im))
    (by
      have h1 : Tendsto (fun t : ℝ => t ^ (2 * ν + 2)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (2 * ν + 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => (lommelPsi ν α t).im) (𝓝[>] 0) (𝓝 (lommelPsi ν α 0).im) :=
        ((Complex.continuous_im.comp ((continuous_lommelPsi ν α).comp continuous_ofReal)).tendsto
          0).mono_left nhdsWithin_le_nhds |>.congr fun _ => rfl
      have := h1.mul h2
      rw [zero_mul] at this
      exact this)
    ((hasDerivAt_lommelR ν α one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hR1 : lommelR ν α 1 = 0 := by rw [lommelR, ofReal_one, h1, mul_zero]
  rw [hR1, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hIm : (α ^ 2).im ≠ 0 := by
    rw [sq, mul_im]; intro h; apply mul_ne_zero hre him; linarith
  have hint0 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    rcases mul_eq_zero.1 hftc with h | h
    · exfalso; apply hIm; linarith
    · exact h
  -- positivity
  have hA0 : A 0 ≠ 0 := by
    simp only [A, ofReal_zero, mul_zero]
    rw [show 1 / 4 * (0 : ℂ) ^ 2 = 0 by ring, pseries_at_zero, besselC_ofReal]
    have hG : 0 < Real.Gamma (ν + 0 + 1) := Real.Gamma_pos_of_pos (by linarith)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, ne_eq, ofReal_eq_zero,
      div_eq_zero_iff, one_ne_zero, false_or]
    simpa using hG.ne'
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 (hAc.continuousAt.eventually_ne hA0)
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hpos : 0 < ∫ t in (0 : ℝ)..δ, g t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hgi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.2 (Or.inl ⟨hδ.le, hδ1⟩)))) (fun t ht => ?_) hδ
    have hA : A t ≠ 0 := hεA (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (by linarith)))
    exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (pow_pos (norm_pos_iff.2 hA) 2)
  have hnn : 0 ≤ ∫ t in δ..1, g t :=
    intervalIntegral.integral_nonneg hδ1 fun t ht =>
      mul_nonneg (Real.rpow_nonneg (hδ.le.trans ht.1) _) (sq_nonneg _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hgi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.2 (Or.inl ⟨hδ.le, hδ1⟩))))
    (hgi.mono_set (uIcc_subset_uIcc (mem_uIcc.2 (Or.inl ⟨hδ.le, hδ1⟩)) right_mem_uIcc))
  linarith

/-! ### The theorems -/

/-- **§10.21(i): for `ν ≥ −1` all zeros of `J_ν` are real.** -/
theorem dlmf_10_21_i_real_J {ν : ℝ} (hν : -1 ≤ ν) {z : ℂ} (hz : z ≠ 0) (h : besselJ ν z = 0) :
    z.im = 0 := by
  -- reduce `ν = −1` to `ν = 1`
  suffices key : ∀ μ : ℝ, -1 < μ → besselJ μ z = 0 → z.im = 0 by
    rcases hν.lt_or_eq with hlt | heq
    · exact key ν hlt h
    · subst heq
      have e := dlmf_10_4_1_J 1 z
      have e' : besselJ ((-1 : ℝ) : ℂ) z = -besselJ ((1 : ℝ) : ℂ) z := by
        push_cast at e ⊢; simpa using e
      exact key 1 (by norm_num) (neg_eq_zero.1 (e'.symm.trans h))
  intro μ hμ hJ
  rw [besselJ_eq_mul_besselE] at hJ
  have hE : besselE μ z = 0 := by
    have hc : (1 / 2 * z) ^ (μ : ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exfalso; exact hz (by simpa using h)
    exact (mul_eq_zero.1 hJ).resolve_left hc
  by_contra him
  rcases eq_or_ne z.re 0 with hre | hre
  · -- imaginary axis
    have hzI : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [besselE_eq_qser, qser, hzI, besselE_imag_eq] at hE
    exact (besselE_imag_pos hμ z.im).ne' (by exact_mod_cast hE)
  · refine lommel_false hμ hre him ?_
    have e0 : pseries (besselC (μ : ℂ)) (1 / 4 * (conj z * 1) ^ 2) = 0 := by
      rw [mul_one, show 1 / 4 * (conj z) ^ 2 = conj (1 / 4 * z ^ 2) by simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat],
        pseries_conj (conj_besselC μ)]
      have : pseries (besselC (μ : ℂ)) (1 / 4 * z ^ 2) = 0 := hE
      rw [this, map_zero]
    rw [lommelPsi, e0, mul_zero, zero_im]

/-- **§10.21(i): for `ν ≥ 0` all zeros of `J′_ν` (in the cut plane) are real.** -/
theorem dlmf_10_21_i_real_Jd {ν : ℝ} (hν : 0 ≤ ν) {z : ℂ} (hz : z ∈ slitPlane)
    (h : deriv (besselJ ν) z = 0) : z.im = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [deriv_besselJ _ hz, besselJ1, half_cpow_sub_one hz0, besselE_eq_qser, qser, qser1] at h
  set a0 := pseries (besselC (ν : ℂ)) (1 / 4 * z ^ 2)
  set a1 := pseries (pshift (besselC (ν : ℂ))) (1 / 4 * z ^ 2)
  have hc : (1 / 2 * z) ^ (ν : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exfalso; exact hz0 (by simpa using h)
  -- `2νa₀ + z²a₁ = 0`
  have key : 2 * ν * a0 + z ^ 2 * a1 = 0 := by
    have : (1 / 2 * z) ^ (ν : ℂ) * ((2 * ν * a0 + z ^ 2 * a1) / (2 * z)) = 0 := by
      rw [← h]; field_simp
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hc
    · rcases div_eq_zero_iff.1 h1 with h2 | h2
      · exact h2
      · exfalso; exact hz0 (by simpa using h2)
  by_contra him
  rcases eq_or_ne z.re 0 with hre | hre
  · set y := z.im
    have hzI : z = (y : ℂ) * I := by apply Complex.ext <;> simp [hre, y]
    have hA0 : a0 = ((∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
      simp only [a0]; rw [hzI, besselE_imag_eq]
    have hA1 : a1 = -((∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + 1 + k + 1)) : ℝ) : ℂ) := by
      simp only [a1]
      rw [show pshift (besselC (ν : ℂ)) = fun k => -besselC ((ν + 1 : ℝ) : ℂ) k by
        funext k; rw [pshift_besselC]; push_cast; rfl, pseries_neg, hzI, besselE_imag_eq]
    have hp0 := besselE_imag_pos (by linarith : (-1 : ℝ) < ν) y
    have hp1 := besselE_imag_pos (by linarith : (-1 : ℝ) < ν + 1) y
    have hy : 0 < y ^ 2 := by positivity
    rw [hA0, hA1, hzI] at key
    have hreal : ((2 * ν * (∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1))) +
        y ^ 2 * (∑' k : ℕ, (y ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + 1 + k + 1))) : ℝ) : ℂ) = 0 := by
      rw [← key]; push_cast; ring_nf; rw [I_sq]; ring
    rw [ofReal_eq_zero] at hreal
    nlinarith [mul_nonneg hν hp0.le]
  · refine lommel_false (by linarith : (-1 : ℝ) < ν) hre him ?_
    have e0 : pseries (besselC (ν : ℂ)) (1 / 4 * (conj z * 1) ^ 2) = conj a0 := by
      rw [mul_one, show 1 / 4 * (conj z) ^ 2 = conj (1 / 4 * z ^ 2) by simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat],
        pseries_conj (conj_besselC ν)]
    rw [lommelPsi, e0, mul_one]
    have : z ^ 2 * a1 * conj a0 = (((-2 * ν * normSq a0) : ℝ) : ℂ) := by
      rw [show z ^ 2 * a1 = -(2 * ν * a0) by linear_combination key,
        show (((-2 * ν * normSq a0) : ℝ) : ℂ) = -2 * ν * (a0 * conj a0) by
          rw [Complex.mul_conj]; push_cast; ring]
      ring
    rw [this, ofReal_im]

end Azurite.DLMF
