/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section11Coeff
public import Azurite.Texts.DLMF.Chapter11.Section11Contour
public import Azurite.Texts.DLMF.Chapter11.Section11PL
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

/-!
# DLMF 11.11.8, 11.11.10, 11.11.14: `𝐀_{±ν}(λν)` for large `ν`

In both cases the integrand of 11.10.4 is `e^{−sνW(t)}`, `W = t + ℓ sinh t`, `ℓ = sλ`, `s = ±1` (`𝐀_{sν}(λν)`).

* Real `ν` (`exists_anger_real_expansion`): repeated integration by parts, `∫₀^∞ e^{−νW}dt = ∑_{j<n} f_j/ν^{j+1} + O(ν^{−n})`, `f_j = (d/dW)^j(dt/dW)` at `0`, so
  that `f_{2k} = (2k)!a_k(ℓ)`, `f_{2k+1} = 0`.
* Boundedness on one ray `ph ν = −b`, `½π < b < π`, by polygonal paths on which `ℜ(sνW) ≥ 0`: `0 → iy₁ → iy₁ + ∞` for `s = 1` (`anger_ray_pos`),
  `0 → iy₁ → x + ½πi → ∞ + ½πi` for `s = −1` (`anger_ray_neg`).
* Interpolation (`IsLogExp.extend`), in `Section11LargeMain.lean`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-! ### The integrand -/

/-- `ℜ(e^Lz)`. -/
theorem re_cexp_mul (L z : ℂ) : (cexp L * z).re = Real.exp L.re * (z.re * Real.cos L.im - z.im * Real.sin L.im) := by
  rw [mul_re, Complex.exp_re, Complex.exp_im]; ring

/-- `|e^{−sν(t + ℓ sinh t)}|`, `ν = e^L`, `t = x + iy`. -/
theorem norm_angerInt_eq (s l : ℝ) (L : ℂ) (x y : ℝ) : ‖angerInt (s * cexp L) (l * s * cexp L) (x + y * I)‖ =
    Real.exp (-(Real.exp L.re * (s * (x + l * (Real.sinh x * Real.cos y)) * Real.cos L.im - s * (y + l * (Real.cosh x * Real.sin y)) * Real.sin L.im))) := by
  have e1 : sinh ((x : ℂ) + y * I) = ((Real.sinh x * Real.cos y : ℝ) : ℂ) + ((Real.cosh x * Real.sin y : ℝ) : ℂ) * I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have e2 : -(s * cexp L * ((x : ℂ) + y * I)) - l * s * cexp L * sinh ((x : ℂ) + y * I) =
      -(cexp L * (((s * (x + l * (Real.sinh x * Real.cos y)) : ℝ) : ℂ) + ((s * (y + l * (Real.cosh x * Real.sin y)) : ℝ) : ℂ) * I)) := by
    rw [e1]; push_cast; ring
  rw [angerInt, Complex.norm_exp, e2, neg_re, re_cexp_mul]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

/-! ### Real `ν` -/

theorem exists_eval_bound (p : MvPolynomial (Fin 2) ℂ) (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Fin 2 → ℂ, ‖v‖ ≤ R → ‖MvPolynomial.eval v p‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) R).exists_bound_of_continuousOn (MvPolynomial.continuous_eval p).continuousOn
  exact ⟨|B|, abs_nonneg _, fun v hv => (hB v (by simpa using hv)).trans (le_abs_self _)⟩

/-- Integration by parts for `ν ≥ 1`: `∫₀^∞ e^{−sν(x + ℓ sinh x)}dx = ∑_{j<n} f_j(0)/(sν)^{j+1} + O(ν^{−n})`. -/
theorem exists_anger_real_expansion {s l c : ℝ} (hs : s * s = 1) (hc : 0 < c) (h1 : ∀ x : ℝ, 0 ≤ x → c * Real.cosh x ≤ s * (1 + l * Real.cosh x))
    (h2 : ∀ x : ℝ, 0 ≤ x → c * x ≤ s * (x + l * Real.sinh x)) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℝ, 1 ≤ ν →
    ‖(∫ x in Ioi (0 : ℝ), angerInt (s * ν) (l * s * ν) x) - ∑ j ∈ Finset.range n, MvPolynomial.eval (angPt l 0) (angf j) / (s * ν) ^ (j + 1)‖ ≤ C / ν ^ n := by
  have hs1 : |s| = 1 := by have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
                           nlinarith [abs_nonneg s]
  have hs0 : (s : ℂ) ≠ 0 := by intro h; have : s = 0 := by exact_mod_cast h
                               rw [this] at hs; norm_num at hs
  -- `w′ ≠ 0`
  have hWn : ∀ x : ℝ, 0 ≤ x → c * Real.cosh x ≤ ‖angWp l x‖ := fun x hx => by
    have e : angWp l x = ((1 + l * Real.cosh x : ℝ) : ℂ) := by rw [angWp]; push_cast; ring
    rw [e, norm_real, Real.norm_eq_abs]
    calc _ ≤ |s * (1 + l * Real.cosh x)| := (h1 x hx).trans (le_abs_self _)
      _ = _ := by rw [abs_mul, hs1, one_mul]
  have hW0 : ∀ x : ℝ, 0 ≤ x → angWp l x ≠ 0 := fun x hx h => by
    have h3 := hWn x hx
    rw [h, norm_zero] at h3
    have := mul_pos hc (Real.cosh_pos x); linarith
  -- the point `(X, u)` stays bounded
  set R := max (|l| / c) (1 / c) with hR
  have hR0 : 0 ≤ R := le_max_of_le_left (by positivity)
  have hPt : ∀ x : ℝ, 0 ≤ x → ‖angPt l x‖ ≤ R := fun x hx => by
    have h3 := hWn x hx
    have h4 : 0 < c * Real.cosh x := mul_pos hc (Real.cosh_pos x)
    rw [pi_norm_le_iff_of_nonneg hR0]
    intro i
    fin_cases i
    · have e : angPt l x 0 = l * sinh x / angWp l x := rfl
      rw [Fin.zero_eta, e, norm_div, norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_sinh, norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 hx)]
      refine le_trans ?_ (le_max_left _ _)
      rw [div_le_div_iff₀ (h4.trans_le h3) hc]
      have h5 : Real.sinh x ≤ Real.cosh x := (Real.sinh_lt_cosh x).le
      calc |l| * Real.sinh x * c ≤ |l| * (c * Real.cosh x) := by rw [mul_assoc, mul_comm (Real.sinh x)]; gcongr
        _ ≤ _ := by gcongr
    · have e : angPt l x 1 = (angWp l x)⁻¹ := rfl
      rw [Fin.mk_one, e, norm_inv]
      refine le_trans ?_ (le_max_right _ _)
      rw [one_div]
      exact inv_anti₀ hc (le_trans (by nlinarith [Real.one_le_cosh x]) h3)
  obtain ⟨Bg, hBg0, hBg⟩ := exists_eval_bound (angg n) R
  choose Bf hBf0 hBf using fun j => exists_eval_bound (angf j) R
  refine ⟨Bg / c, by positivity, fun ν hν => ?_⟩
  have hν0 : 0 < ν := by linarith
  set N : ℂ := s * ν with hN
  have hN0 : N ≠ 0 := mul_ne_zero hs0 (ofReal_ne_zero.2 hν0.ne')
  have hNn : ‖N‖ = ν := by rw [hN, norm_mul, norm_real, norm_real, Real.norm_eq_abs, hs1, one_mul, Real.norm_of_nonneg hν0.le]
  have hEn : ∀ x : ℝ, 0 ≤ x → ‖angerInt N (l * s * ν) x‖ ≤ Real.exp (-c * x) := fun x hx => by
    have h3 := norm_angerInt_eq s l (Real.log ν : ℂ) x 0
    rw [← ofReal_exp, Real.exp_log hν0] at h3
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_re, ofReal_im, Real.exp_log hν0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero] at h3
    rw [hN, h3, Real.exp_le_exp]
    nlinarith [h2 x hx, mul_nonneg hc.le hx]
  -- the primitive
  set P : ℝ → ℂ := fun x => -(angerInt N (l * s * ν) x * ∑ j ∈ Finset.range n, MvPolynomial.eval (angPt l x) (angf j) / N ^ (j + 1)) with hP
  have hdE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => angerInt N (l * s * ν) x) (angerInt N (l * s * ν) x * (-(N * angWp l x))) x := fun x => by
    have h3 : HasDerivAt (fun t : ℂ => angerInt N (l * s * ν) t) (angerInt N (l * s * ν) x * (-(N * angWp l x))) (x : ℂ) := by
      have h4 := ((((hasDerivAt_id (x : ℂ)).const_mul N).neg).sub ((Complex.hasDerivAt_sinh (x : ℂ)).const_mul (l * s * ν : ℂ))).cexp
      refine h4.congr_deriv ?_
      simp only [angerInt, id, angWp, hN, Pi.neg_apply, Pi.sub_apply]
      ring
    exact h3.comp_ofReal
  have hdS : ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range m, MvPolynomial.eval (angPt l x) (angf j) / N ^ (j + 1))
      (∑ j ∈ Finset.range m, angWp l x * MvPolynomial.eval (angPt l x) (angf (j + 1)) / N ^ (j + 1)) x := fun m x hx => by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((hasDerivAt_eval_angPt (hW0 x hx) (angf j)).comp_ofReal).div_const _
  have htel : ∀ m : ℕ, ∀ v : ℕ → ℂ, N * ∑ j ∈ Finset.range m, v j / N ^ (j + 1) - ∑ j ∈ Finset.range m, v (j + 1) / N ^ (j + 1) = v 0 - v m / N ^ m := fun m v => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have : N * (v m / N ^ (m + 1)) = v m / N ^ m := by rw [pow_succ]; field_simp
      linear_combination ih + this
  have hdP : ∀ x : ℝ, 0 ≤ x → HasDerivAt P (angerInt N (l * s * ν) x - angerInt N (l * s * ν) x * MvPolynomial.eval (angPt l x) (angg n) / N ^ n) x := fun x hx => by
    refine ((hdE x).mul (hdS n x hx)).neg.congr_deriv ?_
    have h3 := htel n fun j => MvPolynomial.eval (angPt l x) (angf j)
    have hu : angWp l x * MvPolynomial.eval (angPt l x) (MvPolynomial.X 1) = 1 := by
      rw [MvPolynomial.eval_X]; exact mul_inv_cancel₀ (hW0 x hx)
    have h4 : angWp l x * MvPolynomial.eval (angPt l x) (angf 0) = 1 := hu
    have h5 : angWp l x * MvPolynomial.eval (angPt l x) (angf n) = MvPolynomial.eval (angPt l x) (angg n) := by rw [angf_eq, map_mul, ← mul_assoc, hu, one_mul]
    have h6 : ∑ j ∈ Finset.range n, angWp l x * MvPolynomial.eval (angPt l x) (angf (j + 1)) / N ^ (j + 1) =
        angWp l x * ∑ j ∈ Finset.range n, MvPolynomial.eval (angPt l x) (angf (j + 1)) / N ^ (j + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h6]
    linear_combination (angerInt N (l * s * ν) x * angWp l x) * h3 + (angerInt N (l * s * ν) x) * h4 - (angerInt N (l * s * ν) x / N ^ n) * h5
  have hexpi : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) := by simpa using integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0
  have hEi : IntegrableOn (fun x : ℝ => angerInt N (l * s * ν) x) (Ioi 0) :=
    hexpi.mono' (continuous_angerInt_comp _ _ continuous_ofReal).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => hEn x (le_of_lt hx)))
  have hGb : ∀ x ∈ Ioi (0 : ℝ), ‖angerInt N (l * s * ν) x * MvPolynomial.eval (angPt l x) (angg n)‖ ≤ Bg * Real.exp (-c * x) := fun x hx => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hBg _ (hPt x (le_of_lt hx))) (hEn x (le_of_lt hx)) (norm_nonneg _) hBg0
  have hGi : IntegrableOn (fun x : ℝ => angerInt N (l * s * ν) x * MvPolynomial.eval (angPt l x) (angg n)) (Ioi 0) := by
    refine (hexpi.const_mul Bg).mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hGb))
    exact (continuous_angerInt_comp _ _ continuous_ofReal).continuousOn.mul fun x hx =>
      ((hasDerivAt_eval_angPt (hW0 x (le_of_lt hx)) (angg n)).comp_ofReal).continuousAt.continuousWithinAt
  have hlim : Tendsto P atTop (𝓝 0) := by
    set K := ∑ j ∈ Finset.range n, Bf j / ν ^ (j + 1)
    have h3 : Tendsto (fun x : ℝ => Real.exp (-c * x) * K) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)
      simpa using this.mul_const K
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun x hx => ?_) h3
    simp only [hP]
    rw [norm_neg, norm_mul]
    refine mul_le_mul (hEn x hx) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _) (Real.exp_pos _).le
    rw [norm_div, norm_pow, hNn]
    gcongr
    exact hBf j _ (hPt x hx)
  have hint : IntegrableOn (fun x : ℝ => angerInt N (l * s * ν) x - angerInt N (l * s * ν) x * MvPolynomial.eval (angPt l x) (angg n) / N ^ n) (Ioi 0) :=
    hEi.sub (hGi.div_const _)
  have h7 := integral_Ioi_of_hasDerivAt_of_tendsto (hdP 0 le_rfl).continuousAt.continuousWithinAt (fun x hx => hdP x (le_of_lt hx)) hint hlim
  rw [integral_sub hEi (hGi.div_const _), integral_div] at h7
  have hP0 : P 0 = -∑ j ∈ Finset.range n, MvPolynomial.eval (angPt l 0) (angf j) / N ^ (j + 1) := by simp [hP, angerInt]
  have h8 : (∫ x in Ioi (0 : ℝ), angerInt N (l * s * ν) x) - ∑ j ∈ Finset.range n, MvPolynomial.eval (angPt l 0) (angf j) / N ^ (j + 1) =
      (∫ x in Ioi (0 : ℝ), angerInt N (l * s * ν) x * MvPolynomial.eval (angPt l x) (angg n)) / N ^ n := by
    rw [hP0] at h7; linear_combination h7
  rw [h8, norm_div, norm_pow, hNn]
  gcongr
  refine (norm_integral_le_of_norm_le (hexpi.const_mul Bg) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hGb))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0) 0]
  simp; ring

/-! ### Bounds on one ray -/

theorem norm_prim_sub_le {ν ζ : ℂ} {G : ℂ → ℂ} (hG : ∀ t, HasDerivAt G (angerInt ν ζ t) t) (p d : ℂ) {X : ℝ} (hX : 0 ≤ X)
    (hb : ∀ u : ℝ, 0 ≤ u → u ≤ X → ‖angerInt ν ζ (p + u * d)‖ ≤ 1) : ‖G (p + X * d) - G p‖ ≤ ‖d‖ * X := by
  have h := integral_segment_primitive (differentiable_angerInt ν ζ).continuous hG p d 0 X
  rw [ofReal_zero, zero_mul, add_zero] at h
  rw [← h]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖d‖) fun u hu => ?_).trans (by rw [sub_zero, abs_of_nonneg hX])
  rw [uIoc_of_le hX] at hu
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb u hu.1.le hu.2)

theorem norm_ray_le {ν ζ p : ℂ} {c : ℝ} (hc : 0 < c) (hb : ∀ x : ℝ, 0 ≤ x → ‖angerInt ν ζ (p + x)‖ ≤ Real.exp (-c * x)) :
    ‖∫ x in Ioi (0 : ℝ), angerInt ν ζ (p + x)‖ ≤ 1 / c := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0
  refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => hb x (le_of_lt hx)))).trans (le_of_eq ?_)
  rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]; simp

theorem norm_le_of_pi_mul {A : ℂ} {K : ℝ} (h : ‖(π : ℂ) * A‖ ≤ K) : ‖A‖ ≤ K := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h
  nlinarith [Real.pi_gt_three, norm_nonneg A]

theorem cexp_add_log {lam : ℝ} (hlam : 0 < lam) (L : ℂ) : cexp (L + (Real.log lam : ℝ)) = lam * cexp L := by
  rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hlam, mul_comm]

/-- `s = 1`, the ray `ph ν = −b`, `½π < b < π`. -/
theorem anger_ray_pos {lam b y M : ℝ} (hlam : 0 < lam) (hb1 : π / 2 < b) (hb2 : b < π) (hy1 : π / 2 < y) (hy2 : y < π)
    (hM : ∀ x : ℝ, 0 ≤ x → x + lam * (Real.sinh x * Real.cos y) ≤ M) (hMb : -Real.cos b * M ≤ Real.sin b * y) :
    ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖angerAL (cexp L) (L + (Real.log lam : ℝ))‖ ≤ K := by
  have hπ := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb2
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy2
  have hcb : Real.cos b ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hb1.le (by linarith)
  set c := Real.sin b * (lam * Real.sin y) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨‖I‖ * y + 1 / c, fun L hL him => norm_le_of_pi_mul ?_⟩
  have hr : 1 ≤ Real.exp L.re := Real.one_le_exp hL
  have hw : (L + (Real.log lam : ℝ)).im = -b := by rw [add_im, ofReal_im, add_zero, him]
  obtain ⟨G, hG⟩ := exists_angerPrim (cexp L) (cexp (L + (Real.log lam : ℝ)))
  have hn : ∀ x u : ℝ, ‖angerInt (cexp L) (cexp (L + (Real.log lam : ℝ))) (x + u * I)‖ =
      Real.exp (-(Real.exp L.re * ((x + lam * (Real.sinh x * Real.cos u)) * Real.cos b + (u + lam * (Real.cosh x * Real.sin u)) * Real.sin b))) := fun x u => by
    have h := norm_angerInt_eq 1 lam L x u
    rw [ofReal_one, one_mul, mul_one, ← cexp_add_log hlam] at h
    rw [h, him, Real.cos_neg, Real.sin_neg]; congr 1; ring
  rw [angerAL_eq_path hG (p := y * I) (by simp) (by
    rw [hw, abs_lt]; simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero]; constructor <;> linarith)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_ray_le hc0 fun x hx => ?_))
  · have h := norm_prim_sub_le hG 0 I (X := y) (by linarith) fun u h0 h1 => by
      have h2 := hn 0 u
      rw [ofReal_zero] at h2
      rw [h2, Real.exp_le_one_iff, Real.sinh_zero, Real.cosh_zero]
      have h3 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      have : 0 ≤ Real.exp L.re * ((0 + lam * (0 * Real.cos u)) * Real.cos b + (u + lam * (1 * Real.sin u)) * Real.sin b) := by
        rw [zero_mul, mul_zero, add_zero, zero_mul, zero_add]; positivity
      linarith
    rwa [zero_add] at h
  · rw [add_comm (y * I : ℂ), hn, Real.exp_le_exp]
    have h1 := hM x hx
    have h2 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have h3 : x ≤ Real.cosh x := (Real.self_le_sinh_iff.2 hx).trans (Real.sinh_lt_cosh x).le
    have h4 : -Real.cos b * (x + lam * (Real.sinh x * Real.cos y)) ≤ -Real.cos b * M := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h5 : c * x ≤ (x + lam * (Real.sinh x * Real.cos y)) * Real.cos b + (y + lam * (Real.cosh x * Real.sin y)) * Real.sin b := by
      have h6 : c * x ≤ c * Real.cosh x := by gcongr
      have e : lam * (Real.cosh x * Real.sin y) * Real.sin b = c * Real.cosh x := by rw [hc]; ring
      nlinarith
    have h7 : 0 ≤ c * x := by positivity
    nlinarith

/-- Monotonicity from a nonnegative derivative on `[0, X]`. -/
theorem le_of_deriv_nonneg_Icc {f f' : ℝ → ℝ} {X : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h : ∀ x, 0 ≤ x → x ≤ X → 0 ≤ f' x) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ X) :
    f 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 X) (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]; exact h x hx.1.le hx.2.le
  exact hm ⟨le_rfl, h0.trans h1⟩ ⟨h0, h1⟩ h0

/-- `s = −1`, the ray `ph ν = −b`, `½π < b < π`; for `λ = 1` with `y = 0`. The exponent is at least `c·cosh ℜt` on the last part of the path. -/
theorem anger_neg_path {lam b y : ℝ} (hb1 : π / 2 < b) (hb2 : b < π) (hy0 : 0 ≤ y) (hy1 : y < π / 2) (hly : 1 ≤ lam * Real.cos y)
    (hε : (lam * Real.cos y - 1) * (π / 2) ≤ Real.sin b * (lam * Real.sin y - y)) :
    (∀ u : ℝ, 0 ≤ u → u ≤ y → 0 ≤ (lam * Real.sin u - u) * Real.sin b) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ π / 2 - y → 0 ≤ (lam * (Real.sinh x * Real.cos (y + x)) - x) * Real.cos b + (lam * (Real.cosh x * Real.sin (y + x)) - (y + x)) * Real.sin b) ∧
    (∀ x : ℝ, 0 ≤ x → -Real.cos b * x ≤ (lam * (Real.sinh (π / 2 - y + x) * Real.cos (π / 2)) - (π / 2 - y + x)) * Real.cos b +
      (lam * (Real.cosh (π / 2 - y + x) * Real.sin (π / 2)) - π / 2) * Real.sin b) := by
  have hπ := Real.pi_pos
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb2
  have hsb1 : Real.sin b ≤ 1 := Real.sin_le_one b
  have hcb : Real.cos b ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hb1.le (by linarith)
  have hcb1 : -1 ≤ Real.cos b := Real.neg_one_le_cos b
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  have hlam : 0 < lam := by by_contra h; push Not at h; nlinarith
  have hg : 0 ≤ lam * Real.sin y - y := by
    have h1 : 0 ≤ (lam * Real.cos y - 1) * (π / 2) := mul_nonneg (by linarith) (by positivity)
    by_contra h; push Not at h; nlinarith
  -- the diagonal
  have hA : ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 - y → Real.sinh x * Real.cos (y + x) ≤ x * Real.cos y := fun x h0 h1 => by
    have hin : ∀ x : ℝ, HasDerivAt (fun x => y + x) 1 x := fun x => by simpa using (hasDerivAt_id x).const_add y
    have d1 : ∀ x : ℝ, HasDerivAt (fun x => Real.cos y - (Real.cosh x * Real.cos (y + x) - Real.sinh x * Real.sin (y + x))) (2 * (Real.cosh x * Real.sin (y + x))) x := fun x => by
      refine ((((Real.hasDerivAt_cosh x).mul (hin x).cos).sub ((Real.hasDerivAt_sinh x).mul (hin x).sin)).const_sub _).congr_deriv (by ring)
    have d2 : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cos y - Real.sinh x * Real.cos (y + x)) (Real.cos y - (Real.cosh x * Real.cos (y + x) - Real.sinh x * Real.sin (y + x))) x := fun x => by
      refine (((hasDerivAt_id x).mul_const _).sub ((Real.hasDerivAt_sinh x).mul (hin x).cos)).congr_deriv (by ring)
    have h2 : ∀ x, 0 ≤ x → x ≤ π / 2 - y → 0 ≤ Real.cos y - (Real.cosh x * Real.cos (y + x) - Real.sinh x * Real.sin (y + x)) := fun x h0 h1 => by
      have := le_of_deriv_nonneg_Icc d1 (X := π / 2 - y) (fun x h0 h1 => by
        have : 0 ≤ Real.sin (y + x) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have := Real.cosh_pos x
        positivity) h0 h1
      simpa using this
    have := le_of_deriv_nonneg_Icc d2 h2 h0 h1
    simp at this; linarith
  have hB : ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 - y → lam * Real.sin y - y ≤ lam * (Real.cosh x * Real.sin (y + x)) - (y + x) := fun x h0 h1 => by
    have hin : ∀ x : ℝ, HasDerivAt (fun x => y + x) 1 x := fun x => by simpa using (hasDerivAt_id x).const_add y
    have d1 : ∀ x : ℝ, HasDerivAt (fun x => Real.sinh x * Real.sin (y + x) + Real.cosh x * Real.cos (y + x)) (2 * (Real.sinh x * Real.cos (y + x))) x := fun x =>
      (((Real.hasDerivAt_sinh x).mul (hin x).sin).add ((Real.hasDerivAt_cosh x).mul (hin x).cos)).congr_deriv (by ring)
    have d2 : ∀ x : ℝ, HasDerivAt (fun x => lam * (Real.cosh x * Real.sin (y + x)) - (y + x)) (lam * (Real.sinh x * Real.sin (y + x) + Real.cosh x * Real.cos (y + x)) - 1) x := fun x =>
      ((((Real.hasDerivAt_cosh x).mul (hin x).sin).const_mul lam).sub (hin x)).congr_deriv (by ring)
    have h2 : ∀ x, 0 ≤ x → x ≤ π / 2 - y → 0 ≤ lam * (Real.sinh x * Real.sin (y + x) + Real.cosh x * Real.cos (y + x)) - 1 := fun x h0 h1 => by
      have := le_of_deriv_nonneg_Icc d1 (X := π / 2 - y) (fun x h0 h1 => by
        have h3 : 0 ≤ Real.cos (y + x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        have h4 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 h0
        positivity) h0 h1
      simp at this
      nlinarith [mul_le_mul_of_nonneg_left this hlam.le]
    have := le_of_deriv_nonneg_Icc d2 h2 h0 h1
    simpa using this
  have hgb := mul_le_mul_of_nonneg_left (Real.sin_le_one b) hg
  refine ⟨fun u h0 h1 => ?_, fun x h0 h1 => ?_, fun x h0 => ?_⟩
  · refine mul_nonneg ?_ hsb.le
    -- `λ sin u ≥ λu cos u ≥ λu cos y ≥ u`
    have h2 : u * Real.cos u ≤ Real.sin u := by
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp
      · have h5 := Real.le_tan h.le (by linarith)
        rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)] at h5
    have h3 : Real.cos y ≤ Real.cos u := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    have h4 : lam * (u * Real.cos y) ≤ lam * Real.sin u := by gcongr; exact (mul_le_mul_of_nonneg_left h3 h0).trans h2
    nlinarith
  · have h2 := hA x h0 h1
    have h3 := hB x h0 h1
    have h4 : lam * (Real.sinh x * Real.cos (y + x)) - x ≤ (lam * Real.cos y - 1) * (π / 2) := by
      have h5 : lam * (Real.sinh x * Real.cos (y + x)) ≤ lam * (x * Real.cos y) := by gcongr
      have h6 : (lam * Real.cos y - 1) * x ≤ (lam * Real.cos y - 1) * (π / 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have h7 : Real.sin b * (lam * Real.sin y - y) ≤ (lam * (Real.cosh x * Real.sin (y + x)) - (y + x)) * Real.sin b := by rw [mul_comm]; gcongr
    have h8 : 0 ≤ (lam * Real.cos y - 1) * (π / 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_zero, mul_one, zero_sub]
    have h2 := hB (π / 2 - y) (by linarith) le_rfl
    rw [show y + (π / 2 - y) = π / 2 by ring, Real.sin_pi_div_two, mul_one] at h2
    have h3 : Real.cosh (π / 2 - y) ≤ Real.cosh (π / 2 - y + x) := Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    have h4 : 0 ≤ (lam * Real.cosh (π / 2 - y + x) - π / 2) * Real.sin b := mul_nonneg (by nlinarith) hsb.le
    nlinarith

theorem anger_ray_neg {lam b y : ℝ} (hlam : 0 < lam) (hb1 : π / 2 < b) (hb2 : b < π) (hy0 : 0 ≤ y) (hy1 : y < π / 2) (hly : 1 ≤ lam * Real.cos y)
    (hε : (lam * Real.cos y - 1) * (π / 2) ≤ Real.sin b * (lam * Real.sin y - y)) :
    ∃ K : ℝ, ∀ L : ℂ, 0 ≤ L.re → L.im = -b → ‖angerAL (-cexp L) (L + (Real.log lam : ℝ))‖ ≤ K := by
  have hπ := Real.pi_pos
  have hcb : Real.cos b < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hb1 (by linarith)
  obtain ⟨p1, p2, p3⟩ := anger_neg_path hb1 hb2 hy0 hy1 hly hε
  set X := π / 2 - y with hX
  have hX0 : 0 ≤ X := by linarith
  refine ⟨‖1 + I‖ * X + ‖I‖ * y + 1 / (-Real.cos b), fun L hL him => norm_le_of_pi_mul ?_⟩
  have hr : 1 ≤ Real.exp L.re := Real.one_le_exp hL
  have hw : (L + (Real.log lam : ℝ)).im = -b := by rw [add_im, ofReal_im, add_zero, him]
  obtain ⟨G, hG⟩ := exists_angerPrim (-cexp L) (cexp (L + (Real.log lam : ℝ)))
  have hn : ∀ x u : ℝ, ‖angerInt (-cexp L) (cexp (L + (Real.log lam : ℝ))) (x + u * I)‖ =
      Real.exp (-(Real.exp L.re * ((lam * (Real.sinh x * Real.cos u) - x) * Real.cos b + (lam * (Real.cosh x * Real.sin u) - u) * Real.sin b))) := fun x u => by
    have h := norm_angerInt_eq (-1) (-lam) L x u
    rw [show ((-lam : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = lam by push_cast; ring, ← cexp_add_log hlam, show ((-1 : ℝ) : ℂ) * cexp L = -cexp L by push_cast; ring] at h
    rw [h, him, Real.cos_neg, Real.sin_neg]; congr 1; ring
  have hle : ∀ x u : ℝ, 0 ≤ (lam * (Real.sinh x * Real.cos u) - x) * Real.cos b + (lam * (Real.cosh x * Real.sin u) - u) * Real.sin b →
      ‖angerInt (-cexp L) (cexp (L + (Real.log lam : ℝ))) (x + u * I)‖ ≤ 1 := fun x u h => by
    rw [hn, Real.exp_le_one_iff]; nlinarith
  rw [angerAL_eq_path hG (p := y * I + X * (1 + I)) (by simp [hX0]) (by
    rw [hw, abs_lt]
    have : (y * I + X * (1 + I) : ℂ).im = π / 2 := by simp [hX]
    rw [this]; constructor <;> linarith)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_ray_le (by linarith) fun x hx => ?_))
  · have h1 := norm_prim_sub_le hG 0 I hy0 fun u h0 h1 => by
      have := hle 0 u (by simpa using p1 u h0 h1)
      rwa [ofReal_zero] at this
    have h2 := norm_prim_sub_le hG (y * I) (1 + I) hX0 fun u h0 h1 => by
      have := hle u (y + u) (p2 u h0 h1)
      rwa [show (u : ℂ) + ((y + u : ℝ) : ℂ) * I = y * I + u * (1 + I) by push_cast; ring] at this
    rw [zero_add] at h1
    calc _ = ‖(G (y * I + X * (1 + I)) - G (y * I)) + (G (y * I) - G 0)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)
  · have e : (y * I + X * (1 + I) + x : ℂ) = ((X + x : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by rw [hX]; push_cast; ring
    rw [e, hn, Real.exp_le_exp, neg_neg]
    have h1 := p3 x hx
    have h2 : 0 ≤ -Real.cos b * x := mul_nonneg (by linarith) hx
    nlinarith

end Azurite.DLMF
