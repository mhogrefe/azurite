/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.GammaComplexStirling
public import Azurite.Theory.Transcendental.GammaNearZero
public import Azurite.Texts.DLMF.Chapter5.Section9PsiEuler

@[expose] public section

/-!
# The complex gamma function next to short numbers

Where a part of `Γ(a + ib)` is extremely close to a number with a short binary expansion, an enclosure with a small relative error does not
decide its rounding, and the difference itself has to be enclosed.  This happens for a tiny `b` next to the real axis at the integers, and
next to the pole at `0`.  All the bounds come from Euler's integral `Γ(s) = ∫₀^∞ e^{−t} e^{(s−1) ln t} dt` (`gamma_eq_integral_eulerF`).

* `re_gamma_nat_add`: `(n−1)! (1 − 2(n+2)|b|) ≤ Re Γ(n + ib) < (n−1)!` for `b ≠ 0`.
* `norm_gamma_one_add_le`: `|Γ(1 + z) − 1 + γz| ≤ 192 |z|²` for `|z| ≤ 1/4`.
* `re_gamma_tiny`, `im_gamma_tiny`: with `Γ(z) = 1/z + h(z)`, `|Re h(z) + γ| ≤ 192 |z|` and `b/16 ≤ Im h(z) ≤ 76 b` for `b = Im z > 0`,
  `|z| ≤ 2^(−16)`.  The second one is relative to `b`, whatever the real part is: the imaginary part of `conj z (e^{z ln t} − 1)` is
  `b |z|² (ln t)²/2` up to `2 |b| |z|³ |ln t|³ e^{|z| |ln t|}` (`abs_im_conj_mul_exp_sub`), and `∫₀^∞ e^{−t} (ln t)² dt ≥ γ²`.
* `im_gamma_neg_one`, `im_gamma_neg_two`: the imaginary parts of `Γ(−1 + ib)` and `Γ(−2 + ib)` from the parts of `Γ(ib)`.
-/

namespace Azurite.CGamma

open Complex MeasureTheory Set
open scoped Real

/-! ### Powers of `max t t⁻¹` -/

/-- `max t t⁻¹`, so that `|ln t| = ln (bigT t)`. -/
noncomputable def bigT (t : ℝ) : ℝ := max t t⁻¹

theorem one_le_bigT {t : ℝ} (ht : 0 < t) : 1 ≤ bigT t := by
  unfold bigT
  rcases le_total 1 t with h | h
  · exact h.trans (le_max_left _ _)
  · exact ((one_le_inv₀ ht).mpr h).trans (le_max_right _ _)

theorem abs_log_eq {t : ℝ} (ht : 0 < t) : |Real.log t| = Real.log (bigT t) := by
  unfold bigT
  rcases le_total 1 t with h | h
  · rw [max_eq_left ((inv_le_one_of_one_le₀ h).trans h), abs_of_nonneg (Real.log_nonneg h)]
  · rw [max_eq_right (h.trans ((one_le_inv₀ ht).mpr h)), Real.log_inv, abs_of_nonpos (Real.log_nonpos ht.le h)]

theorem exp_mul_abs_log {t : ℝ} (ht : 0 < t) (c : ℝ) : Real.exp (c * |Real.log t|) = bigT t ^ c := by
  rw [abs_log_eq ht, Real.rpow_def_of_pos (lt_of_lt_of_le one_pos (one_le_bigT ht)), mul_comm]

theorem bigT_rpow_le {t : ℝ} (ht : 0 < t) (s : ℝ) : bigT t ^ s ≤ t ^ s + t ^ (-s) := by
  unfold bigT
  rcases le_total t⁻¹ t with h | h
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg ht.le (-s)]
  · rw [max_eq_right h, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]; linarith [Real.rpow_nonneg ht.le s]

theorem abs_log_le {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) : |Real.log t| ≤ bigT t ^ ε / ε := by
  rw [abs_log_eq ht]
  exact Real.log_le_rpow_div (le_trans zero_le_one (one_le_bigT ht)) hε

/-- `|ln t|^k e^{c |ln t|} ≤ 8^k (t^s + t^{−s})` with `s = k/8 + 1/4`, for `c ≤ 1/4`. -/
theorem abs_log_pow_mul_exp_le {t : ℝ} (ht : 0 < t) (k : ℕ) {c : ℝ} (hc : c ≤ 1 / 4) :
    |Real.log t| ^ k * Real.exp (c * |Real.log t|) ≤ 8 ^ k * (t ^ ((k : ℝ) / 8 + 1 / 4) + t ^ (-((k : ℝ) / 8 + 1 / 4))) := by
  have hT := one_le_bigT ht
  have hT0 : 0 < bigT t := lt_of_lt_of_le one_pos hT
  have h1 : |Real.log t| ≤ 8 * bigT t ^ (1 / 8 : ℝ) := by
    have := abs_log_le ht (ε := 1 / 8) (by norm_num)
    linarith
  have h2 : |Real.log t| ^ k ≤ 8 ^ k * bigT t ^ ((k : ℝ) / 8) := by
    calc |Real.log t| ^ k ≤ (8 * bigT t ^ (1 / 8 : ℝ)) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
      _ = 8 ^ k * bigT t ^ ((k : ℝ) / 8) := by
          rw [mul_pow, ← Real.rpow_natCast (bigT t ^ (1 / 8 : ℝ)), ← Real.rpow_mul hT0.le]
          congr 2; ring
  have h3 : Real.exp (c * |Real.log t|) ≤ bigT t ^ (1 / 4 : ℝ) := by
    rw [exp_mul_abs_log ht]
    exact Real.rpow_le_rpow_of_exponent_le hT hc
  calc |Real.log t| ^ k * Real.exp (c * |Real.log t|) ≤ (8 ^ k * bigT t ^ ((k : ℝ) / 8)) * bigT t ^ (1 / 4 : ℝ) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
    _ = 8 ^ k * bigT t ^ ((k : ℝ) / 8 + 1 / 4) := by rw [mul_assoc, ← Real.rpow_add hT0]
    _ ≤ 8 ^ k * (t ^ ((k : ℝ) / 8 + 1 / 4) + t ^ (-((k : ℝ) / 8 + 1 / 4))) :=
        mul_le_mul_of_nonneg_left (bigT_rpow_le ht _) (by positivity)

/-! ### The weights `e^{−t} t^s` -/

theorem integrableOn_weight {s : ℝ} (hs : -1 < s) : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ s) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := s + 1) (by linarith)
  simpa using this

theorem integral_weight {s : ℝ} (hs : -1 < s) : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ s = Real.Gamma (s + 1) := by
  rw [Real.Gamma_eq_integral (by linarith)]; simp

/-- `Γ ≤ 1` on `[1, 2]`. -/
theorem Gamma_le_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  rcases h2.eq_or_lt with rfl | h2
  · simp
  exact (Gamma_lt_one_of_mem_Ioo h1 h2).le

/-- `∫₀^∞ e^{−t} (t^s + t^{−s}) dt ≤ 1 + 1/(1 − s)` for `0 ≤ s < 1`. -/
theorem integral_weight2_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (t ^ s + t ^ (-s))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ s + t ^ (-s)) ≤ 1 + 1 / (1 - s) := by
  have h1 := integrableOn_weight (s := s) (by linarith)
  have h2 := integrableOn_weight (s := -s) (by linarith)
  have e : (fun t : ℝ => Real.exp (-t) * (t ^ s + t ^ (-s))) = fun t => Real.exp (-t) * t ^ s + Real.exp (-t) * t ^ (-s) := by
    funext t; ring
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_weight (by linarith), integral_weight (by linarith)]
  have g1 : Real.Gamma (s + 1) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have g2 : Real.Gamma (-s + 1) ≤ 1 / (1 - s) := by
    have h := Real.Gamma_add_one (s := -s + 1) (by linarith)
    have g3 : Real.Gamma (-s + 1 + 1) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
    rw [h] at g3
    rw [le_div_iff₀ (by linarith), show Real.Gamma (-s + 1) * (1 - s) = (-s + 1) * Real.Gamma (-s + 1) by ring]
    exact g3
  linarith

/-- A function dominated by `C e^{−t} (t^s + t^{−s})` on `(0, ∞)` is integrable, with an integral of at most `C (1 + 1/(1 − s))`. -/
theorem norm_integral_le_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ C * (Real.exp (-t) * (t ^ s + t ^ (-s)))) :
    IntegrableOn f (Ioi 0) ∧ ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ C * (1 + 1 / (1 - s)) := by
  obtain ⟨hi, hv⟩ := integral_weight2_le hs0 hs1
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖f t‖ ≤ C * (Real.exp (-t) * (t ^ s + t ^ (-s))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => h t ht)
  refine ⟨Integrable.mono' (hi.const_mul C) hm hae, ?_⟩
  calc ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ ∫ t in Ioi (0 : ℝ), C * (Real.exp (-t) * (t ^ s + t ^ (-s))) :=
        norm_integral_le_of_norm_le (hi.const_mul C) hae
    _ = C * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ s + t ^ (-s)) := integral_const_mul _ _
    _ ≤ C * (1 + 1 / (1 - s)) := mul_le_mul_of_nonneg_left hv hC

/-! ### The moments of `ln t` -/

/-- `M₂ = ∫₀^∞ e^{−t} (ln t)² dt`. -/
noncomputable def logMoment2 : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.log t ^ 2

/-- `e^{−t} |ln t|^k e^{c |ln t|}` is integrable for `k ≤ 5`, `c ≤ 1/4`, with integral at most `8^k (1 + 1/(1 − s))`, `s = k/8 + 1/4`. -/
theorem integral_log_pow_le (k : ℕ) (hk : k ≤ 5) {c : ℝ} (hc : c ≤ 1 / 4) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * (|Real.log t| ^ k * Real.exp (c * |Real.log t|))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (|Real.log t| ^ k * Real.exp (c * |Real.log t|))
        ≤ 8 ^ k * (1 + 1 / (1 - ((k : ℝ) / 8 + 1 / 4))) := by
  have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-t) * (|Real.log t| ^ k * Real.exp (c * |Real.log t|)))
      (volume.restrict (Ioi 0)) := by
    have : Measurable (fun t : ℝ => Real.exp (-t) * (|Real.log t| ^ k * Real.exp (c * |Real.log t|))) := by fun_prop
    exact this.aestronglyMeasurable
  obtain ⟨h1, h2⟩ := norm_integral_le_weight hm (C := 8 ^ k) (s := (k : ℝ) / 8 + 1 / 4) (by positivity) (by positivity) (by linarith)
    fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.exp (-t) * (|Real.log t| ^ k * Real.exp (c * |Real.log t|))
          ≤ Real.exp (-t) * (8 ^ k * (t ^ ((k : ℝ) / 8 + 1 / 4) + t ^ (-((k : ℝ) / 8 + 1 / 4)))) :=
            mul_le_mul_of_nonneg_left (abs_log_pow_mul_exp_le ht k hc) (Real.exp_pos _).le
        _ = _ := by ring
  exact ⟨h1, (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h2)⟩

theorem integrableOn_exp_mul_log_sq : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.log t ^ 2) (Ioi 0) := by
  have h := (integral_log_pow_le 2 (by norm_num) (c := 0) (by norm_num)).1
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

theorem integrableOn_exp_mul_log : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.log t) (Ioi 0) := by
  have h := (integral_log_pow_le 1 (by norm_num) (c := 0) (by norm_num)).1
  have hm : AEStronglyMeasurable (fun t : ℝ => Real.exp (-t) * Real.log t) (volume.restrict (Ioi 0)) := by
    have : Measurable (fun t : ℝ => Real.exp (-t) * Real.log t) := by fun_prop
    exact this.aestronglyMeasurable
  refine Integrable.mono' h hm (Filter.Eventually.of_forall fun t => ?_)
  simp [abs_of_pos (Real.exp_pos _)]

theorem logMoment2_le : logMoment2 ≤ 192 := by
  have h := (integral_log_pow_le 2 (by norm_num) (c := 0) (by norm_num)).2
  have e : (fun t : ℝ => Real.exp (-t) * (|Real.log t| ^ 2 * Real.exp (0 * |Real.log t|)))
      = fun t => Real.exp (-t) * Real.log t ^ 2 := by funext t; simp
  rw [e] at h
  unfold logMoment2
  norm_num at h ⊢
  linarith

/-- `γ² ≤ M₂`: the variance of `ln t` is nonnegative. -/
theorem sq_le_logMoment2 : Real.eulerMascheroniConstant ^ 2 ≤ logMoment2 := by
  set γ := Real.eulerMascheroniConstant
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.log t = -γ := by
    have := DLMF.dlmf_5_9_18_1
    linarith
  have h0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := integral_exp_neg_Ioi_zero
  have i0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
    have := integrableOn_weight (s := 0) (by norm_num)
    simpa using this
  have i1 := integrableOn_exp_mul_log
  have i2 := integrableOn_exp_mul_log_sq
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (Real.log t + γ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have e : (fun t : ℝ => Real.exp (-t) * (Real.log t + γ) ^ 2)
      = fun t => Real.exp (-t) * Real.log t ^ 2 + (2 * γ * (Real.exp (-t) * Real.log t) + γ ^ 2 * Real.exp (-t)) := by
    funext t; ring
  have i12 : IntegrableOn (fun t : ℝ => 2 * γ * (Real.exp (-t) * Real.log t) + γ ^ 2 * Real.exp (-t)) (Ioi 0) :=
    (i1.const_mul _).add (i0.const_mul _)
  rw [e, integral_add i2 i12, integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul, h1, h0] at hnn
  unfold logMoment2
  nlinarith

theorem quarter_le_logMoment2 : 1 / 4 ≤ logMoment2 := by
  have h := Real.one_half_lt_eulerMascheroniConstant
  have := sq_le_logMoment2
  nlinarith

theorem abs_log_sq_mul_exp_le {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : c ≤ 1 / 4) :
    |Real.log t| ^ 2 * Real.exp (c * |Real.log t|) ≤ 64 * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) := by
  have h := abs_log_pow_mul_exp_le ht 2 hc
  norm_num at h ⊢
  exact h

/-! ### Euler's integral -/

/-- The integrand of Euler's integral, `e^{−t} e^{(s−1) ln t}`. -/
noncomputable def eulerF (s : ℂ) (t : ℝ) : ℂ := ((Real.exp (-t) : ℝ) : ℂ) * cexp ((s - 1) * ((Real.log t : ℝ) : ℂ))

theorem eulerF_eq {s : ℂ} {t : ℝ} (ht : 0 < t) : eulerF s t = ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
  rw [eulerF, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le, mul_comm (s - 1)]

/-- **Euler's integral**, `Γ(s) = ∫₀^∞ e^{−t} e^{(s−1) ln t} dt` for `Re s > 0`. -/
theorem gamma_eq_integral_eulerF {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (eulerF s) (Ioi 0) ∧ Complex.Gamma s = ∫ t in Ioi (0 : ℝ), eulerF s t := by
  constructor
  · exact (Complex.GammaIntegral_convergent hs).congr_fun (fun t ht => (eulerF_eq ht).symm) measurableSet_Ioi
  · rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (eulerF_eq ht).symm

theorem re_eulerF (s : ℂ) (t : ℝ) :
    (eulerF s t).re = Real.exp (-t) * (Real.exp ((s.re - 1) * Real.log t) * Real.cos (s.im * Real.log t)) := by
  rw [eulerF, re_ofReal_mul, Complex.exp_re, re_mul_ofReal, im_mul_ofReal]
  simp

/-! ### Next to a positive integer -/

/-- `1 − cos u ≤ |u|`. -/
theorem one_sub_cos_le_abs (u : ℝ) : 1 - Real.cos u ≤ |u| := by
  rcases le_total |u| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have h2 : u ^ 2 ≤ 2 * |u| := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    linarith
  · linarith [Real.neg_one_le_cos u]

/-- The integrand of `Γ(σ) − Re Γ(σ + ib)`. -/
noncomputable def cosGap (σ b : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * (Real.exp ((σ - 1) * Real.log t) * (1 - Real.cos (b * Real.log t)))

theorem cosGap_nonneg (σ b t : ℝ) : 0 ≤ cosGap σ b t :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (b * Real.log t)]))

theorem gamma_sub_re_eq {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    IntegrableOn (cosGap σ b) (Ioi 0) ∧
      Real.Gamma σ - (Complex.Gamma ((σ : ℂ) + b * I)).re = ∫ t in Ioi (0 : ℝ), cosGap σ b t := by
  obtain ⟨i1, e1⟩ := gamma_eq_integral_eulerF (s := (σ : ℂ)) (by simpa using hσ)
  obtain ⟨i2, e2⟩ := gamma_eq_integral_eulerF (s := (σ : ℂ) + b * I) (by simpa using hσ)
  have r1 : Real.Gamma σ = ∫ t in Ioi (0 : ℝ), (eulerF σ t).re := by
    have h := integral_re i1
    simp only [RCLike.re_to_complex] at h
    rw [h, ← e1, Complex.Gamma_ofReal, ofReal_re]
  have r2 : (Complex.Gamma ((σ : ℂ) + b * I)).re = ∫ t in Ioi (0 : ℝ), (eulerF ((σ : ℂ) + b * I) t).re := by
    have h := integral_re i2
    simp only [RCLike.re_to_complex] at h
    rw [h, ← e2]
  have hpt : ∀ t, cosGap σ b t = (eulerF σ t).re - (eulerF ((σ : ℂ) + b * I) t).re := fun t => by
    rw [re_eulerF, re_eulerF, cosGap]
    simp
    ring
  have j1 : IntegrableOn (fun t => (eulerF σ t).re) (Ioi 0) := i1.re
  have j2 : IntegrableOn (fun t => (eulerF ((σ : ℂ) + b * I) t).re) (Ioi 0) := i2.re
  constructor
  · exact (j1.sub j2).congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi
  · rw [r1, r2, ← integral_sub j1 j2]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => (hpt t).symm

/-- `Re Γ(σ + ib) < Γ(σ)` for `b ≠ 0`. -/
theorem re_gamma_lt {σ : ℝ} (hσ : 0 < σ) {b : ℝ} (hb : b ≠ 0) : (Complex.Gamma ((σ : ℂ) + b * I)).re < Real.Gamma σ := by
  obtain ⟨hi, he⟩ := gamma_sub_re_eq hσ b
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hT : 1 < Real.exp (π / |b|) := Real.one_lt_exp_iff.mpr (by positivity)
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), cosGap σ b t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (cosGap_nonneg σ b)) hi]
    have hsub : Ioo 1 (Real.exp (π / |b|)) ⊆ Function.support (cosGap σ b) ∩ Ioi 0 := fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      have ht0 : 0 < t := lt_trans one_pos h1
      refine ⟨?_, ht0⟩
      have hl0 : 0 < Real.log t := Real.log_pos h1
      have hl1 : Real.log t < π / |b| := (Real.log_lt_iff_lt_exp ht0).mpr h2
      have hu : |b * Real.log t| < π := by
        rw [abs_mul, abs_of_pos hl0]
        rw [lt_div_iff₀ hb'] at hl1
        linarith [mul_comm (Real.log t) |b|]
      have hcos : Real.cos (b * Real.log t) ≠ 1 := fun h => by
        have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_lt.mp hu).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hu).2, Real.pi_pos])).mp h
        exact mul_ne_zero hb hl0.ne' this
      have hlt : 0 < 1 - Real.cos (b * Real.log t) := by
        have := lt_of_le_of_ne (Real.cos_le_one (b * Real.log t)) hcos
        linarith
      exact (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hlt)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  linarith

/-- `Γ(σ) − Re Γ(σ + ib) ≤ 2 |b| (Γ(σ + ½) + Γ(σ − ½))` for `σ > ½`. -/
theorem gamma_sub_re_le {σ : ℝ} (hσ : 1 / 2 < σ) (b : ℝ) :
    Real.Gamma σ - (Complex.Gamma ((σ : ℂ) + b * I)).re ≤ 2 * |b| * (Real.Gamma (σ + 1 / 2) + Real.Gamma (σ - 1 / 2)) := by
  obtain ⟨hi, he⟩ := gamma_sub_re_eq (by linarith) b
  rw [he]
  have w1 := integrableOn_weight (s := σ - 1 / 2) (by linarith)
  have w2 := integrableOn_weight (s := σ - 3 / 2) (by linarith)
  have w12 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (σ - 1 / 2) + Real.exp (-t) * t ^ (σ - 3 / 2)) (Ioi 0) := w1.add w2
  have hpt : ∀ t ∈ Ioi (0 : ℝ), cosGap σ b t
      ≤ 2 * |b| * (Real.exp (-t) * t ^ (σ - 1 / 2) + Real.exp (-t) * t ^ (σ - 3 / 2)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have h1 := one_sub_cos_le_abs (b * Real.log t)
    have h2 := abs_log_le ht' (ε := 1 / 2) (by norm_num)
    have h3 := bigT_rpow_le ht' (1 / 2)
    have e1 : Real.exp ((σ - 1) * Real.log t) = t ^ (σ - 1) := by rw [Real.rpow_def_of_pos ht', mul_comm]
    have e2 : t ^ (σ - 1) * t ^ (1 / 2 : ℝ) = t ^ (σ - 1 / 2) := by rw [← Real.rpow_add ht']; congr 1; ring
    have e3 : t ^ (σ - 1) * t ^ (-(1 / 2) : ℝ) = t ^ (σ - 3 / 2) := by rw [← Real.rpow_add ht']; congr 1; ring
    have hp : 0 ≤ t ^ (σ - 1) := Real.rpow_nonneg ht'.le _
    have hl : |Real.log t| ≤ 2 * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) := by linarith
    have hbl : 1 - Real.cos (b * Real.log t) ≤ 2 * |b| * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) := by
      rw [abs_mul] at h1
      nlinarith [abs_nonneg b, mul_le_mul_of_nonneg_left hl (abs_nonneg b)]
    unfold cosGap
    rw [e1]
    calc Real.exp (-t) * (t ^ (σ - 1) * (1 - Real.cos (b * Real.log t)))
        ≤ Real.exp (-t) * (t ^ (σ - 1) * (2 * |b| * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbl hp) (Real.exp_pos _).le
      _ = 2 * |b| * (Real.exp (-t) * t ^ (σ - 1 / 2) + Real.exp (-t) * t ^ (σ - 3 / 2)) := by rw [← e2, ← e3]; ring
  calc ∫ t in Ioi (0 : ℝ), cosGap σ b t
      ≤ ∫ t in Ioi (0 : ℝ), 2 * |b| * (Real.exp (-t) * t ^ (σ - 1 / 2) + Real.exp (-t) * t ^ (σ - 3 / 2)) :=
        setIntegral_mono_on hi (w12.const_mul _) measurableSet_Ioi hpt
    _ = 2 * |b| * (Real.Gamma (σ + 1 / 2) + Real.Gamma (σ - 1 / 2)) := by
        rw [integral_const_mul, integral_add w1 w2, integral_weight (by linarith), integral_weight (by linarith),
          show σ - 1 / 2 + 1 = σ + 1 / 2 by ring, show σ - 3 / 2 + 1 = σ - 1 / 2 by ring]

/-- **Next to a positive integer**: `(n−1)! (1 − 2(n+2)|b|) ≤ Re Γ(n + ib) < (n−1)!` for `b ≠ 0`. -/
theorem re_gamma_nat_add {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≠ 0) :
    (Complex.Gamma ((n : ℂ) + b * I)).re < ((n - 1).factorial : ℝ) ∧
      ((n - 1).factorial : ℝ) * (1 - 2 * ((n : ℝ) + 2) * |b|) ≤ (Complex.Gamma ((n : ℂ) + b * I)).re := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set σ : ℝ := ((m + 1 : ℕ) : ℝ) with hσ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hσm : σ = (m : ℝ) + 1 := by rw [hσ]; push_cast; ring
  have hΓ : Real.Gamma σ = (m.factorial : ℝ) := by rw [hσm]; exact Real.Gamma_nat_eq_factorial m
  have hc : ((m + 1 : ℕ) : ℂ) = (σ : ℂ) := by rw [hσ]; push_cast; ring
  rw [hc, show m + 1 - 1 = m by omega, ← hΓ]
  refine ⟨re_gamma_lt (by linarith) hb, ?_⟩
  have h := gamma_sub_re_le (σ := σ) (by linarith) b
  have hG : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  have h32 := Real.Gamma_three_div_two_lt_one
  have g1 : Real.Gamma (σ + 1 / 2) ≤ σ * Real.Gamma σ := by
    rw [← Real.Gamma_add_one (by linarith : σ ≠ 0)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have : σ = 1 := by rw [hσm, hm]; norm_num
      rw [this, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
      exact h32.le
    · have h2 : 2 ≤ σ := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (by linarith)
  have g2 : Real.Gamma (σ - 1 / 2) ≤ 2 * Real.Gamma σ := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · have : σ = 1 := by rw [hσm]; norm_num
        rw [this, Real.Gamma_one]
        have h12 := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
        rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num] at h12
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        linarith
      · have : σ = 2 := by rw [hσm]; norm_num
        rw [this, Real.Gamma_two, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
        linarith
    · have h3 : 3 ≤ σ := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have := Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr (by linarith : (2 : ℝ) ≤ σ - 1 / 2)) (mem_Ici.mpr (by linarith))
        (by linarith : σ - 1 / 2 ≤ σ)
      linarith
  have hb0 := abs_nonneg b
  have h4 : 2 * |b| * (Real.Gamma (σ + 1 / 2) + Real.Gamma (σ - 1 / 2)) ≤ 2 * |b| * ((σ + 2) * Real.Gamma σ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-! ### Next to the pole at `0` -/

theorem integrableOn_exp_neg : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  have := integrableOn_weight (s := 0) (by norm_num)
  simpa using this

/-- `Γ(1 + z) − 1 − zc = ∫₀^∞ e^{−t} (e^{z ln t} − 1 − z c') dt` in the two forms that are used: the pieces of the integral. -/
theorem gamma_one_add_pieces {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ))) (Ioi 0) ∧
      Complex.Gamma (1 + z) = ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) := by
  have hre : 0 < (1 + z).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
    simp only [add_re, one_re]
    linarith
  obtain ⟨iF, eF⟩ := gamma_eq_integral_eulerF hre
  have e : eulerF (1 + z) = fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) := by
    funext t; rw [eulerF, add_sub_cancel_left]
  rw [e] at iF eF
  exact ⟨iF, eF⟩

/-- **`|Γ(1 + z) − 1 + γz| ≤ 192 |z|²`** for `|z| ≤ 1/4`. -/
theorem norm_gamma_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖Complex.Gamma (1 + z) - 1 + Real.eulerMascheroniConstant * z‖ ≤ 192 * ‖z‖ ^ 2 := by
  set γ := Real.eulerMascheroniConstant
  obtain ⟨iF, eF⟩ := gamma_one_add_pieces hz
  have i0 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := integrableOn_exp_neg.ofReal
  have i1 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) * Real.log t : ℝ) : ℂ)) (Ioi 0) := integrableOn_exp_mul_log.ofReal
  have v0 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, integral_exp_neg_Ioi_zero, ofReal_one]
  have v1 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * Real.log t : ℝ) : ℂ) = -(γ : ℂ) := by
    rw [integral_complex_ofReal, ← ofReal_neg]
    congr 1
    have := DLMF.dlmf_5_9_18_1
    linarith
  have iA : IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ))
      (Ioi 0) := iF.sub i0
  have iB : IntegrableOn (fun t : ℝ => z * ((Real.exp (-t) * Real.log t : ℝ) : ℂ)) (Ioi 0) := i1.const_mul z
  have h3 : ∫ t in Ioi (0 : ℝ), (((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ)
      - z * ((Real.exp (-t) * Real.log t : ℝ) : ℂ)) = Complex.Gamma (1 + z) - 1 + γ * z := by
    rw [integral_sub iA iB, integral_sub iF i0, integral_const_mul, ← eF, v0, v1]
    ring
  have hpt : (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ)
      - z * ((Real.exp (-t) * Real.log t : ℝ) : ℂ))
      = fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1 - z * ((Real.log t : ℝ) : ℂ)) := by
    funext t; push_cast; ring
  rw [hpt] at h3
  rw [← h3]
  have hm : AEStronglyMeasurable (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1
      - z * ((Real.log t : ℝ) : ℂ))) (volume.restrict (Ioi 0)) := by
    have : Measurable (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1
        - z * ((Real.log t : ℝ) : ℂ))) := by fun_prop
    exact this.aestronglyMeasurable
  have hb := (norm_integral_le_weight hm (C := 64 * ‖z‖ ^ 2) (s := 1 / 2) (by positivity) (by norm_num) (by norm_num)
    fun t ht => by
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z * ((Real.log t : ℝ) : ℂ)) 2
      have h' : ‖cexp (z * ((Real.log t : ℝ) : ℂ)) - 1 - z * ((Real.log t : ℝ) : ℂ)‖
          ≤ (‖z‖ * |Real.log t|) ^ 2 * Real.exp (‖z‖ * |Real.log t|) := by
        have e : ‖z * ((Real.log t : ℝ) : ℂ)‖ = ‖z‖ * |Real.log t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [← e]
        simpa [Finset.sum_range_succ, sub_sub] using h
      have h2 := abs_log_sq_mul_exp_le ht hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-t) * ‖cexp (z * ((Real.log t : ℝ) : ℂ)) - 1 - z * ((Real.log t : ℝ) : ℂ)‖
          ≤ Real.exp (-t) * ((‖z‖ * |Real.log t|) ^ 2 * Real.exp (‖z‖ * |Real.log t|)) :=
            mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le
        _ = Real.exp (-t) * (‖z‖ ^ 2 * (|Real.log t| ^ 2 * Real.exp (‖z‖ * |Real.log t|))) := by ring
        _ ≤ Real.exp (-t) * (‖z‖ ^ 2 * (64 * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (Real.exp_pos _).le
        _ = 64 * ‖z‖ ^ 2 * (Real.exp (-t) * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ))) := by ring).2
  norm_num at hb ⊢
  linarith

theorem norm_le_of_mem_segment {z w : ℂ} (hw : w ∈ segment ℝ (z.re : ℂ) z) : ‖w‖ ≤ ‖z‖ := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hw
  have hre : (α • (z.re : ℂ) + β • z).re = z.re := by
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [← add_mul, hαβ, one_mul]
  have him : (α • (z.re : ℂ) + β • z).im = β * z.im := by
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero, zero_add]
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply, hre, him]
  have hβ1 : β ≤ 1 := by linarith
  nlinarith [mul_self_nonneg z.im, mul_nonneg hβ (sub_nonneg.mpr hβ1)]

/-- **The imaginary part of `conj z (e^{zℓ} − 1)`** is `b |z|² ℓ²/2` up to `2 |b| |z|³ |ℓ|³ e^{|z| |ℓ|}`, `b = Im z`: relative to `b`,
since `e^{wℓ} − 1 − wℓ − (wℓ)²/2` is real for a real `w`. -/
theorem abs_im_conj_mul_exp_sub (z : ℂ) (ℓ : ℝ) :
    |((starRingEnd ℂ) z * (cexp (z * (ℓ : ℂ)) - 1)).im - z.im * ‖z‖ ^ 2 * ℓ ^ 2 / 2|
      ≤ 2 * |z.im| * ‖z‖ ^ 3 * (|ℓ| ^ 3 * Real.exp (‖z‖ * |ℓ|)) := by
  set ρ : ℂ → ℂ := fun w => cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ) - (w * (ℓ : ℂ)) ^ 2 / 2 with hρ
  have hn : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hdec : (starRingEnd ℂ) z * (cexp (z * (ℓ : ℂ)) - 1)
      = ((‖z‖ ^ 2 * ℓ : ℝ) : ℂ) + ((‖z‖ ^ 2 * ℓ ^ 2 / 2 : ℝ) : ℂ) * z + (starRingEnd ℂ) z * ρ z := by
    simp only [hρ]
    push_cast
    linear_combination ((ℓ : ℂ) + z * (ℓ : ℂ) ^ 2 / 2) * hn
  have him : ((starRingEnd ℂ) z * (cexp (z * (ℓ : ℂ)) - 1)).im
      = z.im * ‖z‖ ^ 2 * ℓ ^ 2 / 2 + ((starRingEnd ℂ) z * ρ z).im := by
    rw [hdec, add_im, add_im, ofReal_im, im_ofReal_mul]
    ring
  rw [him, add_sub_cancel_left]
  have h1 : ((starRingEnd ℂ) z * ρ z).im = z.re * (ρ z).im - z.im * (ρ z).re := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hnorm : ∀ w : ℂ, ‖w * (ℓ : ℂ)‖ = ‖w‖ * |ℓ| := fun w => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hE2 : ∀ w : ℂ, ‖ρ w‖ ≤ (‖w‖ * |ℓ|) ^ 3 * Real.exp (‖w‖ * |ℓ|) := fun w => by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (w * (ℓ : ℂ)) 3
    rw [hnorm] at h
    have e : ρ w = cexp (w * (ℓ : ℂ)) - ∑ m ∈ Finset.range 3, (w * (ℓ : ℂ)) ^ m / (m.factorial : ℂ) := by
      simp only [hρ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [e]; exact h
  have hE1 : ∀ w : ℂ, ‖cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ)‖ ≤ (‖w‖ * |ℓ|) ^ 2 * Real.exp (‖w‖ * |ℓ|) := fun w => by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (w * (ℓ : ℂ)) 2
    rw [hnorm] at h
    have e : cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ) = cexp (w * (ℓ : ℂ)) - ∑ m ∈ Finset.range 2, (w * (ℓ : ℂ)) ^ m / (m.factorial : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [e]; exact h
  have hderiv : ∀ w : ℂ, HasDerivAt ρ ((ℓ : ℂ) * (cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ))) w := fun w => by
    have h1 : HasDerivAt (fun w : ℂ => w * (ℓ : ℂ)) (ℓ : ℂ) w := by simpa using (hasDerivAt_id w).mul_const (ℓ : ℂ)
    have h2 := h1.cexp
    have h3 := (h1.pow 2).div_const 2
    have h4 := ((h2.sub_const 1).sub h1).sub h3
    convert h4 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hreal : (ρ (z.re : ℂ)).im = 0 := by
    have : ρ (z.re : ℂ) = ((Real.exp (z.re * ℓ) - 1 - z.re * ℓ - (z.re * ℓ) ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [hρ]; push_cast; ring
    rw [this, ofReal_im]
  have hb : ∀ w ∈ segment ℝ (z.re : ℂ) z, ‖(ℓ : ℂ) * (cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ))‖
      ≤ ‖z‖ ^ 2 * (|ℓ| ^ 3 * Real.exp (‖z‖ * |ℓ|)) := fun w hw => by
    have hw' := norm_le_of_mem_segment hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ℓ| * ‖cexp (w * (ℓ : ℂ)) - 1 - w * (ℓ : ℂ)‖ ≤ |ℓ| * ((‖w‖ * |ℓ|) ^ 2 * Real.exp (‖w‖ * |ℓ|)) :=
          mul_le_mul_of_nonneg_left (hE1 w) (abs_nonneg _)
      _ ≤ |ℓ| * ((‖z‖ * |ℓ|) ^ 2 * Real.exp (‖z‖ * |ℓ|)) := by gcongr
      _ = ‖z‖ ^ 2 * (|ℓ| ^ 3 * Real.exp (‖z‖ * |ℓ|)) := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ρ) (s := segment ℝ (z.re : ℂ) z)
    (fun w _ => (hderiv w).hasDerivWithinAt) hb (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hzx : ‖z - (z.re : ℂ)‖ = |z.im| := by
    have : z - (z.re : ℂ) = (z.im : ℂ) * I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set Q := |ℓ| ^ 3 * Real.exp (‖z‖ * |ℓ|) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hd : (ρ z - ρ (z.re : ℂ)).im = (ρ z).im := (Complex.sub_im _ _).trans (by rw [hreal, sub_zero])
  have him2 : |(ρ z).im| ≤ ‖z‖ ^ 2 * Q * |z.im| := by
    calc |(ρ z).im| = |(ρ z - ρ (z.re : ℂ)).im| := by rw [hd]
      _ ≤ ‖ρ z - ρ (z.re : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖z‖ ^ 2 * Q * ‖z - (z.re : ℂ)‖ := hmv
      _ = ‖z‖ ^ 2 * Q * |z.im| := by rw [hzx]
  have hre2 : |(ρ z).re| ≤ ‖z‖ ^ 3 * Q := by
    calc |(ρ z).re| ≤ ‖ρ z‖ := Complex.abs_re_le_norm _
      _ ≤ (‖z‖ * |ℓ|) ^ 3 * Real.exp (‖z‖ * |ℓ|) := hE2 z
      _ = ‖z‖ ^ 3 * Q := by rw [hQ]; ring
  have ha : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  rw [h1]
  calc |z.re * (ρ z).im - z.im * (ρ z).re| ≤ |z.re| * |(ρ z).im| + |z.im| * |(ρ z).re| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ ‖z‖ * (‖z‖ ^ 2 * Q * |z.im|) + |z.im| * (‖z‖ ^ 3 * Q) := by gcongr
    _ = 2 * |z.im| * ‖z‖ ^ 3 * Q := by ring

/-- `|Im (conj z (Γ(1 + z) − 1)) − b |z|² M₂/2| ≤ 3756 |b| |z|³`, `b = Im z`, for `|z| ≤ 1/4`. -/
theorem abs_im_conj_mul_gamma_sub {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    |((starRingEnd ℂ) z * (Complex.Gamma (1 + z) - 1)).im - z.im * ‖z‖ ^ 2 * logMoment2 / 2| ≤ 3756 * |z.im| * ‖z‖ ^ 3 := by
  obtain ⟨iF, eF⟩ := gamma_one_add_pieces hz
  have i0 : IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := integrableOn_exp_neg.ofReal
  have v0 : ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) = 1 := by
    rw [integral_complex_ofReal, integral_exp_neg_Ioi_zero, ofReal_one]
  have iA : IntegrableOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ))
      (Ioi 0) := iF.sub i0
  have iG : IntegrableOn (fun t : ℝ => (starRingEnd ℂ) z *
      (((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ))) (Ioi 0) := iA.const_mul _
  have vG : ∫ t in Ioi (0 : ℝ), (starRingEnd ℂ) z *
      (((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ))
      = (starRingEnd ℂ) z * (Complex.Gamma (1 + z) - 1) := by
    rw [integral_const_mul, integral_sub iF i0, ← eF, v0]
  have him := integral_im iG
  simp only [RCLike.im_to_complex] at him
  rw [vG] at him
  have hG : ∀ t : ℝ, ((starRingEnd ℂ) z * (((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ))
      - ((Real.exp (-t) : ℝ) : ℂ))).im = Real.exp (-t) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im := fun t => by
    rw [show (starRingEnd ℂ) z * (((Real.exp (-t) : ℝ) : ℂ) * cexp (z * ((Real.log t : ℝ) : ℂ)) - ((Real.exp (-t) : ℝ) : ℂ))
      = ((Real.exp (-t) : ℝ) : ℂ) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)) by ring, im_ofReal_mul]
  simp only [hG] at him
  have iD : IntegrableOn (fun t : ℝ => Real.exp (-t) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im) (Ioi 0) := by
    have := iG.im
    simp only [RCLike.im_to_complex, hG] at this
    exact this
  have i2 : IntegrableOn (fun t : ℝ => z.im * ‖z‖ ^ 2 / 2 * (Real.exp (-t) * Real.log t ^ 2)) (Ioi 0) :=
    integrableOn_exp_mul_log_sq.const_mul _
  have key : ((starRingEnd ℂ) z * (Complex.Gamma (1 + z) - 1)).im - z.im * ‖z‖ ^ 2 * logMoment2 / 2
      = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im
        - z.im * ‖z‖ ^ 2 / 2 * (Real.exp (-t) * Real.log t ^ 2)) := by
    rw [integral_sub iD i2, him, integral_const_mul]
    unfold logMoment2
    ring
  rw [key]
  obtain ⟨i3, v3⟩ := integral_log_pow_le 3 (by norm_num) hz
  have hC : (0 : ℝ) ≤ 2 * |z.im| * ‖z‖ ^ 3 := by positivity
  calc |∫ t in Ioi (0 : ℝ), (Real.exp (-t) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im
        - z.im * ‖z‖ ^ 2 / 2 * (Real.exp (-t) * Real.log t ^ 2))|
      ≤ ∫ t in Ioi (0 : ℝ), 2 * |z.im| * ‖z‖ ^ 3 * (Real.exp (-t) * (|Real.log t| ^ 3 * Real.exp (‖z‖ * |Real.log t|))) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall fun t => ?_)
        have h := abs_im_conj_mul_exp_sub z (Real.log t)
        rw [Real.norm_eq_abs, show Real.exp (-t) * ((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im
          - z.im * ‖z‖ ^ 2 / 2 * (Real.exp (-t) * Real.log t ^ 2)
          = Real.exp (-t) * (((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im
            - z.im * ‖z‖ ^ 2 * Real.log t ^ 2 / 2) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t) * |((starRingEnd ℂ) z * (cexp (z * ((Real.log t : ℝ) : ℂ)) - 1)).im - z.im * ‖z‖ ^ 2 * Real.log t ^ 2 / 2|
            ≤ Real.exp (-t) * (2 * |z.im| * ‖z‖ ^ 3 * (|Real.log t| ^ 3 * Real.exp (‖z‖ * |Real.log t|))) :=
              mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = _ := by ring
    _ = 2 * |z.im| * ‖z‖ ^ 3 * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (|Real.log t| ^ 3 * Real.exp (‖z‖ * |Real.log t|)) :=
        integral_const_mul _ _
    _ ≤ 2 * |z.im| * ‖z‖ ^ 3 * (8 ^ 3 * (1 + 1 / (1 - (((3 : ℕ) : ℝ) / 8 + 1 / 4)))) := mul_le_mul_of_nonneg_left v3 hC
    _ ≤ 3756 * |z.im| * ‖z‖ ^ 3 := by
        have : (8 : ℝ) ^ 3 * (1 + 1 / (1 - (((3 : ℕ) : ℝ) / 8 + 1 / 4))) ≤ 1878 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_left this hC]

theorem gamma_sub_inv {z : ℂ} (hz0 : z ≠ 0) : Complex.Gamma z - z⁻¹ = (Complex.Gamma (1 + z) - 1) / z := by
  rw [add_comm 1 z, Complex.Gamma_add_one z hz0]
  field_simp

/-- **The real part next to the pole at `0`**: `|Re Γ(z) − Re (1/z) + γ| ≤ 192 |z|` for `0 < |z| ≤ 1/4`. -/
theorem re_gamma_tiny {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 4) :
    |(Complex.Gamma z).re - z.re / ‖z‖ ^ 2 + Real.eulerMascheroniConstant| ≤ 192 * ‖z‖ := by
  set γ := Real.eulerMascheroniConstant
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have e : Complex.Gamma z - z⁻¹ + (γ : ℂ) = (Complex.Gamma (1 + z) - 1 + γ * z) / z := by
    rw [gamma_sub_inv hz0]; field_simp
  have h1 : ‖Complex.Gamma z - z⁻¹ + (γ : ℂ)‖ ≤ 192 * ‖z‖ := by
    rw [e, norm_div, div_le_iff₀ hn]
    have := norm_gamma_one_add_le hz
    nlinarith
  have h2 : (Complex.Gamma z - z⁻¹ + (γ : ℂ)).re = (Complex.Gamma z).re - z.re / ‖z‖ ^ 2 + γ := by
    rw [add_re, sub_re, ofReal_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [← h2]
  exact (Complex.abs_re_le_norm _).trans h1

/-- **The imaginary part next to the pole at `0`**: `b/16 ≤ Im Γ(z) − Im (1/z) ≤ 97 b` for `b = Im z > 0`, `|z| ≤ 2^(−16)`. -/
theorem im_gamma_tiny {z : ℂ} (hz : ‖z‖ ≤ 1 / 65536) (hb : 0 < z.im) :
    z.im / 16 ≤ (Complex.Gamma z).im + z.im / ‖z‖ ^ 2 ∧ (Complex.Gamma z).im + z.im / ‖z‖ ^ 2 ≤ 97 * z.im := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hn2 : 0 < ‖z‖ ^ 2 := by positivity
  set w := Complex.Gamma (1 + z) - 1 with hw
  have e : (Complex.Gamma z).im + z.im / ‖z‖ ^ 2 = ((starRingEnd ℂ) z * w).im / ‖z‖ ^ 2 := by
    rw [show Complex.Gamma z = z⁻¹ + w / z by linear_combination gamma_sub_inv hz0, add_im, Complex.inv_im, Complex.div_im,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_eq_norm_sq]
    field_simp
    ring
  have h := abs_le.mp (abs_im_conj_mul_gamma_sub (z := z) (by linarith))
  rw [abs_of_pos hb] at h
  have hM1 := quarter_le_logMoment2
  have hM2 := logMoment2_le
  have hbz : 0 ≤ z.im * ‖z‖ ^ 2 := by positivity
  have h3 : 3756 * z.im * ‖z‖ ^ 3 ≤ z.im * ‖z‖ ^ 2 / 17 := by
    have : 3756 * ‖z‖ ≤ 1 / 17 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hbz]
  rw [e]
  constructor
  · rw [le_div_iff₀ hn2]
    nlinarith [mul_le_mul_of_nonneg_left hM1 hbz]
  · rw [div_le_iff₀ hn2]
    nlinarith [mul_le_mul_of_nonneg_left hM2 hbz]

/-! ### The poles at `−1` and `−2` -/

theorem mul_I_ne_int_add (b : ℝ) (hb : b ≠ 0) (c : ℝ) : (c : ℂ) + b * I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  exact hb this

theorem div_add_mul_I_im (G : ℂ) (x y : ℝ) : (G / ((x : ℂ) + y * I)).im = (G.im * x - G.re * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.div_im, Complex.normSq_add_mul_I]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  ring

/-- The imaginary part of `Γ(−1 + ib)` from the parts of `Γ(ib)`. -/
theorem im_gamma_neg_one {b : ℝ} (hb : b ≠ 0) :
    (Complex.Gamma (-1 + b * I)).im = (1 - (b * ((Complex.Gamma (b * I)).im + 1 / b) + b ^ 2 * (Complex.Gamma (b * I)).re + b ^ 2)
      / (1 + b ^ 2)) / b := by
  have h0 := mul_I_ne_int_add b hb (-1)
  have h := Complex.Gamma_add_one (((-1 : ℝ) : ℂ) + b * I) h0
  rw [show ((-1 : ℝ) : ℂ) + b * I + 1 = b * I by push_cast; ring] at h
  have e : Complex.Gamma (-1 + b * I) = Complex.Gamma (b * I) / (((-1 : ℝ) : ℂ) + b * I) := by
    rw [h, mul_div_cancel_left₀ _ h0]; push_cast; rfl
  have h1 : (0 : ℝ) < 1 + b ^ 2 := by positivity
  rw [e, div_add_mul_I_im]
  field_simp
  ring

/-- The imaginary part of `Γ(−2 + ib)` from the parts of `Γ(ib)`. -/
theorem im_gamma_neg_two {b : ℝ} (hb : b ≠ 0) :
    (Complex.Gamma (-2 + b * I)).im = (-1 + (7 * b ^ 2 + b ^ 4 + 2 * b * ((Complex.Gamma (b * I)).im + 1 / b) * (2 - b ^ 2)
      + 6 * b ^ 2 * (Complex.Gamma (b * I)).re) / (4 + 5 * b ^ 2 + b ^ 4)) / (2 * b) := by
  have h0 := mul_I_ne_int_add b hb (-1)
  have h0' := mul_I_ne_int_add b hb (-2)
  have h := Complex.Gamma_add_one (((-1 : ℝ) : ℂ) + b * I) h0
  rw [show ((-1 : ℝ) : ℂ) + b * I + 1 = b * I by push_cast; ring] at h
  have h' := Complex.Gamma_add_one (((-2 : ℝ) : ℂ) + b * I) h0'
  rw [show ((-2 : ℝ) : ℂ) + b * I + 1 = ((-1 : ℝ) : ℂ) + b * I by push_cast; ring] at h'
  have e : Complex.Gamma (-2 + b * I) = Complex.Gamma (b * I) / ((((2 - b ^ 2 : ℝ) : ℂ)) + ((-3 * b : ℝ) : ℂ) * I) := by
    have hq : (((2 - b ^ 2 : ℝ) : ℂ)) + ((-3 * b : ℝ) : ℂ) * I = (((-1 : ℝ) : ℂ) + b * I) * (((-2 : ℝ) : ℂ) + b * I) := by
      push_cast
      linear_combination (-(b : ℂ) ^ 2) * I_sq
    rw [hq, h, h', ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero h0 h0')]; push_cast; rfl
  have h1 : (0 : ℝ) < 4 + 5 * b ^ 2 + b ^ 4 := by positivity
  have h2 : (2 - b ^ 2) ^ 2 + (-3 * b) ^ 2 = 4 + 5 * b ^ 2 + b ^ 4 := by ring
  rw [e, div_add_mul_I_im, h2]
  field_simp
  ring

end Azurite.CGamma
