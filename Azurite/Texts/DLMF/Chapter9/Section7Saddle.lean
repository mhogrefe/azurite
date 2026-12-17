/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7
public import Azurite.Texts.DLMF.Chapter9.Section7Taylor
public import Azurite.Texts.DLMF.Chapter9.Section5Saddle
public import Azurite.Texts.DLMF.Chapter8.Section12ParisInt
public import Azurite.Texts.DLMF.Chapter4.Section29InvHyp

@[expose] public section

/-!
# DLMF §9.7: termwise expansion of the saddle-point integral

With `J_j(w) = ∫_0^∞ t^{2j} e^{−wt²} cos(t³/3) dt` (`airySaddleJ`; `J_0` is the integral of
DLMF 9.5.7), expanding `cos(t³/3)` and integrating termwise with the Gaussian moments
`∫_0^∞ t^{2k} e^{−wt²} dt = Γ(k + 1/2)/(2 w^{k + 1/2})` (`gaussMoment_eq`) gives
`J_j(w) = ∑_{m<n} (−1)^m Γ(3m + j + 1/2)/(2·9^m (2m)! w^{3m+j+1/2}) + R`, with
`|R| ≤ Γ(3n + j + 1/2)/(2·9^n (2n)! (ℜw)^{3n+j+1/2})` (`norm_airySaddleJ_sub_le`), and, for real
`w > 0` and `n ≥ 1`, `(−1)ⁿ R ∈ [0, (first omitted term)]` (`airySaddleJ_real_rem`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Gaussian moments -/

theorem gaussKernel_eq_paris (w : ℂ) (t : ℝ) :
    parisKernel 0 (2 * w) t = cexp (-w * (t : ℂ) ^ 2) := by
  rw [parisKernel]; congr 1; ring

theorem integrableOn_pow_mul_gauss (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-w * (t : ℂ) ^ 2)) (Ioi 0) := by
  have h := integrableOn_pow_mul_parisKernel k 0 (z := 2 * w) (by simp; linarith)
  simpa only [gaussKernel_eq_paris] using h

theorem gaussMoment_paris (k : ℕ) (w : ℂ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-w * (t : ℂ) ^ 2) = parisMoment k 0 (2 * w) := by
  simp only [parisMoment, gaussKernel_eq_paris]

/-- `∫_0^∞ t^{2k} e^{−wt²} dt = Γ(k + 1/2)/(2 w^k w^{1/2})` for `ℜw > 0`. -/
theorem gaussMoment_eq {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * k) * cexp (-w * (t : ℂ) ^ 2) =
      (Real.Gamma (k + 1 / 2) : ℂ) / (2 * w ^ k * w ^ (1 / 2 : ℂ)) := by
  obtain ⟨-, hsre, -⟩ := cpow_half_props hw
  have hs0 : w ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h] at hsre; simp at hsre
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h2w : 0 < (2 * w).re := by simp; linarith
  induction k with
  | zero =>
    have h := integral_gaussian_complex_Ioi hw
    simp only [mul_zero, pow_zero, one_mul] at h ⊢
    have harg : w.arg ≠ π := fun h => by
      have := (Complex.arg_eq_pi_iff.mp h).1; linarith
    rw [h, show (π : ℂ) / w = ((π : ℝ) : ℂ) * w⁻¹ by ring, ofReal_pos_mul_cpow Real.pi_pos,
      ofReal_cpow_half Real.pi_pos.le, Complex.inv_cpow _ _ harg, Nat.cast_zero, zero_add,
      Real.Gamma_one_half_eq]
    field_simp
  | succ k ih =>
    have hr := parisMoment_rec (2 * k) 0 h2w
    rw [← gaussMoment_paris (2 * k), ih, show 2 * k + 2 = 2 * (k + 1) by ring, zero_mul,
      sub_zero] at hr
    have hG : Real.Gamma ((k + 1 : ℕ) + 1 / 2) = (k + 1 / 2) * Real.Gamma (k + 1 / 2) := by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [gaussMoment_paris, hG]
    set G : ℂ := (Real.Gamma (k + 1 / 2) : ℂ)
    set D : ℂ := 2 * w ^ k * w ^ (1 / 2 : ℂ) with hD
    have hD0 : D ≠ 0 := by simp [hD, hw0]
    have e : (2 : ℂ) * w ^ (k + 1) * w ^ (1 / 2 : ℂ) = w * D := by rw [hD]; ring
    push_cast at hr ⊢
    rw [e, eq_div_iff (mul_ne_zero hw0 hD0), div_eq_mul_inv] at *
    linear_combination (-D / 2) * hr + ((2 * k + 1) / 2 * G) * mul_inv_cancel₀ hD0

theorem re_neg_mul_sq (w : ℂ) (t : ℝ) : (-w * (t : ℂ) ^ 2).re = -w.re * t ^ 2 := by
  rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal, neg_re]

/-- The real Gaussian moment `∫_0^∞ t^{2k} e^{−bt²} dt = Γ(k + 1/2)/(2 b^k √b)`. -/
theorem gaussMoment_real {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-b * t ^ 2) =
      Real.Gamma (k + 1 / 2) / (2 * b ^ k * Real.sqrt b) := by
  have h := gaussMoment_eq (w := (b : ℂ)) (by simpa using hb) k
  rw [ofReal_cpow_half hb.le] at h
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * k) * cexp (-(b : ℂ) * (t : ℂ) ^ 2) =
      ((∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-b * t ^ 2) : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun t : ℝ => t ^ (2 * k) * Real.exp (-b * t ^ 2)))
    simp only [RCLike.ofReal_mul, RCLike.ofReal_pow]
    rw [show (RCLike.ofReal (Real.exp (-b * t ^ 2)) : ℂ) = cexp (-(b : ℂ) * (t : ℂ) ^ 2) by
      rw [show (RCLike.ofReal (Real.exp (-b * t ^ 2)) : ℂ) = ((Real.exp (-b * t ^ 2) : ℝ) : ℂ)
        from rfl]; push_cast; ring_nf]
    rfl
  rw [e] at h
  exact_mod_cast h

theorem integrableOn_pow_mul_gauss_real (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-b * t ^ 2)) (Ioi 0) := by
  have h := (integrableOn_pow_mul_gauss k (w := (b : ℂ)) (by simpa using hb)).norm
  refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).1 h
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp,
    re_neg_mul_sq]
  simp

/-! ### The termwise expansion -/

/-- `J_j(w) = ∫_0^∞ t^{2j} e^{−wt²} cos(t³/3) dt`. -/
noncomputable def airySaddleJ (j : ℕ) (w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * j) * airySaddleK w t

theorem airySaddleJ_zero (w : ℂ) : airySaddleJ 0 w = airySaddleI w := by
  simp [airySaddleJ, airySaddleI]

/-- `(−1)^m Γ(3m + j + 1/2)/(2·9^m (2m)! w^{3m+j} w^{1/2})`. -/
noncomputable def airySaddleTerm (j m : ℕ) (w : ℂ) : ℂ :=
  (-1) ^ m * (Real.Gamma (3 * m + j + 1 / 2) : ℂ) /
    (2 * 9 ^ m * ((2 * m)! : ℂ) * w ^ (3 * m + j) * w ^ (1 / 2 : ℂ))

theorem cosPoly_cube (n : ℕ) (t : ℝ) (j : ℕ) (u : ℂ) :
    (t : ℂ) ^ (2 * j) * u * ((cosPoly n (t ^ 3 / 3) : ℝ) : ℂ) =
      ∑ m ∈ Finset.range n, ((-1) ^ m / (9 ^ m * ((2 * m)! : ℂ))) *
        ((t : ℂ) ^ (2 * (3 * m + j)) * u) := by
  rw [cosPoly, ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hf : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h9 : ((1 : ℂ) / 3) ^ (m * 2) * 9 ^ m = 1 := by
    rw [pow_mul', ← mul_pow]; norm_num
  push_cast
  field_simp
  linear_combination ((t : ℂ) ^ (j * 2) * (t : ℂ) ^ (m * 6) * u) * h9

theorem integral_cosPoly_cube (n j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * j) * cexp (-w * (t : ℂ) ^ 2) *
        ((cosPoly n (t ^ 3 / 3) : ℝ) : ℂ) = ∑ m ∈ Finset.range n, airySaddleTerm j m w := by
  simp_rw [cosPoly_cube n _ j]
  rw [integral_finsetSum _ fun m _ => (integrableOn_pow_mul_gauss _ hw).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, gaussMoment_eq hw, airySaddleTerm]
  have hf : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

theorem airySaddleK_eq (w : ℂ) (t : ℝ) :
    airySaddleK w t = cexp (-w * (t : ℂ) ^ 2) * ((Real.cos (t ^ 3 / 3) : ℝ) : ℂ) := by
  rw [airySaddleK]; push_cast; rfl

/-- `J_j(w) − ∑_{m<n} (term m) = ∫_0^∞ t^{2j} e^{−wt²} (cos(t³/3) − ∑_{m<n} …) dt`. -/
theorem airySaddleJ_sub_eq (n j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    airySaddleJ j w - ∑ m ∈ Finset.range n, airySaddleTerm j m w =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * j) * cexp (-w * (t : ℂ) ^ 2) *
        ((Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3) : ℝ) : ℂ) := by
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (2 * j) * cexp (-w * (t : ℂ) ^ 2) *
      ((Real.cos (t ^ 3 / 3) : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_pow_mul_gauss (2 * j) hw).norm
      (by fun_prop : Continuous _).aestronglyMeasurable.restrict ?_
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (2 * j) * cexp (-w * (t : ℂ) ^ 2) *
      ((cosPoly n (t ^ 3 / 3) : ℝ) : ℂ)) (Ioi 0) := by
    simp_rw [cosPoly_cube n _ j]
    exact integrable_finsetSum _ fun m _ => (integrableOn_pow_mul_gauss _ hw).const_mul _
  have hK : airySaddleJ j w = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * j) *
      cexp (-w * (t : ℂ) ^ 2) * ((Real.cos (t ^ 3 / 3) : ℝ) : ℂ) := by
    rw [airySaddleJ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [airySaddleK_eq]; ring
  rw [← integral_cosPoly_cube n j hw, hK, ← integral_sub hA hB]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast; ring

/-- The error bound: `|J_j(w) − ∑_{m<n} …| ≤ Γ(3n + j + 1/2)/(2·9^n (2n)! b^{3n+j} √b)`,
`b = ℜw`. -/
theorem norm_airySaddleJ_sub_le (n j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖airySaddleJ j w - ∑ m ∈ Finset.range n, airySaddleTerm j m w‖ ≤
      Real.Gamma (3 * n + j + 1 / 2) /
        (2 * 9 ^ n * ((2 * n)! : ℝ) * w.re ^ (3 * n + j) * Real.sqrt w.re) := by
  rw [airySaddleJ_sub_eq n j hw]
  have hf : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (2 * j) * cexp (-w * (t : ℂ) ^ 2) *
      ((Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3) : ℝ) : ℂ)‖ ≤
      (1 / (9 ^ n * ((2 * n)! : ℝ))) * (t ^ (2 * (3 * n + j)) * Real.exp (-w.re * t ^ 2)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
    rw [re_neg_mul_sq]
    have hc := abs_cos_sub_cosPoly_le n (y := t ^ 3 / 3) (by positivity)
    calc t ^ (2 * j) * Real.exp (-w.re * t ^ 2) * |Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3)|
        ≤ t ^ (2 * j) * Real.exp (-w.re * t ^ 2) * ((t ^ 3 / 3) ^ (2 * n) / ((2 * n)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
          rw [div_pow, ← pow_mul, show (3 : ℝ) ^ (2 * n) = 9 ^ n by rw [pow_mul]; norm_num]
          field_simp
          ring
  refine (norm_integral_le_of_norm_le
    (((integrableOn_pow_mul_gauss_real _ hw).const_mul _)) (ae_restrict_of_forall_mem
      measurableSet_Ioi hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, gaussMoment_real hw]
  push_cast
  field_simp

theorem continuous_cosRem (n : ℕ) : Continuous (cosRem n) := by
  unfold cosRem cosPoly; fun_prop

/-- `cos y − ∑_{m<n} … = (−1)ⁿ cosRem n y`. -/
theorem cos_sub_cosPoly_eq (n : ℕ) (y : ℝ) :
    Real.cos y - cosPoly n y = (-1) ^ n * cosRem n y := by
  rw [cosRem, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- The bound `t^{2j} e^{−bt²} |cos(t³/3) − ∑_{m<n} …| ≤ t^{2(3n+j)} e^{−bt²}/(9ⁿ (2n)!)`. -/
theorem saddle_integrand_le (n j : ℕ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ (2 * j) * Real.exp (-b * t ^ 2) * |Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3)| ≤
      (1 / (9 ^ n * ((2 * n)! : ℝ))) * (t ^ (2 * (3 * n + j)) * Real.exp (-b * t ^ 2)) := by
  have hf : (0 : ℝ) < ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc := abs_cos_sub_cosPoly_le n (y := t ^ 3 / 3) (by positivity)
  calc t ^ (2 * j) * Real.exp (-b * t ^ 2) * |Real.cos (t ^ 3 / 3) - cosPoly n (t ^ 3 / 3)|
      ≤ t ^ (2 * j) * Real.exp (-b * t ^ 2) * ((t ^ 3 / 3) ^ (2 * n) / ((2 * n)! : ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
        rw [div_pow, ← pow_mul, show (3 : ℝ) ^ (2 * n) = 9 ^ n by rw [pow_mul]; norm_num]
        field_simp
        ring

/-- **Real `w`**: for `b > 0`, `J_j(b) − ∑_{m≤n} (term m) = (−1)^{n+1} r` with
`0 ≤ r ≤ (the bound of `norm_airySaddleJ_sub_le` at `n + 1`)`. -/
theorem airySaddleJ_real_rem (n j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, airySaddleJ j b - ∑ m ∈ Finset.range (n + 1), airySaddleTerm j m b =
        (((-1) ^ (n + 1) * r : ℝ) : ℂ) ∧ 0 ≤ r ∧
      r ≤ Real.Gamma (3 * (n + 1 : ℕ) + j + 1 / 2) /
        (2 * 9 ^ (n + 1) * ((2 * (n + 1))! : ℝ) * b ^ (3 * (n + 1) + j) * Real.sqrt b) := by
  have hbw : 0 < (b : ℂ).re := by simpa using hb
  set f : ℝ → ℝ := fun t => t ^ (2 * j) * Real.exp (-b * t ^ 2) * cosRem (n + 1) (t ^ 3 / 3)
  have hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    exact mul_nonneg (by positivity) (taylor_bounds n _ (by positivity)).1.1
  have hfle : ∀ t ∈ Ioi (0 : ℝ), f t ≤ (1 / (9 ^ (n + 1) * ((2 * (n + 1))! : ℝ))) *
      (t ^ (2 * (3 * (n + 1) + j)) * Real.exp (-b * t ^ 2)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h := saddle_integrand_le (n + 1) j b ht0.le
    rw [cos_sub_cosPoly_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (taylor_bounds n _ (by positivity)).1.1] at h
    exact h
  have hgi := (integrableOn_pow_mul_gauss_real (2 * (3 * (n + 1) + j)) hb).const_mul
    (1 / (9 ^ (n + 1) * ((2 * (n + 1))! : ℝ)))
  have hfi : IntegrableOn f (Ioi 0) := by
    have hc : Continuous f := by
      have := continuous_cosRem (n + 1)
      simp only [f]; fun_prop
    refine Integrable.mono' hgi hc.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t ht)]
    exact hfle t ht
  refine ⟨∫ t in Ioi (0 : ℝ), f t, ?_, setIntegral_nonneg measurableSet_Ioi hf0, ?_⟩
  · rw [airySaddleJ_sub_eq (n + 1) j hbw, ← integral_const_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_).trans
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun t : ℝ => (-1) ^ (n + 1) * f t))
    simp only [f, cos_sub_cosPoly_eq]
    rw [show (RCLike.ofReal ((-1) ^ (n + 1) * (t ^ (2 * j) * Real.exp (-b * t ^ 2) *
        cosRem (n + 1) (t ^ 3 / 3))) : ℂ) = (((-1) ^ (n + 1) * (t ^ (2 * j) *
        Real.exp (-b * t ^ 2) * cosRem (n + 1) (t ^ 3 / 3)) : ℝ) : ℂ) from rfl]
    push_cast
    ring
  · refine (setIntegral_mono_on hfi hgi measurableSet_Ioi hfle).trans (le_of_eq ?_)
    rw [integral_const_mul, gaussMoment_real hb]
    push_cast
    field_simp

end Azurite.DLMF
