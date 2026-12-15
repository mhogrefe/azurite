/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section14Hyp

@[expose] public section

/-!
# DLMF §8.17 Incomplete Beta Functions

As in DLMF, `a > 0`, `b > 0`, `0 ≤ x ≤ 1` (real).

* `incBeta` (8.17.1), `regIncBeta` (8.17.2), `betaR` (8.17.3; `betaR_eq_incBeta_one` is 5.12.1);
* two basic identities: `incBeta_eq_add` (`B_x(a, b) = B_x(a + 1, b) + B_x(a, b + 1)`) and
  `incBeta_parts` (integration by parts). With the Beta shifts they give 8.17.20 and 8.17.21, and
  all other recurrences 8.17.12–8.17.19 are algebra on those (parameters shifted below `a, b`
  need `a > 1` or `b > 1`);
* 8.17.4 (`t ↦ 1 − t`), 8.17.5 (downward induction with 8.17.18), 8.17.6 (`u = 4t(1 − t)`).

The hypergeometric forms 8.17.7–8.17.9 and 8.17.24 are in `Section17Hyp`; 8.17.10 is in
`Section17Line`.
-/

open Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 8.17.1**: `B_x(a, b) = ∫₀^x t^{a−1}(1 − t)^{b−1} dt`. -/
noncomputable def incBeta (a b x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- **DLMF 8.17.3** (5.12.1): `B(a, b) = Γ(a)Γ(b)/Γ(a + b)`. -/
noncomputable def betaR (a b : ℝ) : ℝ := Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

/-- **DLMF 8.17.2**: `I_x(a, b) = B_x(a, b)/B(a, b)`. -/
noncomputable def regIncBeta (a b x : ℝ) : ℝ := incBeta a b x / betaR a b

theorem betaR_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < betaR a b :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (by linarith))

theorem betaR_comm (a b : ℝ) : betaR a b = betaR b a := by
  rw [betaR, betaR, mul_comm, add_comm]

/-- `B(a + 1, b) = a B(a, b)/(a + b)`. -/
theorem betaR_succ_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaR (a + 1) b * (a + b) = a * betaR a b := by
  have hab : 0 < a + b := by linarith
  rw [betaR, betaR, Real.Gamma_add_one ha.ne', show a + 1 + b = (a + b) + 1 by ring,
    Real.Gamma_add_one hab.ne']
  have := (Real.Gamma_pos_of_pos hab).ne'
  field_simp

/-- `B(a, b + 1) = b B(a, b)/(a + b)`. -/
theorem betaR_succ_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaR a (b + 1) * (a + b) = b * betaR a b := by
  rw [betaR_comm, betaR_comm a b, add_comm a b]; exact betaR_succ_left hb ha

theorem norm_cpow_beta_integrand {a b : ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)‖ = t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [ht.2])]
  simp

theorem intervalIntegrable_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x := by
  have hc := (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa using ha)
    (by simpa using hb)).norm
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 1 := by
    refine hc.congr ?_
    rw [uIoc_of_le zero_le_one]
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      simp only [Complex.ofReal_one, sub_self, Complex.one_cpow, one_mul, Real.one_rpow]
      rcases eq_or_ne b 1 with hb1 | hb1
      · subst hb1; simp
      · have : (b : ℂ) - 1 ≠ 0 := by
          intro h; apply hb1; exact_mod_cast sub_eq_zero.1 h
        rw [Complex.zero_cpow this, Real.zero_rpow (sub_ne_zero.2 hb1)]; simp
    · exact norm_cpow_beta_integrand ⟨ht.1, h1⟩
  exact h1.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2)

/-- `B(a, b) = B₁(a, b) = ∫₀¹ t^{a−1}(1 − t)^{b−1} dt` (5.12.1). -/
theorem betaR_eq_incBeta_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : betaR a b = incBeta a b 1 := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa using ha)
    (by simpa using hb)
  have hB : Complex.betaIntegral a b = (incBeta a b 1 : ℂ) := by
    rw [Complex.betaIntegral, incBeta, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.2 ht.2)]
    push_cast; ring
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  have h' : Real.Gamma a * Real.Gamma b = Real.Gamma (a + b) * incBeta a b 1 := by
    exact_mod_cast h
  rw [betaR, h']
  have := (Real.Gamma_pos_of_pos (by linarith : 0 < a + b)).ne'
  field_simp

theorem rpow_succ_eq {y p : ℝ} (hy : 0 ≤ y) (hp : p + 1 ≠ 0) : y ^ (p + 1) = y ^ p * y := by
  rw [Real.rpow_add' hy hp, Real.rpow_one]

/-- `B_x(a, b) = B_x(a + 1, b) + B_x(a, b + 1)`. -/
theorem incBeta_eq_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    incBeta a b x = incBeta (a + 1) b x + incBeta a (b + 1) x := by
  rw [incBeta, incBeta, incBeta, ← intervalIntegral.integral_add
    (intervalIntegrable_beta (by linarith) hb hx) (intervalIntegrable_beta ha (by linarith) hx)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2, hx.2]
  rw [show a + 1 - 1 = (a - 1) + 1 by ring, show b + 1 - 1 = (b - 1) + 1 by ring,
    rpow_succ_eq ht.1 (by linarith), rpow_succ_eq ht1 (by linarith)]
  ring

/-- Integration by parts: `x^a (1 − x)^b = a B_x(a, b + 1) − b B_x(a + 1, b)`. -/
theorem incBeta_parts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ^ a * (1 - x) ^ b = a * incBeta a (b + 1) x - b * incBeta (a + 1) b x := by
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t : ℝ => t ^ a * (1 - t) ^ b)
      (a * (t ^ (a - 1) * (1 - t) ^ (b + 1 - 1)) - b * (t ^ (a + 1 - 1) * (1 - t) ^ (b - 1))) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2, hx.2]
    have h1 := (hasDerivAt_id t).rpow_const (p := a) (Or.inl ht.1.ne')
    have h2 := ((hasDerivAt_id t).const_sub 1).rpow_const (p := b) (Or.inl ht1.ne')
    refine (h1.mul h2).congr_deriv ?_
    simp only [id, one_mul, add_sub_cancel_right]
    ring
  have hc : ContinuousOn (fun t : ℝ => t ^ a * (1 - t) ^ b) (Icc 0 x) :=
    (continuousOn_id.rpow_const fun _ _ => Or.inr ha.le).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr hb.le)
  have hi := ((intervalIntegrable_beta ha (by linarith : 0 < b + 1) hx).const_mul a).sub
    ((intervalIntegrable_beta (by linarith : 0 < a + 1) hb hx).const_mul b)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc hd hi
  rw [intervalIntegral.integral_sub ((intervalIntegrable_beta ha (by linarith) hx).const_mul a)
    ((intervalIntegrable_beta (by linarith) hb hx).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  rw [incBeta, incBeta, this, Real.zero_rpow ha.ne']
  ring

/-! ### 8.17.20, 8.17.21 and the other recurrences -/

/-- **DLMF 8.17.20**: `I_x(a, b) = I_x(a + 1, b) + x^a x'^b/(a B(a, b))`. -/
theorem dlmf_8_17_20 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x = regIncBeta (a + 1) b x + x ^ a * (1 - x) ^ b / (a * betaR a b) := by
  have h1 := incBeta_eq_add ha hb hx
  have h2 := incBeta_parts ha hb hx
  have hB := betaR_succ_left ha hb
  have hB0 := (betaR_pos ha hb).ne'
  have hB1 := (betaR_pos (by linarith : 0 < a + 1) hb).ne'
  have hab : a + b ≠ 0 := by linarith
  have ha0 : a ≠ 0 := ha.ne'
  have hJ : incBeta (a + 1) b x = (a * incBeta a b x - x ^ a * (1 - x) ^ b) / (a + b) := by
    rw [eq_div_iff hab]; linear_combination (-a) * h1 + h2
  have hB' : betaR (a + 1) b = a * betaR a b / (a + b) := by rw [eq_div_iff hab]; exact hB
  rw [regIncBeta, regIncBeta, hJ, hB']
  field_simp
  ring

/-- **DLMF 8.17.21**: `I_x(a, b) = I_x(a, b + 1) − x^a x'^b/(b B(a, b))`. -/
theorem dlmf_8_17_21 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x = regIncBeta a (b + 1) x - x ^ a * (1 - x) ^ b / (b * betaR a b) := by
  have h1 := incBeta_eq_add ha hb hx
  have h2 := incBeta_parts ha hb hx
  have hB := betaR_succ_right ha hb
  have hB0 := (betaR_pos ha hb).ne'
  have hab : a + b ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hJ : incBeta a (b + 1) x = (b * incBeta a b x + x ^ a * (1 - x) ^ b) / (a + b) := by
    rw [eq_div_iff hab]; linear_combination (-b) * h1 - h2
  have hB' : betaR a (b + 1) = b * betaR a b / (a + b) := by rw [eq_div_iff hab]; exact hB
  rw [regIncBeta, regIncBeta, hJ, hB']
  field_simp
  ring

theorem regIncBeta_pred_left {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta (a - 1) b x =
      regIncBeta a b x + x ^ (a - 1) * (1 - x) ^ b / ((a + b - 1) * betaR a b) := by
  have h := dlmf_8_17_20 (a := a - 1) (by linarith) hb hx
  have hB := betaR_succ_left (a := a - 1) (by linarith) hb
  rw [sub_add_cancel] at h hB
  have hB0 := (betaR_pos (by linarith : 0 < a - 1) hb).ne'
  have hB1 := (betaR_pos (by linarith : 0 < a) hb).ne'
  rw [h, show (a - 1) * betaR (a - 1) b = (a + b - 1) * betaR a b by linear_combination -hB]

theorem regIncBeta_pred_right {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a (b - 1) x =
      regIncBeta a b x - x ^ a * (1 - x) ^ (b - 1) / ((a + b - 1) * betaR a b) := by
  have h := dlmf_8_17_21 (b := b - 1) ha (by linarith) hx
  have hB := betaR_succ_right (b := b - 1) ha (by linarith)
  rw [sub_add_cancel] at h hB
  rw [h, show (b - 1) * betaR a (b - 1) = (a + b - 1) * betaR a b by linear_combination -hB]

theorem rpow_eq_mul_rpow_sub_one {y p : ℝ} (hy : 0 ≤ y) (hp : p ≠ 0) : y ^ p = y ^ (p - 1) * y := by
  conv_lhs => rw [show p = (p - 1) + 1 by ring]
  exact rpow_succ_eq hy (by simpa using hp)

/-- **DLMF 8.17.18**: `I_x(a, b) = I_x(a + 1, b − 1) + x^a x'^{b−1}/(a B(a, b))` (`b > 1`). -/
theorem dlmf_8_17_18 {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x =
      regIncBeta (a + 1) (b - 1) x + x ^ a * (1 - x) ^ (b - 1) / (a * betaR a b) := by
  have h20 := dlmf_8_17_20 ha (by linarith : 0 < b - 1) hx
  have hpr := regIncBeta_pred_right ha hb hx
  have hB := betaR_succ_right (b := b - 1) ha (by linarith)
  rw [sub_add_cancel] at hB
  have hB0 := (betaR_pos ha (by linarith : 0 < b - 1)).ne'
  have hB1 := (betaR_pos ha (by linarith : 0 < b)).ne'
  have hc : a + b - 1 ≠ 0 := by linarith
  have hb1 : b - 1 ≠ 0 := by linarith
  have hB' : betaR a (b - 1) = (a + b - 1) * betaR a b / (b - 1) := by
    rw [eq_div_iff hb1]; linear_combination -hB
  rw [hB'] at h20
  have ha0 := ha.ne'
  rw [hpr] at h20
  rw [show regIncBeta (a + 1) (b - 1) x = regIncBeta a b x -
    x ^ a * (1 - x) ^ (b - 1) / ((a + b - 1) * betaR a b) -
    x ^ a * (1 - x) ^ (b - 1) / (a * ((a + b - 1) * betaR a b / (b - 1))) by linarith]
  field_simp
  ring

/-- **DLMF 8.17.19**: `I_x(a, b) = I_x(a − 1, b + 1) − x^{a−1} x'^b/(b B(a, b))` (`a > 1`). -/
theorem dlmf_8_17_19 {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x =
      regIncBeta (a - 1) (b + 1) x - x ^ (a - 1) * (1 - x) ^ b / (b * betaR a b) := by
  have h21 := dlmf_8_17_21 (a := a - 1) (by linarith) hb hx
  have hpl := regIncBeta_pred_left ha hb hx
  have hB := betaR_succ_left (a := a - 1) (by linarith) hb
  rw [sub_add_cancel] at hB
  have hB1 := (betaR_pos (by linarith : 0 < a) hb).ne'
  have hc : a + b - 1 ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have hB' : betaR (a - 1) b = (a + b - 1) * betaR a b / (a - 1) := by
    rw [eq_div_iff ha1]; linear_combination -hB
  rw [hB', hpl] at h21
  have hb0 := hb.ne'
  rw [show regIncBeta (a - 1) (b + 1) x = regIncBeta a b x +
    x ^ (a - 1) * (1 - x) ^ b / ((a + b - 1) * betaR a b) +
    x ^ (a - 1) * (1 - x) ^ b / (b * ((a + b - 1) * betaR a b / (a - 1))) by linarith]
  field_simp
  ring

/-- **DLMF 8.17.12**: `I_x(a, b) = x I_x(a − 1, b) + x' I_x(a, b − 1)` (`a, b > 1`). -/
theorem dlmf_8_17_12 {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x = x * regIncBeta (a - 1) b x + (1 - x) * regIncBeta a (b - 1) x := by
  rw [regIncBeta_pred_left ha (by linarith) hx, regIncBeta_pred_right (by linarith) hb hx]
  have h1 := rpow_eq_mul_rpow_sub_one hx.1 (by linarith : a ≠ 0)
  have h2 := rpow_eq_mul_rpow_sub_one (sub_nonneg.2 hx.2) (by linarith : b ≠ 0)
  have hB1 := (betaR_pos (by linarith : 0 < a) (by linarith : 0 < b)).ne'
  have hc : a + b - 1 ≠ 0 := by linarith
  rw [h1, h2]
  field_simp
  ring

/-- **DLMF 8.17.13**: `(a + b) I_x(a, b) = a I_x(a + 1, b) + b I_x(a, b + 1)`. -/
theorem dlmf_8_17_13 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (a + b) * regIncBeta a b x = a * regIncBeta (a + 1) b x + b * regIncBeta a (b + 1) x := by
  have h20 := dlmf_8_17_20 ha hb hx
  have h21 := dlmf_8_17_21 ha hb hx
  have hB := (betaR_pos ha hb).ne'
  rw [show regIncBeta (a + 1) b x = regIncBeta a b x - x ^ a * (1 - x) ^ b / (a * betaR a b) by
      linarith,
    show regIncBeta a (b + 1) x = regIncBeta a b x + x ^ a * (1 - x) ^ b / (b * betaR a b) by
      linarith]
  have := ha.ne'; have := hb.ne'
  field_simp
  ring

/-- **DLMF 8.17.14**: `(a + bx) I_x(a, b) = x b I_x(a − 1, b + 1) + a I_x(a + 1, b)` (`a > 1`). -/
theorem dlmf_8_17_14 {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (a + b * x) * regIncBeta a b x =
      x * b * regIncBeta (a - 1) (b + 1) x + a * regIncBeta (a + 1) b x := by
  have h19 := dlmf_8_17_19 ha hb hx
  have h20 := dlmf_8_17_20 (by linarith : 0 < a) hb hx
  have hB := (betaR_pos (by linarith : 0 < a) hb).ne'
  have h1 := rpow_eq_mul_rpow_sub_one hx.1 (by linarith : a ≠ 0)
  rw [show regIncBeta (a - 1) (b + 1) x = regIncBeta a b x +
      x ^ (a - 1) * (1 - x) ^ b / (b * betaR a b) by linarith,
    show regIncBeta (a + 1) b x = regIncBeta a b x - x ^ a * (1 - x) ^ b / (a * betaR a b) by
      linarith, h1]
  have := hb.ne'; have : a ≠ 0 := by linarith
  field_simp
  ring

/-- **DLMF 8.17.15**: `(b + a x') I_x(a, b) = a x' I_x(a + 1, b − 1) + b I_x(a, b + 1)` (`b > 1`). -/
theorem dlmf_8_17_15 {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (b + a * (1 - x)) * regIncBeta a b x =
      a * (1 - x) * regIncBeta (a + 1) (b - 1) x + b * regIncBeta a (b + 1) x := by
  have h18 := dlmf_8_17_18 ha hb hx
  have h21 := dlmf_8_17_21 ha (by linarith : 0 < b) hx
  have hB := (betaR_pos ha (by linarith : 0 < b)).ne'
  have h2 := rpow_eq_mul_rpow_sub_one (sub_nonneg.2 hx.2) (by linarith : b ≠ 0)
  rw [show regIncBeta (a + 1) (b - 1) x = regIncBeta a b x -
      x ^ a * (1 - x) ^ (b - 1) / (a * betaR a b) by linarith,
    show regIncBeta a (b + 1) x = regIncBeta a b x + x ^ a * (1 - x) ^ b / (b * betaR a b) by
      linarith, h2]
  have := ha.ne'; have : b ≠ 0 := by linarith
  field_simp
  ring

/-- **DLMF 8.17.16**: `a I_x(a + 1, b) = (a + cx) I_x(a, b) − cx I_x(a − 1, b)`, `c = a + b − 1`
(`a > 1`). -/
theorem dlmf_8_17_16 {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    a * regIncBeta (a + 1) b x =
      (a + (a + b - 1) * x) * regIncBeta a b x - (a + b - 1) * x * regIncBeta (a - 1) b x := by
  have h20 := dlmf_8_17_20 (by linarith : 0 < a) hb hx
  have hpl := regIncBeta_pred_left ha hb hx
  have hB := (betaR_pos (by linarith : 0 < a) hb).ne'
  have h1 := rpow_eq_mul_rpow_sub_one hx.1 (by linarith : a ≠ 0)
  rw [show regIncBeta (a + 1) b x = regIncBeta a b x - x ^ a * (1 - x) ^ b / (a * betaR a b) by
      linarith, hpl, h1]
  have : a ≠ 0 := by linarith
  have hc : a + b - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **DLMF 8.17.17**: `b I_x(a, b + 1) = (b + cx') I_x(a, b) − cx' I_x(a, b − 1)`, `c = a + b − 1`
(`b > 1`). -/
theorem dlmf_8_17_17 {a b : ℝ} (ha : 0 < a) (hb : 1 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    b * regIncBeta a (b + 1) x = (b + (a + b - 1) * (1 - x)) * regIncBeta a b x -
      (a + b - 1) * (1 - x) * regIncBeta a (b - 1) x := by
  have h21 := dlmf_8_17_21 ha (by linarith : 0 < b) hx
  have hpr := regIncBeta_pred_right ha hb hx
  have hB := (betaR_pos ha (by linarith : 0 < b)).ne'
  have h2 := rpow_eq_mul_rpow_sub_one (sub_nonneg.2 hx.2) (by linarith : b ≠ 0)
  rw [show regIncBeta a (b + 1) x = regIncBeta a b x + x ^ a * (1 - x) ^ b / (b * betaR a b) by
      linarith, hpr, h2]
  have : b ≠ 0 := by linarith
  have hc : a + b - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ### 8.17.4–8.17.6 -/

theorem incBeta_add_incBeta_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : incBeta a b x + incBeta b a (1 - x) = betaR a b := by
  have h1 := intervalIntegrable_beta ha hb (x := 1) ⟨zero_le_one, le_rfl⟩
  have hx1 : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume x 1 :=
    h1.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 le_rfl)
  have hsub : incBeta b a (1 - x) = ∫ t in x..1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    rw [incBeta]
    have := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => u ^ (b - 1) * (1 - u) ^ (a - 1)) (a := x) (b := 1) (1 : ℝ)
    simp only [sub_self, sub_sub_cancel] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hsub, incBeta, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_beta ha hb hx) hx1, betaR_eq_incBeta_one ha hb, incBeta]

/-- **DLMF 8.17.4**: `I_x(a, b) = 1 − I_{1−x}(b, a)`. -/
theorem dlmf_8_17_4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta a b x = 1 - regIncBeta b a (1 - x) := by
  have h := incBeta_add_incBeta_one_sub ha hb hx
  have hB := (betaR_pos ha hb).ne'
  rw [regIncBeta, regIncBeta, betaR_comm b a, eq_sub_iff_add_eq, ← add_div, h, div_self hB]

theorem regIncBeta_nat_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} : regIncBeta n 1 x = x ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hI : incBeta n 1 x = x ^ n / n := by
    rw [incBeta]
    have : ∀ t : ℝ, t ^ ((n : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1) = t ^ (n - 1) := fun t => by
      rw [sub_self, Real.rpow_zero, mul_one, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn, Nat.cast_one], Real.rpow_natCast]
    simp_rw [this]
    rw [integral_pow, Nat.sub_add_cancel hn, zero_pow (by omega : n ≠ 0), sub_zero]
    simp [Nat.cast_sub hn]
  have hB : betaR n 1 = 1 / n := by
    rw [betaR, Real.Gamma_one, mul_one, Real.Gamma_add_one hn0]
    have := (Real.Gamma_pos_of_pos (show (0 : ℝ) < n by positivity)).ne'
    field_simp
  rw [regIncBeta, hI, hB]
  field_simp

theorem natCast_mul_betaR_mul_choose {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * betaR m ((n : ℝ) - m + 1) * (n.choose m : ℝ) = 1 := by
  have h1 : (m : ℝ) * Real.Gamma m = m ! := by
    rw [← Real.Gamma_add_one (by exact_mod_cast (show m ≠ 0 by omega)),
      Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma ((n : ℝ) - m + 1) = (n - m)! := by
    rw [show (n : ℝ) - m = ((n - m : ℕ) : ℝ) by rw [Nat.cast_sub hmn],
      Real.Gamma_nat_eq_factorial]
  have h3 : Real.Gamma ((m : ℝ) + ((n : ℝ) - m + 1)) = n ! := by
    rw [show (m : ℝ) + ((n : ℝ) - m + 1) = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  have hc : (n.choose m : ℝ) * m ! * (n - m)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [betaR, h2, h3, ← mul_div_assoc, ← mul_assoc, h1]
  field_simp
  linear_combination hc

/-- **DLMF 8.17.5**: `I_x(m, n − m + 1) = ∑_{j=m}^n (n choose j) x^j (1 − x)^{n−j}` (`1 ≤ m ≤ n`). -/
theorem dlmf_8_17_5 {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    regIncBeta m ((n : ℝ) - m + 1) x =
      ∑ j ∈ Finset.Icc m n, (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  induction k generalizing m with
  | zero =>
    simp only [add_zero, sub_self, zero_add, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact regIncBeta_nat_one hm
  | succ k ih =>
    have hb : (1 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) - m + 1 := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h18 := dlmf_8_17_18 (a := m) (by exact_mod_cast hm) hb hx
    have hih := ih (m := m + 1) (by omega) (by omega)
    rw [show m + 1 + k = m + (k + 1) by ring] at hih
    rw [h18, show regIncBeta ((m : ℝ) + 1) (((m + (k + 1) : ℕ) : ℝ) - m + 1 - 1) x =
      regIncBeta ((m + 1 : ℕ) : ℝ) (((m + (k + 1) : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) x by
        congr 1 <;> push_cast <;> ring, hih]
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.Icc m (m + (k + 1)), f j =
        f m + ∑ j ∈ Finset.Icc (m + 1) (m + (k + 1)), f j := fun f => by
      rw [Finset.Icc_eq_cons_Ioc (by omega), Finset.sum_cons, Finset.Icc_add_one_left_eq_Ioc]
    rw [hsplit, add_comm]
    congr 1
    have hc := natCast_mul_betaR_mul_choose (m := m) (n := m + (k + 1)) hm (by omega)
    have hB := (betaR_pos (a := m) (b := ((m + (k + 1) : ℕ) : ℝ) - m + 1)
      (by exact_mod_cast hm) (by linarith)).ne'
    rw [Real.rpow_natCast, show ((m + (k + 1) : ℕ) : ℝ) - m + 1 - 1 = ((k + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast, show m + (k + 1) - m = k + 1 by omega]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
    linear_combination (-(x ^ m * (1 - x) ^ (k + 1))) * hc

theorem incBeta_zero (a b : ℝ) : incBeta a b 0 = 0 := by simp [incBeta]

theorem incBeta_eq_setIntegral (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    incBeta a b x = ∫ t in Ioo (0 : ℝ) x, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [incBeta, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo]

/-- The substitution `u = 4t(1 − t)`: `B_{4x(1−x)}(a, 1/2) = 4^a B_x(a, a)` (`0 ≤ x ≤ 1/2`). -/
theorem incBeta_half_quad {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    incBeta a (1 / 2) (4 * x * (1 - x)) = (4 : ℝ) ^ a * incBeta a a x := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0; simp [incBeta_zero]
  set f : ℝ → ℝ := fun t => 4 * t * (1 - t) with hf
  have himg : f '' Ioo 0 x = Ioo 0 (4 * x * (1 - x)) := by
    ext u
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      simp only [f, mem_Ioo]
      constructor
      · have : 0 < 1 - t := by linarith [hx.2]
        positivity
      · nlinarith [hx.2]
    · rintro ⟨h1, h2⟩
      have hu1 : 0 ≤ 1 - u := by nlinarith [hx.2]
      have hs := Real.sq_sqrt hu1
      have hs0 := Real.sqrt_nonneg (1 - u)
      have hs1 : Real.sqrt (1 - u) < 1 := by
        rw [Real.sqrt_lt' one_pos]; linarith
      have hs2 : 1 - 2 * x < Real.sqrt (1 - u) := by
        rw [Real.lt_sqrt (by linarith [hx.2])]; nlinarith
      refine ⟨(1 - Real.sqrt (1 - u)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [f]
      nlinarith
  have hinj : InjOn f (Ioo 0 x) := by
    intro t₁ h₁ t₂ h₂ h
    simp only [f] at h
    have : (t₁ - t₂) * (1 - t₁ - t₂) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith [h₁.2, h₂.2, hx.2]
  have hd : ∀ t ∈ Ioo 0 x, HasDerivWithinAt f (4 - 8 * t) (Ioo 0 x) t := fun t _ => by
    have := ((hasDerivAt_id t).const_mul 4).mul ((hasDerivAt_id t).const_sub 1)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; ring
  have hfx : 0 ≤ 4 * x * (1 - x) := by nlinarith [hx.2]
  rw [incBeta_eq_setIntegral _ _ hfx, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    incBeta_eq_setIntegral _ _ h0.le, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht1 : 0 < 1 - 2 * t := by linarith [ht.2, hx.2]
  have ht2 : 0 < 1 - t := by linarith
  simp only [f, smul_eq_mul]
  rw [abs_of_pos (by linarith), show 1 - 4 * t * (1 - t) = (1 - 2 * t) ^ 2 by ring,
    ← Real.rpow_natCast, ← Real.rpow_mul ht1.le, Real.mul_rpow (by linarith [ht.1]) ht2.le,
    Real.mul_rpow (by norm_num) ht.1.le]
  norm_num
  rw [Real.rpow_neg_one, rpow_eq_mul_rpow_sub_one (y := 4) (by norm_num) ha.ne']
  have h3 : (1 - t * 2) ≠ 0 := by linarith
  have h4 : (1 - 2 * t) ≠ 0 := by linarith
  field_simp
  ring

/-- `B(a, a) = 2^{1−2a} B(a, 1/2)`, in the form `4^a B(a, a) = 2 B(a, 1/2)`. -/
theorem betaR_self {a : ℝ} (ha : 0 < a) : (4 : ℝ) ^ a * betaR a a = 2 * betaR a (1 / 2) := by
  have h1 := incBeta_add_incBeta_one_sub ha ha (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := incBeta_half_quad ha (x := 1 / 2) ⟨by norm_num, le_rfl⟩
  norm_num at h1 h2
  rw [betaR_eq_incBeta_one ha (by norm_num : (0 : ℝ) < 1 / 2), ← h1]
  norm_num [h2]
  ring

/-- **DLMF 8.17.6**: `I_x(a, a) = ½ I_{4x(1−x)}(a, ½)` (`0 ≤ x ≤ ½`). -/
theorem dlmf_8_17_6 {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    regIncBeta a a x = 1 / 2 * regIncBeta a (1 / 2) (4 * x * (1 - x)) := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ a := by positivity
  have hB := betaR_self ha
  have hB0 := (betaR_pos ha ha).ne'
  have hB1 := (betaR_pos ha (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [regIncBeta, regIncBeta, incBeta_half_quad ha hx,
    show betaR a (1 / 2) = (4 : ℝ) ^ a * betaR a a / 2 by linarith]
  field_simp

end Azurite.DLMF
