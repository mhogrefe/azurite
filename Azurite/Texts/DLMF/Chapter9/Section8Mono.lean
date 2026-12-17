/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8Integral

@[expose] public section

/-!
# DLMF §9.8(iii): monotonicity

"As `x` increases from `−∞` to `0`, each of the functions `M(x)`, `M′(x)`, `|x|^{−1/4}N(x)`,
`M(x)N(x)`, `θ′(x)`, `ϕ′(x)` is increasing, and each of the functions `|x|^{1/4}M(x)`, `θ(x)`,
`ϕ(x)` is decreasing." (`dlmf_9_8_iii`; all strictly.)

DLMF cites Olver (1997b, p. 404). Here everything comes from the integral
`M² = π^{−3/2} J_{−1/2}` (`airyM_sq_eq_integral`), its derivatives `2MM′ = π^{−3/2} J_{1/2}`,
`2(N² + xM²) = π^{−3/2} J_{3/2}` (all positive), and the relation
`J_{5/2} = 4xJ_{1/2} + 2J_{−1/2}`:

* `(√|x| M²)′ = −π^{−3/2} J_{5/2}/(4√|x|) < 0`, and `J_{−1/2}(x) ≤ Γ(1/2)|x|^{−1/2}` gives
  `√|x| M² < 1/π`, which is `M″ = xM + π⁻²M⁻³ > 0`;
* `(N²/√|x|)′ = π^{−3/2} (J_{3/2} + |x| J_{5/2})/(4|x|^{3/2}) > 0`;
* `(MN)′ = MM′(N² + xM²)/(MN) > 0`, `ϕ″ = (N² − 2x²MM′)/(πN⁴) > 0`.
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The derivatives of `M²` as integrals -/

theorem hasDerivAt_airyNichJ' {a b : ℝ} (ha : -1 < a) (hb : a + 1 = b) (y : ℝ) :
    HasDerivAt (airyNichJ a) (airyNichJ b y) y := by
  rw [← hb]; exact hasDerivAt_airyNichJ ha y

/-- `2MM′ = 2P = π^{−3/2} J_{1/2}`. -/
theorem two_airyP_eq (x : ℝ) : 2 * airyP x = 1 / (π * Real.sqrt π) * airyNichJ (1 / 2) x := by
  have h1 := hasDerivAt_airyM_sq x
  have h2 := (hasDerivAt_airyNichJ' (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    x).const_mul (1 / (π * Real.sqrt π))
  have he : (fun y => airyM y ^ 2) = fun y => 1 / (π * Real.sqrt π) * airyNichJ (-1 / 2) y :=
    funext airyM_sq_eq_integral
  rw [he] at h1
  exact h1.unique h2

/-- `2(N² + xM²) = π^{−3/2} J_{3/2}`. -/
theorem two_airyN_sq_add (x : ℝ) :
    2 * (airyN x ^ 2 + x * airyM x ^ 2) = 1 / (π * Real.sqrt π) * airyNichJ (3 / 2) x := by
  have h1 := (hasDerivAt_airyP x).const_mul 2
  have h2 := (hasDerivAt_airyNichJ' (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
    x).const_mul (1 / (π * Real.sqrt π))
  have he : (fun y => 2 * airyP y) = fun y => 1 / (π * Real.sqrt π) * airyNichJ (1 / 2) y :=
    funext two_airyP_eq
  rw [he] at h1
  exact h1.unique h2

theorem airy_c_pos : 0 < 1 / (π * Real.sqrt π) := by
  have := Real.sqrt_pos.2 Real.pi_pos; have := Real.pi_pos; positivity

/-- `MM′ = P > 0`. -/
theorem airyP_pos (x : ℝ) : 0 < airyP x := by
  have h := two_airyP_eq x
  have := mul_pos airy_c_pos (airyNichJ_pos (by norm_num : (-1 : ℝ) < 1 / 2) x)
  linarith

/-- `N² + xM² > 0`. -/
theorem airyN_sq_add_pos (x : ℝ) : 0 < airyN x ^ 2 + x * airyM x ^ 2 := by
  have h := two_airyN_sq_add x
  have := mul_pos airy_c_pos (airyNichJ_pos (by norm_num : (-1 : ℝ) < 3 / 2) x)
  linarith

theorem deriv_airyM_pos (x : ℝ) : 0 < deriv airyM x := by
  rw [deriv_airyM]; exact div_pos (airyP_pos x) (airyM_pos x)

/-! ### `√|x| M²` -/

/-- `√|x| M²(x)` -/
noncomputable def airyMScaled (x : ℝ) : ℝ := Real.sqrt (-x) * airyM x ^ 2

theorem hasDerivAt_sqrt_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun y => Real.sqrt (-y)) (-(1 / (2 * Real.sqrt (-x)))) x := by
  have h := ((hasDerivAt_neg x).sqrt (by linarith : -x ≠ 0))
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_airyMScaled {x : ℝ} (hx : x < 0) :
    HasDerivAt airyMScaled (-(1 / (2 * Real.sqrt (-x))) * airyM x ^ 2 +
      Real.sqrt (-x) * (2 * airyP x)) x :=
  (hasDerivAt_sqrt_neg hx).mul (hasDerivAt_airyM_sq x)

theorem deriv_airyMScaled_neg {x : ℝ} (hx : x < 0) : deriv airyMScaled x < 0 := by
  rw [(hasDerivAt_airyMScaled hx).deriv, airyM_sq_eq_integral, two_airyP_eq]
  have hode := airyNichJ_ode x
  have h52 := mul_pos airy_c_pos (airyNichJ_pos (by norm_num : (-1 : ℝ) < 5 / 2) x)
  set c := 1 / (π * Real.sqrt π)
  set A := airyNichJ (-1 / 2) x
  set B := airyNichJ (1 / 2) x
  set D := airyNichJ (5 / 2) x
  set s := Real.sqrt (-x) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = -x := Real.sq_sqrt (by linarith)
  have hx2 : x = -s ^ 2 := by linarith
  have hD : D = 2 * A - 4 * s ^ 2 * B := by rw [hx2] at hode; linarith
  have key : -(1 / (2 * s)) * (c * A) + s * (c * B) = -(c * D) / (4 * s) := by
    rw [hD]; field_simp; ring
  rw [key]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem continuousOn_airyMScaled : ContinuousOn airyMScaled (Iio 0) := by
  unfold airyMScaled
  exact ((Real.continuous_sqrt.comp continuous_neg).mul (continuous_airyM.pow 2)).continuousOn

theorem airyMScaled_strictAntiOn : StrictAntiOn airyMScaled (Iio 0) :=
  strictAntiOn_of_deriv_neg (convex_Iio 0) continuousOn_airyMScaled
    (fun x hx => by rw [interior_Iio] at hx; exact deriv_airyMScaled_neg hx)

/-- `J_{−1/2}(x) ≤ Γ(1/2) |x|^{−1/2}`, i.e. `√|x| M² ≤ 1/π`. -/
theorem airyMScaled_le {x : ℝ} (hx : x < 0) : airyMScaled x ≤ 1 / π := by
  have hint : IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(-x * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ) - 1) (p := 1) (b := -x)
      (by norm_num) one_pos (by linarith)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]; ring_nf
  have hle : airyNichJ (-1 / 2) x ≤ ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(-x * t)) :=
    setIntegral_mono_on (integrableOn_airyNichF (by norm_num) x) hint measurableSet_Ioi
      fun t ht => by
        have ht0 : (0 : ℝ) < t := ht
        simp only [airyNichF]
        rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [pow_pos ht0 3]))
          (by positivity)
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by linarith),
    Real.Gamma_one_half_eq] at hle
  have hs0 : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hr : (1 / -x) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (-x) := by
    rw [Real.div_rpow (by norm_num) (by linarith), Real.one_rpow, ← Real.sqrt_eq_rpow]
  rw [hr] at hle
  unfold airyMScaled
  rw [airyM_sq_eq_integral]
  have hp := Real.pi_pos
  calc Real.sqrt (-x) * (1 / (π * Real.sqrt π) * airyNichJ (-1 / 2) x)
      ≤ Real.sqrt (-x) * (1 / (π * Real.sqrt π) * (1 / Real.sqrt (-x) * Real.sqrt π)) := by
        gcongr
    _ = 1 / π := by field_simp

/-- `√|x| M² < 1/π` for `x < 0`. -/
theorem airyMScaled_lt {x : ℝ} (hx : x < 0) : airyMScaled x < 1 / π :=
  (airyMScaled_strictAntiOn (show x - 1 ∈ Iio (0 : ℝ) by simp; linarith) hx (by linarith)).trans_le
    (airyMScaled_le (by linarith))

/-- `M″ = xM + π⁻²M⁻³ > 0` for `x < 0`. -/
theorem deriv_deriv_airyM_pos {x : ℝ} (hx : x < 0) : 0 < deriv (deriv airyM) x := by
  rw [(dlmf_9_8_18 x).1]
  have h := airyMScaled_lt hx
  unfold airyMScaled at h
  have hM := airyM_pos x
  have hs0 : 0 ≤ Real.sqrt (-x) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
  have hp := Real.pi_pos
  -- `π √|x| M² < 1` squared: `π² |x| M⁴ < 1`
  have h1 : π * (Real.sqrt (-x) * airyM x ^ 2) < 1 := by
    rw [lt_div_iff₀ hp] at h; linarith
  have h2 : π ^ 2 * (-x) * airyM x ^ 4 < 1 := by
    have h0 : 0 ≤ π * (Real.sqrt (-x) * airyM x ^ 2) := by positivity
    have := mul_self_lt_mul_self h0 h1
    nlinarith
  have hM3 : 0 < airyM x ^ 3 := pow_pos hM 3
  rw [show x * airyM x + π⁻¹ ^ 2 * (airyM x ^ 3)⁻¹ =
    (1 - π ^ 2 * (-x) * airyM x ^ 4) / (π ^ 2 * airyM x ^ 3) by field_simp; ring]
  exact div_pos (by linarith) (mul_pos (pow_pos hp 2) hM3)

/-! ### `N²/√|x|` -/

/-- `N²(x)/√|x|` -/
noncomputable def airyNScaled (x : ℝ) : ℝ := airyN x ^ 2 / Real.sqrt (-x)

/-- `N² − 4x²MM′ = π^{−3/2}(J_{3/2} − xJ_{5/2})/2`. -/
theorem airyN_sq_sub_eq (x : ℝ) :
    airyN x ^ 2 - 4 * x ^ 2 * airyP x = 1 / (π * Real.sqrt π) / 2 *
      (airyNichJ (3 / 2) x - x * airyNichJ (5 / 2) x) := by
  have hP := two_airyP_eq x
  have hN := two_airyN_sq_add x
  have hM := airyM_sq_eq_integral x
  have hode := airyNichJ_ode x
  set c := 1 / (π * Real.sqrt π)
  linear_combination (1 / 2 : ℝ) * hN - x * hM - 2 * x ^ 2 * hP + (c * x / 2) * hode

theorem airyN_sq_sub_pos {x : ℝ} (hx : x < 0) : 0 < airyN x ^ 2 - 4 * x ^ 2 * airyP x := by
  rw [airyN_sq_sub_eq]
  have h32 := airyNichJ_pos (by norm_num : (-1 : ℝ) < 3 / 2) x
  have h52 := airyNichJ_pos (by norm_num : (-1 : ℝ) < 5 / 2) x
  have := airy_c_pos
  have : 0 < airyNichJ (3 / 2) x - x * airyNichJ (5 / 2) x := by nlinarith
  positivity

theorem deriv_airyNScaled_pos {x : ℝ} (hx : x < 0) : 0 < deriv airyNScaled x := by
  have hs0 : 0 < Real.sqrt (-x) := Real.sqrt_pos.2 (by linarith)
  have h := (hasDerivAt_airyN_sq x).div (hasDerivAt_sqrt_neg hx) hs0.ne'
  rw [show airyNScaled = (fun y => airyN y ^ 2) / (fun y => Real.sqrt (-y)) from rfl, h.deriv]
  have hpos := airyN_sq_sub_pos hx
  set s := Real.sqrt (-x) with hs
  have hs2 : s ^ 2 = -x := Real.sq_sqrt (by linarith)
  have hx2 : x = -s ^ 2 := by linarith
  have key : (2 * x * airyP x * s - airyN x ^ 2 * -(1 / (2 * s))) / s ^ 2 =
      (airyN x ^ 2 - 4 * x ^ 2 * airyP x) / (2 * s ^ 3) := by
    rw [hx2]; field_simp; ring
  rw [key]
  exact div_pos hpos (by positivity)

theorem continuousOn_airyNScaled : ContinuousOn airyNScaled (Iio 0) := by
  unfold airyNScaled
  refine (continuous_airyN.pow 2).continuousOn.div
    (Real.continuous_sqrt.comp continuous_neg).continuousOn fun x hx => ?_
  exact (Real.sqrt_pos.2 (by simp at hx; linarith)).ne'

theorem airyNScaled_strictMonoOn : StrictMonoOn airyNScaled (Iio 0) :=
  strictMonoOn_of_deriv_pos (convex_Iio 0) continuousOn_airyNScaled
    (fun x hx => by rw [interior_Iio] at hx; exact deriv_airyNScaled_pos hx)

/-! ### §9.8(iii) -/

theorem airyM_strictMono : StrictMono airyM :=
  strictMono_of_deriv_pos deriv_airyM_pos

theorem deriv_airyM_strictMonoOn : StrictMonoOn (deriv airyM) (Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) ?_
    (fun x hx => by rw [interior_Iic] at hx; exact deriv_deriv_airyM_pos hx)
  rw [deriv_airyM_eq]
  exact (Continuous.div (continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyP x).continuousAt)
    continuous_airyM fun x => (airyM_pos x).ne').continuousOn

theorem airyM_mul_airyN_strictMono : StrictMono fun x => airyM x * airyN x := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [show (fun x => airyM x * airyN x) = airyM * airyN from rfl,
    ((hasDerivAt_airyM x).mul (hasDerivAt_airyN x)).deriv]
  have hM := airyM_pos x
  have hN := airyN_pos x
  have hP := airyP_pos x
  have hQ := airyN_sq_add_pos x
  have : (airyP x / airyM x) * airyN x + airyM x * (x * airyP x / airyN x) =
      airyP x * (airyN x ^ 2 + x * airyM x ^ 2) / (airyM x * airyN x) := by
    field_simp
  rw [show (Airy.Ai x * Airy.AiD x + Airy.Bi x * Airy.BiD x) = airyP x from rfl, this]
  exact div_pos (mul_pos hP hQ) (mul_pos hM hN)

theorem deriv_airyTheta_strictMono : StrictMono (deriv airyTheta) := by
  intro x y hxy
  rw [deriv_airyTheta, deriv_airyTheta]
  have hx := airyM_pos x
  have hy := airyM_pos y
  have hlt := airyM_strictMono hxy
  have hp := Real.pi_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_lt_pow_left₀ hlt hx.le two_ne_zero]

theorem deriv_airyPhi_strictMonoOn : StrictMonoOn (deriv airyPhi) (Iic 0) := by
  have hd : deriv airyPhi = fun x => x / (π * airyN x ^ 2) := funext deriv_airyPhi
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) ?_ (fun x hx => ?_)
  · rw [hd]
    exact (continuous_id.div (continuous_const.mul (continuous_airyN.pow 2))
      fun x => (mul_pos Real.pi_pos (pow_pos (airyN_pos x) 2)).ne').continuousOn
  · rw [interior_Iic] at hx
    have hx' : x < 0 := hx
    have hN := airyN_pos x
    have hp := Real.pi_pos
    have hπN : 0 < π * airyN x ^ 2 := mul_pos hp (pow_pos hN 2)
    have h := (hasDerivAt_id x).div ((hasDerivAt_airyN_sq x).const_mul π) hπN.ne'
    rw [hd, show (fun x => x / (π * airyN x ^ 2)) =
      (id / fun y => π * airyN y ^ 2) from rfl, h.deriv]
    have hsub := airyN_sq_sub_pos hx'
    have hP := airyP_pos x
    simp only [id]
    refine div_pos ?_ (pow_pos hπN 2)
    have : 0 ≤ x ^ 2 * airyP x := mul_nonneg (sq_nonneg x) hP.le
    nlinarith

theorem airyTheta_strictAnti : StrictAnti airyTheta :=
  strictAnti_of_deriv_neg fun x => by
    rw [deriv_airyTheta]
    have := airyM_pos x; have := Real.pi_pos
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem airyPhi_strictAntiOn : StrictAntiOn airyPhi (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_airyPhi.continuousOn fun x hx => by
    rw [interior_Iic] at hx
    rw [deriv_airyPhi]
    have := airyN_pos x; have := Real.pi_pos
    exact div_neg_of_neg_of_pos hx (by positivity)

/-- `(|x|^{1/4} M)² = √|x| M²`. -/
theorem quarter_mul_sq {x m : ℝ} (hx : 0 ≤ -x) :
    ((-x) ^ (1 / 4 : ℝ) * m) ^ 2 = Real.sqrt (-x) * m ^ 2 := by
  rw [mul_pow, ← Real.rpow_natCast ((-x) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- `(|x|^{−1/4} N)² = N²/√|x|`. -/
theorem neg_quarter_mul_sq {x m : ℝ} (hx : 0 < -x) :
    ((-x) ^ (-(1 / 4) : ℝ) * m) ^ 2 = m ^ 2 / Real.sqrt (-x) := by
  rw [mul_pow, ← Real.rpow_natCast ((-x) ^ (-(1 / 4) : ℝ)) 2, ← Real.rpow_mul hx.le,
    show (-(1 / 4) : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm]

/-- **DLMF §9.8(iii)**: on `x ≤ 0` (`x < 0` for the scaled ones), `M`, `M′`, `|x|^{−1/4}N`,
`MN`, `θ′`, `ϕ′` increase and `|x|^{1/4}M`, `θ`, `ϕ` decrease, all strictly. -/
theorem dlmf_9_8_iii :
    StrictMonoOn airyM (Iic 0) ∧ StrictMonoOn (deriv airyM) (Iic 0) ∧
      StrictMonoOn (fun x => (-x) ^ (-(1 / 4) : ℝ) * airyN x) (Iio 0) ∧
      StrictMonoOn (fun x => airyM x * airyN x) (Iic 0) ∧
      StrictMonoOn (deriv airyTheta) (Iic 0) ∧ StrictMonoOn (deriv airyPhi) (Iic 0) ∧
      StrictAntiOn (fun x => (-x) ^ (1 / 4 : ℝ) * airyM x) (Iio 0) ∧
      StrictAntiOn airyTheta (Iic 0) ∧ StrictAntiOn airyPhi (Iic 0) := by
  refine ⟨airyM_strictMono.strictMonoOn _, deriv_airyM_strictMonoOn, ?_,
    airyM_mul_airyN_strictMono.strictMonoOn _, deriv_airyTheta_strictMono.strictMonoOn _,
    deriv_airyPhi_strictMonoOn, ?_, airyTheta_strictAnti.strictAntiOn _, airyPhi_strictAntiOn⟩
  · intro x hx y hy hxy
    have hx' : (0 : ℝ) < -x := by simp at hx; linarith
    have hy' : (0 : ℝ) < -y := by simp at hy; linarith
    have h := airyNScaled_strictMonoOn hx hy hxy
    unfold airyNScaled at h
    rw [← neg_quarter_mul_sq hx', ← neg_quarter_mul_sq hy'] at h
    exact (pow_lt_pow_iff_left₀ (mul_nonneg (by positivity) (airyN_pos x).le)
      (mul_nonneg (by positivity) (airyN_pos y).le) two_ne_zero).1 h
  · intro x hx y hy hxy
    have hx' : (0 : ℝ) < -x := by simp at hx; linarith
    have hy' : (0 : ℝ) < -y := by simp at hy; linarith
    have h := airyMScaled_strictAntiOn hx hy hxy
    unfold airyMScaled at h
    rw [← quarter_mul_sq hx'.le, ← quarter_mul_sq hy'.le] at h
    exact (pow_lt_pow_iff_left₀ (mul_nonneg (by positivity) (airyM_pos y).le)
      (mul_nonneg (by positivity) (airyM_pos x).le) two_ne_zero).1 h

end Azurite.DLMF
