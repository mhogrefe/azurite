/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section5Saddle
public import Azurite.Texts.DLMF.Chapter9.Section3

@[expose] public section

/-!
# DLMF 9.5.6 (Reid)

**9.5.6** (`dlmf_9_5_6`): `Ai(z) = (√3/2π) ∫_0^∞ exp(−t³/3 − z³/(3t³)) dt`, `|ph z| < π/6`.

* A uniqueness lemma (`airy_eq_of_bounded`): a real solution of `w″ = xw` on `x > 0` that is
  bounded on `[1, ∞)` and tends to `L` at `0⁺` is `(L/Ai(0)) Ai`. Writing
  `w = π(𝒲{w, Bi} Ai − 𝒲{w, Ai} Bi)` with constant Wronskians, boundedness kills the `Bi` part
  (`Bi → ∞`, `Ai` bounded by 9.5.7: `abs_airyAi_le`).
* For real `x > 0`, `G(x) = ∫_0^∞ e^{−t³/3 − x³/(3t³)} dt` has `G′ = −x² J₁`, `G″ = −2xJ₁ + x⁴J₂`
  with `J_k = ∫ t^{−3k} e^{…}`, and `x⁴J₂ − 2xJ₁ − xJ₀ = x ∫ d/dt(t^{−2}e^{…}) dt = 0`; `G` is
  bounded and `G(0⁺) = ∫ e^{−t³/3} = 3^{−2/3}Γ(1/3)`.
* The complex case by the identity theorem on `ℜz > 0, |ℑz| < ℜz/√3` (where `ℜ z³ > 0`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### `Ai` is bounded on `[1, ∞)` -/

/-- `|Ai(x)| ≤ (1/π) ∫_0^∞ e^{−t²} dt` for `x ≥ 1`, from 9.5.7. -/
theorem abs_airyAi_le {x : ℝ} (hx : 1 ≤ x) :
    |Airy.Ai x| ≤ 1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t ^ 2) := by
  set a := Real.sqrt x with ha
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_sqrt.2 hx
  have ha0 : 0 < a := by linarith
  have hx2 : a ^ 2 = x := Real.sq_sqrt (by linarith)
  have h := airyAi_saddle_real ha0
  rw [hx2, airyAi_ofReal] at h
  have hn : |Airy.Ai x| = ‖cexp (-(2 / 3 * (a : ℂ) ^ 3)) / π * airySaddleI a‖ := by
    rw [← h, Complex.norm_real, Real.norm_eq_abs]
  rw [hn, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h1 : ‖cexp (-(2 / 3 * (a : ℂ) ^ 3))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, show (a : ℂ) ^ 3 = ((a ^ 3 : ℝ) : ℂ) by push_cast; ring]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    norm_num
    positivity
  have h2 : ‖airySaddleI a‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t ^ 2) :=
    norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq one_pos).integrableOn)
      (Eventually.of_forall fun t => norm_airySaddleK_le (by simpa using ha1) t)
  have h3 : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  calc ‖cexp (-(2 / 3 * (a : ℂ) ^ 3))‖ / π * ‖airySaddleI a‖
      ≤ 1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t ^ 2) := by
        gcongr

/-! ### Uniqueness -/

/-- A real solution of `w″ = xw` on `x > 0`, bounded on `[1, ∞)`, with `w(0⁺) = L`, is
`(L/Ai(0)) Ai`. -/
theorem airy_eq_of_bounded {w w' : ℝ → ℝ} (h1 : ∀ x, 0 < x → HasDerivAt w (w' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt w' (x * w x) x) {B : ℝ} (hB : ∀ x, 1 ≤ x → |w x| ≤ B)
    {L : ℝ} (hL : Tendsto w (𝓝[>] 0) (𝓝 L)) {x : ℝ} (hx : 0 < x) :
    w x = L / Airy.c₁ * Airy.Ai x := by
  set W1 : ℝ → ℝ := fun x => w x * Airy.AiD x - w' x * Airy.Ai x with hW1
  set W2 : ℝ → ℝ := fun x => w x * Airy.BiD x - w' x * Airy.Bi x with hW2
  have hd1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W1 0 x := fun x hx => by
    have h := ((h1 x hx).mul (Airy.hasDerivAt_AiD x)).sub ((h2 x hx).mul (Airy.hasDerivAt_Ai x))
    exact h.congr_deriv (by ring)
  have hd2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W2 0 x := fun x hx => by
    have h := ((h1 x hx).mul (Airy.hasDerivAt_BiD x)).sub ((h2 x hx).mul (Airy.hasDerivAt_Bi x))
    exact h.congr_deriv (by ring)
  have hc : ∀ (W : ℝ → ℝ), (∀ x ∈ Ioi (0 : ℝ), HasDerivAt W 0 x) →
      ∀ x ∈ Ioi (0 : ℝ), W x = W 1 := fun W hd x hx =>
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx (by norm_num : (1 : ℝ) ∈ Ioi 0)
  have hrep : ∀ x ∈ Ioi (0 : ℝ), w x = π * (W2 1 * Airy.Ai x - W1 1 * Airy.Bi x) := by
    intro x hx
    rw [← hc W1 hd1 x hx, ← hc W2 hd2 x hx]
    have hW := Airy.wronskian_Ai_Bi x
    have hp := Real.pi_ne_zero
    simp only [hW1, hW2]
    field_simp at hW
    linear_combination (-(w x)) * hW
  -- the `Bi` component vanishes
  have hW10 : W1 1 = 0 := by
    by_contra hne
    set K := π * |W2 1| * (1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t ^ 2)) + B with hK
    have hev := (tendsto_airyBi_atTop.eventually_gt_atTop (K / (π * |W1 1|))).and
      (eventually_ge_atTop 1)
    obtain ⟨y, hy1, hy2⟩ := hev.exists
    have hpos : 0 < π * |W1 1| := mul_pos Real.pi_pos (abs_pos.2 hne)
    have hBi : 0 < Airy.Bi y := by
      have h1 := airyBi_ge (by linarith : (0 : ℝ) ≤ y)
      have h2 := airyBi_zero_pos
      have h3 : 0 ≤ Real.sqrt 3 * Airy.c₂ * y := by
        have := Airy.c₂_pos
        have : (0 : ℝ) ≤ y := by linarith
        positivity
      linarith
    have e := hrep y (by simp; linarith)
    have hwy := hB y hy2
    have hAi := abs_airyAi_le hy2
    have : π * |W1 1| * Airy.Bi y ≤ K := by
      have h' : π * W1 1 * Airy.Bi y = π * W2 1 * Airy.Ai y - w y := by linear_combination e
      calc π * |W1 1| * Airy.Bi y = |π * W1 1 * Airy.Bi y| := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hBi]
        _ = |π * W2 1 * Airy.Ai y - w y| := by rw [h']
        _ ≤ |π * W2 1 * Airy.Ai y| + |w y| := abs_sub _ _
        _ ≤ K := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, hK]
            have := mul_le_mul_of_nonneg_left hAi
              (by positivity : (0 : ℝ) ≤ π * |W2 1|)
            linarith
    rw [div_lt_iff₀ hpos] at hy1
    linarith
  -- the value at `0⁺`
  have hlim : Tendsto (fun x => π * W2 1 * Airy.Ai x) (𝓝[>] 0) (𝓝 (π * W2 1 * Airy.c₁)) := by
    have := ((Airy.hasDerivAt_Ai 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (π * W2 1)
    simpa using this
  have hL' : Tendsto w (𝓝[>] 0) (𝓝 (π * W2 1 * Airy.c₁)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hrep y hy, hW10]; ring
  have hLeq := tendsto_nhds_unique hL hL'
  have hc1 := Airy.c₁_pos.ne'
  rw [hrep x hx, hW10, hLeq]
  field_simp
  ring

/-! ### The real integral -/

/-- `e^{−t³/3 − x³/(3t³)}`. -/
noncomputable def reidE (x t : ℝ) : ℝ := Real.exp (-(t ^ 3 / 3) - x ^ 3 / 3 * (t ^ 3)⁻¹)

/-- `J_k(x) = ∫_0^∞ t^{−3k} e^{−t³/3 − x³/(3t³)} dt`. -/
noncomputable def reidJ (k : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ((t ^ 3)⁻¹) ^ k * reidE x t

/-- `u^k e^{−cu} ≤ k!/c^k` for `u ≥ 0`, `c > 0`. -/
theorem pow_mul_exp_neg_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-(c * u)) ≤ k ! / c ^ k := by
  have h := Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu) k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hck : 0 < c ^ k := pow_pos hc k
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hck]
  rw [div_le_iff₀ hf, mul_pow] at h
  nlinarith

theorem integrableOn_exp_neg_cube :
    IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 3 / 3))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3) (b := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  show t ^ (0 : ℝ) * Real.exp (-(1 / 3) * t ^ (3 : ℝ)) = _
  rw [Real.rpow_zero, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring_nf

/-- `t^{−3k} e^{−t³/3 − x³/(3t³)} ≤ (k!/(x₁³/3)^k) e^{−t³/3}` for `0 < x₁ ≤ x`, `t > 0`. -/
theorem reid_bound {x₁ x : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ((t ^ 3)⁻¹) ^ k * reidE x t ≤ k ! / (x₁ ^ 3 / 3) ^ k * Real.exp (-(t ^ 3 / 3)) := by
  have hu : 0 ≤ (t ^ 3)⁻¹ := by positivity
  have hc : 0 < x₁ ^ 3 / 3 := by positivity
  have h := pow_mul_exp_neg_le hc hu k
  have hx3 : x₁ ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hx₁.le hx 3
  have hE : reidE x t ≤ Real.exp (-(t ^ 3 / 3)) * Real.exp (-(x₁ ^ 3 / 3 * (t ^ 3)⁻¹)) := by
    rw [reidE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : x₁ ^ 3 / 3 * (t ^ 3)⁻¹ ≤ x ^ 3 / 3 * (t ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    linarith
  calc ((t ^ 3)⁻¹) ^ k * reidE x t
      ≤ ((t ^ 3)⁻¹) ^ k * (Real.exp (-(t ^ 3 / 3)) * Real.exp (-(x₁ ^ 3 / 3 * (t ^ 3)⁻¹))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = ((t ^ 3)⁻¹) ^ k * Real.exp (-(x₁ ^ 3 / 3 * (t ^ 3)⁻¹)) * Real.exp (-(t ^ 3 / 3)) := by ring
    _ ≤ k ! / (x₁ ^ 3 / 3) ^ k * Real.exp (-(t ^ 3 / 3)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem continuousOn_reid (k : ℕ) (x : ℝ) :
    ContinuousOn (fun t : ℝ => ((t ^ 3)⁻¹) ^ k * reidE x t) (Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => (t ^ 3)⁻¹) (Ioi 0) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 3 (ne_of_gt ht)
  unfold reidE
  exact (h.pow k).mul (Real.continuous_exp.comp_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => -(t ^ 3 / 3)).continuousOn.sub
      (continuousOn_const.mul h)))

theorem integrableOn_reid (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => ((t ^ 3)⁻¹) ^ k * reidE x t) (Ioi 0) := by
  refine (integrableOn_exp_neg_cube.const_mul (k ! / (x ^ 3 / 3) ^ k)).mono'
    ((continuousOn_reid k x).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.norm_of_nonneg (by unfold reidE; positivity)]
  exact reid_bound hx le_rfl k ht0

/-- `J_k′(x) = −x² J_{k+1}(x)`. -/
theorem hasDerivAt_reidJ (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reidJ k) (-x ^ 2 * reidJ (k + 1) x) x := by
  have hd : ∀ (y t : ℝ), HasDerivAt (fun y => ((t ^ 3)⁻¹) ^ k * reidE y t)
      (-y ^ 2 * (((t ^ 3)⁻¹) ^ (k + 1) * reidE y t)) y := by
    intro y t
    have h : HasDerivAt (fun y : ℝ => -(t ^ 3 / 3) - y ^ 3 / 3 * (t ^ 3)⁻¹)
        (-(3 * y ^ 2 / 3 * (t ^ 3)⁻¹)) y := by
      have := (((hasDerivAt_pow 3 y).div_const 3).mul_const ((t ^ 3)⁻¹)).const_sub (-(t ^ 3 / 3))
      simpa using this
    have h2 := (h.exp).const_mul (((t ^ 3)⁻¹) ^ k)
    refine h2.congr_deriv ?_
    simp only [reidE]
    ring
  set x₁ := x / 2 with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y t => ((t ^ 3)⁻¹) ^ k * reidE y t)
    (F' := fun y t => -y ^ 2 * (((t ^ 3)⁻¹) ^ (k + 1) * reidE y t))
    (x₀ := x) (bound := fun t => (2 * x) ^ 2 * ((k + 1)! / (x₁ ^ 3 / 3) ^ (k + 1) *
      Real.exp (-(t ^ 3 / 3))))
    (Metric.ball_mem_nhds x hx₁0)
    (Eventually.of_forall fun y => (continuousOn_reid k y).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_reid k hx)
    (((continuousOn_reid (k + 1) x).aestronglyMeasurable measurableSet_Ioi).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy => by
      have ht0 : (0 : ℝ) < t := ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy1 : x₁ ≤ y := by rw [hx₁]; linarith
      have hy2 : |y| ≤ 2 * x := by rw [abs_le]; constructor <;> linarith
      rw [norm_mul, norm_neg, norm_pow, Real.norm_eq_abs,
        Real.norm_of_nonneg (by unfold reidE; positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy2 2) (reid_bound hx₁0 hy1 (k + 1) ht0)
        (by unfold reidE; positivity) (by positivity))
    ((integrableOn_exp_neg_cube.const_mul _).const_mul _)
    (Eventually.of_forall fun t y _ => hd y t)
  rw [reidJ, ← integral_const_mul] at *
  exact key.2

/-- `x³J₂ − 2J₁ − J₀ = 0`: the integral of `d/dt (t^{−2} e^{…})`. -/
theorem reidJ_rel {x : ℝ} (hx : 0 < x) :
    x ^ 3 * reidJ 2 x - 2 * reidJ 1 x - reidJ 0 x = 0 := by
  set f : ℝ → ℝ := fun t => (t ^ 2)⁻¹ * reidE x t with hf
  set f' : ℝ → ℝ := fun t => x ^ 3 * (((t ^ 3)⁻¹) ^ 2 * reidE x t) -
    2 * (((t ^ 3)⁻¹) ^ 1 * reidE x t) - ((t ^ 3)⁻¹) ^ 0 * reidE x t with hf'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : (t : ℝ) ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun t : ℝ => (t ^ 3)⁻¹) (-(↑3 * t ^ (3 - 1)) / (t ^ 3) ^ 2) t :=
      (hasDerivAt_pow 3 t).fun_inv (pow_ne_zero 3 ht0)
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 3 / 3) - x ^ 3 / 3 * (t ^ 3)⁻¹)
        (-(3 * t ^ 2 / 3) - x ^ 3 / 3 * (-(↑3 * t ^ (3 - 1)) / (t ^ 3) ^ 2)) t :=
      ((hasDerivAt_pow 3 t).div_const 3).neg.sub (h1.const_mul _)
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(↑2 * t ^ (2 - 1)) / (t ^ 2) ^ 2) t :=
      (hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht0)
    have h := h3.mul h2.exp
    refine h.congr_deriv ?_
    simp only [hf', reidE]
    norm_num
    field_simp
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    (((integrableOn_reid 2 hx).const_mul _).sub ((integrableOn_reid 1 hx).const_mul _)).sub
      (integrableOn_reid 0 hx)
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : 0 < x ^ 3 / 3 := by positivity
    have hlim : Tendsto (fun t : ℝ => t * (1 / (x ^ 3 / 3))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => t * (1 / (x ^ 3 / 3)) := by fun_prop
      have := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_mul] at this
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [hf, reidE]; positivity
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hb := pow_mul_exp_neg_le hc (by positivity : (0 : ℝ) ≤ (t ^ 3)⁻¹) 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hb
      have hE : reidE x t ≤ Real.exp (-(x ^ 3 / 3 * (t ^ 3)⁻¹)) := by
        rw [reidE]; refine Real.exp_le_exp.2 ?_
        have : 0 ≤ t ^ 3 / 3 := by positivity
        linarith
      simp only [hf]
      have e : (t ^ 2)⁻¹ = t * (t ^ 3)⁻¹ := by field_simp
      rw [e]
      calc t * (t ^ 3)⁻¹ * reidE x t ≤ t * ((t ^ 3)⁻¹ * Real.exp (-(x ^ 3 / 3 * (t ^ 3)⁻¹))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity))
              ht0.le
        _ ≤ t * (1 / (x ^ 3 / 3)) := mul_le_mul_of_nonneg_left hb ht0.le
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hf0 : f 0 = 0 := by simp [hf]
    rw [ContinuousWithinAt, hf0]
    exact h0
  have htop : Tendsto f atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop (by norm_num)).inv_tendsto_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [hf, reidE]; positivity
    · filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [hf]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [reidE, Real.exp_le_one_iff]
      have : 0 ≤ x ^ 3 / 3 * (t ^ 3)⁻¹ := by positivity
      have : 0 ≤ t ^ 3 / 3 := by positivity
      linarith
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0, sub_zero] at key
  rw [hf', integral_sub, integral_sub, integral_const_mul, integral_const_mul] at key
  · simpa [reidJ] using key
  · exact (integrableOn_reid 2 hx).const_mul _
  · exact (integrableOn_reid 1 hx).const_mul _
  · exact ((integrableOn_reid 2 hx).const_mul _).sub ((integrableOn_reid 1 hx).const_mul _)
  · exact integrableOn_reid 0 hx

/-- `∫_0^∞ e^{−t³/3} dt = 3^{−2/3} Γ(1/3)`. -/
theorem integral_exp_neg_cube :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3)) = (3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := 0) (b := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have e : ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3)) =
      ∫ t in Ioi (0 : ℝ), t ^ (0 : ℝ) * Real.exp (-(1 / 3) * t ^ (3 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_zero, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [e, h, show (-(0 + 1) / 3 : ℝ) = -(1 / 3) by norm_num, show ((0 : ℝ) + 1) / 3 = 1 / 3 by norm_num,
    one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
    show -(2 / 3 : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub_one (by norm_num)]
  ring

/-- `J₀(x) → ∫ e^{−t³/3}` as `x → 0⁺`. -/
theorem tendsto_reidJ_zero :
    Tendsto (reidJ 0) (𝓝[>] 0) (𝓝 ((3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3))) := by
  rw [← integral_exp_neg_cube]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(t ^ 3 / 3)))
    (Eventually.of_forall fun x => (continuousOn_reid 0 x).aestronglyMeasurable measurableSet_Ioi)
    ?_ integrableOn_exp_neg_cube ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    have hx0 : (0 : ℝ) < x := hx
    rw [pow_zero, one_mul, Real.norm_of_nonneg (by unfold reidE; positivity), reidE]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ x ^ 3 / 3 * (t ^ 3)⁻¹ := by positivity
    linarith
  · refine Eventually.of_forall fun t => ?_
    have hc : Continuous fun x : ℝ => ((t ^ 3)⁻¹) ^ 0 * reidE x t := by unfold reidE; fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [reidE] using this

/-- **9.5.6 for real `x > 0`**: `Ai(x) = (√3/2π) ∫_0^∞ e^{−t³/3 − x³/(3t³)} dt`. -/
theorem airyAi_reid_real {x : ℝ} (hx : 0 < x) :
    Airy.Ai x = Real.sqrt 3 / (2 * π) * reidJ 0 x := by
  have h1 : ∀ y, 0 < y → HasDerivAt (reidJ 0) (-y ^ 2 * reidJ 1 y) y :=
    fun y hy => hasDerivAt_reidJ 0 hy
  have h2 : ∀ y, 0 < y → HasDerivAt (fun y => -y ^ 2 * reidJ 1 y) (y * reidJ 0 y) y := by
    intro y hy
    have h := ((hasDerivAt_pow 2 y).fun_neg.fun_mul (hasDerivAt_reidJ 1 hy))
    refine h.congr_deriv ?_
    have hrel := reidJ_rel hy
    simp only [Nat.cast_ofNat, show (1 + 1 : ℕ) = 2 from rfl]
    linear_combination y * hrel
  have hB : ∀ y, 1 ≤ y → |reidJ 0 y| ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith
    have hnn : 0 ≤ reidJ 0 y :=
      setIntegral_nonneg measurableSet_Ioi fun t _ => by rw [reidE]; positivity
    rw [abs_of_nonneg hnn]
    unfold reidJ
    refine setIntegral_mono_on (integrableOn_reid 0 hy0) integrableOn_exp_neg_cube
      measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    rw [pow_zero, one_mul, reidE]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ y ^ 3 / 3 * (t ^ 3)⁻¹ := by positivity
    linarith
  have h := airy_eq_of_bounded h1 h2 hB tendsto_reidJ_zero hx
  have hc1 := airy_c_eq.1
  have hg : 0 < (3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [h, hc1]
  field_simp

/-! ### The complex case -/

/-- The integrand of 9.5.6 for complex `z`. -/
noncomputable def reidEc (z : ℂ) (t : ℝ) : ℂ :=
  cexp (-((t : ℂ) ^ 3 / 3) - z ^ 3 / 3 * ((t : ℂ) ^ 3)⁻¹)

/-- `∫_0^∞ exp(−t³/3 − z³/(3t³)) dt`. -/
noncomputable def reidG (z : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), reidEc z t

/-- The region `|ph z| < π/6` without `0`: `√3 |ℑz| < ℜz`. -/
def reidU : Set ℂ := {z | Real.sqrt 3 * |z.im| < z.re}

theorem isOpen_reidU : IsOpen reidU :=
  isOpen_lt (by fun_prop) Complex.continuous_re

theorem convex_reidU : Convex ℝ reidU := by
  intro z hz w hw a b ha hb hab
  simp only [reidU, mem_ofPred_eq] at hz hw ⊢
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have h1 : |a * z.im + b * w.im| ≤ a * |z.im| + b * |w.im| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab; subst hab; simpa using hw
  · have := mul_lt_mul_of_pos_left hz ha'
    have := mul_le_mul_of_nonneg_left hw.le hb
    nlinarith [mul_le_mul_of_nonneg_left h1 hs]

theorem one_mem_reidU : (1 : ℂ) ∈ reidU := by simp [reidU]

theorem re_cube_pos {z : ℂ} (hz : z ∈ reidU) : 0 < (z ^ 3).re := by
  simp only [reidU, mem_ofPred_eq] at hz
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < z.re := lt_of_le_of_lt (by positivity) hz
  have hq : 3 * z.im ^ 2 < z.re ^ 2 := by
    have h0 : 0 ≤ Real.sqrt 3 * |z.im| := by positivity
    have := mul_lt_mul'' hz hz h0 h0
    rw [← sq_abs z.im]
    nlinarith
  have e : (z ^ 3).re = z.re * (z.re ^ 2 - 3 * z.im ^ 2) := by
    simp [pow_succ, mul_re, mul_im]; ring
  rw [e]
  exact mul_pos hp (by linarith)

theorem norm_reidEc {z : ℂ} {t : ℝ} (_ht : 0 < t) :
    ‖reidEc z t‖ = Real.exp (-(t ^ 3 / 3) - (z ^ 3).re / 3 * (t ^ 3)⁻¹) := by
  rw [reidEc, Complex.norm_exp]
  congr 1
  rw [show ((t : ℂ) ^ 3)⁻¹ = (((t ^ 3)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    show (t : ℂ) ^ 3 / 3 = ((t ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring]
  simp only [sub_re, neg_re, ofReal_re, mul_re, div_re, ofReal_im, mul_zero, sub_zero]
  norm_num
  left
  ring

theorem reidEc_bound {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ (z ^ 3).re) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ((t ^ 3)⁻¹) ^ k * ‖reidEc z t‖ ≤ k ! / (δ / 3) ^ k * Real.exp (-(t ^ 3 / 3)) := by
  rw [norm_reidEc ht]
  have hu : 0 ≤ (t ^ 3)⁻¹ := by positivity
  have h := pow_mul_exp_neg_le (by positivity : 0 < δ / 3) hu k
  have hE : Real.exp (-(t ^ 3 / 3) - (z ^ 3).re / 3 * (t ^ 3)⁻¹) ≤
      Real.exp (-(t ^ 3 / 3)) * Real.exp (-(δ / 3 * (t ^ 3)⁻¹)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : δ / 3 * (t ^ 3)⁻¹ ≤ (z ^ 3).re / 3 * (t ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hu
    linarith
  calc ((t ^ 3)⁻¹) ^ k * Real.exp (-(t ^ 3 / 3) - (z ^ 3).re / 3 * (t ^ 3)⁻¹)
      ≤ ((t ^ 3)⁻¹) ^ k * (Real.exp (-(t ^ 3 / 3)) * Real.exp (-(δ / 3 * (t ^ 3)⁻¹))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = ((t ^ 3)⁻¹) ^ k * Real.exp (-(δ / 3 * (t ^ 3)⁻¹)) * Real.exp (-(t ^ 3 / 3)) := by ring
    _ ≤ k ! / (δ / 3) ^ k * Real.exp (-(t ^ 3 / 3)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem continuousOn_reidEc (z : ℂ) : ContinuousOn (reidEc z) (Ioi 0) := by
  have h : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ 3)⁻¹) (Ioi 0) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => pow_ne_zero 3 (ofReal_ne_zero.2 (ne_of_gt ht))
  unfold reidEc
  exact Complex.continuous_exp.comp_continuousOn
    ((by fun_prop : Continuous fun t : ℝ => -((t : ℂ) ^ 3 / 3)).continuousOn.sub
      (continuousOn_const.mul h))

theorem integrableOn_reidEc {z : ℂ} (hz : z ∈ reidU) : IntegrableOn (reidEc z) (Ioi 0) := by
  have hδ := re_cube_pos hz
  refine (integrableOn_exp_neg_cube.const_mul (0 ! / ((z ^ 3).re / 3) ^ 0)).mono'
    ((continuousOn_reidEc z).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have := reidEc_bound hδ le_rfl 0 ht
  simpa using this

theorem differentiableOn_reidG : DifferentiableOn ℂ reidG reidU := by
  intro z₀ hz₀
  have hδ0 := re_cube_pos hz₀
  set δ := (z₀ ^ 3).re / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hV : IsOpen (reidU ∩ {z : ℂ | δ < (z ^ 3).re}) :=
    isOpen_reidU.inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV z₀ ⟨hz₀, by simp only [mem_ofPred_eq]; linarith⟩
  set r := min ε 1 with hr
  have hr0 : 0 < r := lt_min hε one_pos
  have hd : ∀ (z : ℂ) (t : ℝ), 0 < t → HasDerivAt (fun z => reidEc z t)
      (-z ^ 2 * ((t : ℂ) ^ 3)⁻¹ * reidEc z t) z := by
    intro z t _
    have h : HasDerivAt (fun z : ℂ => -((t : ℂ) ^ 3 / 3) - z ^ 3 / 3 * ((t : ℂ) ^ 3)⁻¹)
        (-(↑3 * z ^ (3 - 1) / 3 * ((t : ℂ) ^ 3)⁻¹)) z := by
      have := (((hasDerivAt_pow 3 z).div_const 3).mul_const (((t : ℂ) ^ 3)⁻¹)).const_sub
        (-((t : ℂ) ^ 3 / 3))
      simpa using this
    refine h.cexp.congr_deriv ?_
    simp only [reidEc]
    norm_num
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z t => reidEc z t) (F' := fun z t => -z ^ 2 * ((t : ℂ) ^ 3)⁻¹ * reidEc z t)
    (x₀ := z₀) (bound := fun t => (‖z₀‖ + 1) ^ 2 * (1 ! / (δ / 3) ^ 1 * Real.exp (-(t ^ 3 / 3))))
    (Metric.ball_mem_nhds z₀ hr0)
    (Eventually.of_forall fun z => (continuousOn_reidEc z).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_reidEc hz₀)
    (((continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht =>
      pow_ne_zero 3 (ofReal_ne_zero.2 (ne_of_gt ht)))).mul
      (continuousOn_reidEc z₀)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => by
      have ht0 : (0 : ℝ) < t := ht
      have hzε : z ∈ Metric.ball z₀ ε := Metric.ball_subset_ball (min_le_left _ _) hz
      have hzV := hball hzε
      have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have := norm_le_norm_add_norm_sub' z z₀
        have : r ≤ 1 := min_le_right _ _
        linarith
      rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht0.le]
      have hb := reidEc_bound hδpos hzV.2.le 1 ht0
      rw [pow_one] at hb
      rw [mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz1 2) hb (by positivity)
        (by positivity))
    ((integrableOn_exp_neg_cube.const_mul _).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht z _ => hd z t ht)
  exact key.2.differentiableAt.differentiableWithinAt

theorem reidG_ofReal {x : ℝ} (_hx : 0 < x) : reidG x = (reidJ 0 x : ℂ) := by
  rw [reidG, reidJ, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [reidEc, reidE, pow_zero, one_mul, ofReal_exp]
  push_cast
  ring_nf

theorem mem_reidU_of_arg {z : ℂ} (hz0 : z ≠ 0) (hz : |arg z| < π / 6) : z ∈ reidU := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have ha := abs_lt.1 hz
  have hπ := Real.pi_pos
  have hcos : Real.sqrt 3 / 2 < Real.cos (arg z) := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs (arg z)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hz
  have hsin1 : Real.sin (arg z) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) ha.2
  have hsin2 : -Real.sin (arg z) < 1 / 2 := by
    rw [← Real.sin_neg, ← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  simp only [reidU, mem_ofPred_eq]
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, abs_mul, abs_of_pos hn]
  have hs : |Real.sin (arg z)| < 1 / 2 := abs_lt.2 ⟨by linarith, hsin1⟩
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have := mul_lt_mul_of_pos_left hs (mul_pos h3 hn)
  nlinarith

/-- **DLMF 9.5.6**: `Ai(z) = (√3/2π) ∫_0^∞ exp(−t³/3 − z³/(3t³)) dt`, `|ph z| < π/6`. -/
theorem dlmf_9_5_6 {z : ℂ} (hz : |arg z| < π / 6) :
    airyAi z = Real.sqrt 3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  have e : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) = reidG z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [reidEc]
    congr 1
    ring
  rw [e]
  rcases eq_or_ne z 0 with rfl | hz0
  · have h0 : reidG 0 = (reidJ 0 0 : ℂ) := by
      rw [reidG, reidJ, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [reidEc, reidE, pow_zero, one_mul, ofReal_exp]
      push_cast
      ring_nf
    have hJ : reidJ 0 0 = (3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) := by
      rw [← integral_exp_neg_cube, reidJ]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp [reidE]
    rw [h0, hJ]
    simp only [airyAi, airyF_zero, airyG_zero, mul_one, mul_zero, sub_zero, airy_c_eq.1]
    push_cast
    ring
  · have hU := mem_reidU_of_arg hz0 hz
    have hEq := eqOn_of_eq_on_pos_reals (g := fun z => ((Real.sqrt 3 / (2 * π) : ℝ) : ℂ) * reidG z)
      (differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_reidU)
      (((differentiableOn_const _).mul differentiableOn_reidG).analyticOnNhd isOpen_reidU)
      convex_reidU.isPreconnected isOpen_reidU one_mem_reidU (fun x hx _ => ?_) hU
    · rw [hEq]
      push_cast
      ring
    · rw [airyAi_ofReal, airyAi_reid_real hx, reidG_ofReal hx]
      push_cast
      ring

end Azurite.DLMF
