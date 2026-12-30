/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7AiD
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# DLMF §9.9(i): `Ai` and `Ai′` vanish only on the negative real axis

`Ai(z) ≠ 0` and `Ai′(z) ≠ 0` unless `z` is a negative real number (`airyAi_ne_zero`,
`airyAiD_ne_zero`).

Along the horizontal ray `f(t) = Ai(z₀ + t)`, `t ≥ 0`,
`(f′ f̄)′ = (z₀ + t)|f|² + |f′|²` and `(f f̄′)′ = |f′|² + (z̄₀ + t)|f|²`. If `f(0) = 0` (resp.
`f′(0) = 0`), the product `P` vanishes at `0` and at `+∞` (9.7.5, 9.7.6: `Ai Ai′ = O(e^{−2ζ})`),
while `ℑP/ℑz₀` (if `ℑz₀ ≠ 0`) or `ℜP` (if `z₀ ≥ 0`) is nondecreasing with derivative `|f|²`,
resp. `(ℜz₀ + t)|f|² + |f′|²`. So `f ≡ 0` on `t > 0`, contradicting `2√π z^{1/4} e^{ζ} Ai(z) → 1`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Along a horizontal ray -/

theorem tendsto_arg_add_ofReal (z₀ : ℂ) :
    Tendsto (fun t : ℝ => arg (z₀ + t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => z₀ / t + 1) atTop (𝓝 1) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero).const_mul z₀
    simp only [Complex.ofReal_zero, mul_zero] at this
    simpa [Function.comp, div_eq_mul_inv] using this.add_const 1
  have hc : ContinuousAt arg 1 := continuousAt_arg (by simp [mem_slitPlane_iff])
  have := hc.tendsto.comp h1
  rw [arg_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [show z₀ + t = (t : ℂ) * (z₀ / t + 1) by field_simp, arg_ofReal_mul ht _]

theorem tendsto_norm_add_ofReal (z₀ : ℂ) :
    Tendsto (fun t : ℝ => ‖z₀ + t‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-‖z₀‖) tendsto_id)
  filter_upwards with t
  have := norm_sub_norm_le (t : ℂ) (-z₀)
  rw [norm_neg, sub_neg_eq_add, add_comm, Complex.norm_real, Real.norm_eq_abs] at this
  simp only [id]
  linarith [le_abs_self t]

/-- `ℜζ ≥ ½|ζ|` when `|ph z| ≤ 2π/9`. -/
theorem re_airyZeta_ge {z : ℂ} (hz : z ≠ 0) (ha : |arg z| ≤ 2 * π / 9) :
    ‖airyZeta z‖ / 2 ≤ (airyZeta z).re := by
  set b : ℂ := 3 * ((1 / 2) * log z) with hb
  have hw3 : (z ^ (1 / 2 : ℂ)) ^ 3 = cexp b := by
    rw [cpow_def_of_ne_zero hz, ← Complex.exp_natCast_mul, hb]; push_cast; ring_nf
  have hbre : b.re = 3 / 2 * Real.log ‖z‖ := by
    simp [hb, log_re]; ring
  have hbim : b.im = 3 / 2 * arg z := by
    simp [hb, log_im]; ring
  have hcos : 1 / 2 ≤ Real.cos (3 / 2 * arg z) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have h1 : 3 / 2 * |arg z| ≤ π / 3 := by linarith
    have h2 : 0 ≤ 3 / 2 * |arg z| := by positivity
    calc (1 : ℝ) / 2 = Real.cos (π / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos (3 / 2 * |arg z|) :=
          Real.cos_le_cos_of_nonneg_of_le_pi h2 (by linarith [Real.pi_pos]) h1
  rw [airyZeta_eq, hw3, norm_mul, Complex.norm_exp, hbre]
  have hre : (2 / 3 * cexp b).re = 2 / 3 * (Real.exp b.re * Real.cos b.im) := by
    rw [← Complex.exp_re]; simp
  rw [hre, hbre, hbim]
  have he := Real.exp_pos (3 / 2 * Real.log ‖z‖)
  simp only [norm_div, Complex.norm_ofNat]
  nlinarith

/-- Along `z₀ + t`, eventually: `z ∈ slitPlane`, `|ph z| ≤ 2π/9`, `cos(ph z/2) ≥ 1/2`, and
`|ζ| ≥ K`. -/
theorem eventually_ray (z₀ : ℂ) (K : ℝ) : ∀ᶠ t : ℝ in atTop,
    z₀ + t ∈ slitPlane ∧ |arg (z₀ + t)| ≤ 2 * π / 9 ∧ 1 / 2 ≤ Real.cos (arg (z₀ + t) / 2) ∧
      K ≤ ‖airyZeta (z₀ + t)‖ := by
  have harg := (tendsto_arg_add_ofReal z₀).eventually
    (Metric.closedBall_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * π / 9))
  have hnorm : Tendsto (fun t : ℝ => ‖airyZeta (z₀ + t)‖) atTop atTop := by
    have h := tendsto_norm_add_ofReal z₀
    have h2 : Tendsto (fun t : ℝ => 2 / 3 * Real.sqrt ‖z₀ + t‖ ^ 3) atTop atTop :=
      (((tendsto_pow_atTop (α := ℝ) (by norm_num : (3 : ℕ) ≠ 0)).comp
        (Real.tendsto_sqrt_atTop.comp h)).const_mul_atTop (by norm_num))
    refine h2.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0] with t ht
    have hz0 : z₀ + t ≠ 0 := norm_pos_iff.1 ht
    simp only [norm_airyZeta, airy_norm_cpow_half hz0]
  filter_upwards [harg, hnorm.eventually_ge_atTop K, (tendsto_norm_add_ofReal z₀).eventually_gt_atTop 0]
    with t h1 h2 h3
  have hz0 : z₀ + t ≠ 0 := norm_pos_iff.1 h3
  rw [Real.dist_eq, sub_zero] at h1
  refine ⟨?_, h1, ?_, h2⟩
  · rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => by linarith [Real.pi_pos, show |arg (z₀ + t)| = π by rw [h]; exact abs_of_pos Real.pi_pos], hz0⟩
  · have : |arg (z₀ + t) / 2| ≤ π / 3 := by
      rw [abs_div, abs_two]; linarith [Real.pi_pos]
    calc (1 : ℝ) / 2 = Real.cos (π / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos (|arg (z₀ + t) / 2|) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) this
      _ = Real.cos (arg (z₀ + t) / 2) := Real.cos_abs _

theorem tendsto_norm_airyZeta_ray (z₀ : ℂ) :
    Tendsto (fun t : ℝ => ‖airyZeta (z₀ + t)‖) atTop atTop :=
  tendsto_atTop.2 fun K => (eventually_ray z₀ K).mono fun _ h => h.2.2.2

/-! ### `Ai`, `Ai′` in terms of the normalized remainders -/

theorem airyAi_eq_rem {z : ℂ} (hz : z ≠ 0) :
    airyAi z = airyAiRem 0 z / (2 * Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp (airyZeta z)) := by
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [airyAiRem, Finset.range_zero, Finset.sum_empty, sub_zero]
  field_simp

theorem airyAiD_eq_rem {z : ℂ} (hz : z ≠ 0) :
    airyAiD z = -(airyAiDRem 0 z * z ^ (1 / 4 : ℂ) / (2 * Real.sqrt π * cexp (airyZeta z))) := by
  have hq : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [airyAiDRem, Finset.range_zero, Finset.sum_empty, sub_zero]
  field_simp

theorem airyAiRem_one (z : ℂ) : airyAiRem 1 z = airyAiRem 0 z - 1 := by
  simp [airyAiRem, airyU]

theorem airyAiDRem_one (z : ℂ) : airyAiDRem 1 z = airyAiDRem 0 z - 1 := by
  simp [airyAiDRem, airyV_zero]

/-- Bounds along the ray: eventually `|F_A − 1|, |F_D − 1| ≤ K/|ζ|`. -/
theorem eventually_rem_bounds (z₀ : ℂ) : ∀ᶠ t : ℝ in atTop,
    ‖airyAiRem 0 (z₀ + t) - 1‖ ≤ airyU 1 * (8 * Real.sqrt 2) / ‖airyZeta (z₀ + t)‖ ∧
      ‖airyAiDRem 0 (z₀ + t) - 1‖ ≤ (airyU 1 + 1 / 6) * (8 * Real.sqrt 2) /
        ‖airyZeta (z₀ + t)‖ ∧ 1 ≤ ‖airyZeta (z₀ + t)‖ := by
  filter_upwards [eventually_ray z₀ 1] with t ht
  obtain ⟨hs, -, hc, hζ⟩ := ht
  set c := Real.cos (arg (z₀ + t) / 2) with hcdef
  have hc0 : 0 < c := by linarith
  have hsc : 1 / Real.sqrt 2 ≤ Real.sqrt c := by
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hc0.le]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (c * 2) := Real.sqrt_le_sqrt (by linarith)
  have hden : ‖airyZeta (z₀ + t)‖ / (8 * Real.sqrt 2) ≤
      ‖airyZeta (z₀ + t)‖ ^ 1 * c ^ (3 * 1) * Real.sqrt c := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hc3 : (1 / 2) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    rw [pow_one, show 3 * 1 = 3 by norm_num, div_le_iff₀ (by positivity)]
    have hz : 0 ≤ ‖airyZeta (z₀ + t)‖ := norm_nonneg _
    have h3 : 1 ≤ Real.sqrt c * Real.sqrt 2 := by
      rw [div_le_iff₀ h2] at hsc; linarith
    calc ‖airyZeta (z₀ + t)‖ = ‖airyZeta (z₀ + t)‖ * 1 * 1 := by ring
      _ ≤ ‖airyZeta (z₀ + t)‖ * (8 * c ^ 3) * (Real.sqrt c * Real.sqrt 2) := by
          gcongr; nlinarith
      _ = _ := by ring
  have hpos : 0 < ‖airyZeta (z₀ + t)‖ / (8 * Real.sqrt 2) := by positivity
  refine ⟨?_, ?_, hζ⟩
  · rw [← airyAiRem_one]
    refine (norm_airyAiRem_le hs 1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hden
    have hu := airyU_pos 1
    rw [← hcdef]
    nlinarith [mul_le_mul_of_nonneg_left hden hu.le]
  · rw [← airyAiDRem_one]
    have h := norm_airyAiDRem_le hs 0
    simp only [zero_add, Nat.cast_zero, mul_zero, zero_add] at h
    refine h.trans ?_
    rw [show airyU 1 + 1 / 6 * airyU 0 = airyU 1 + 1 / 6 by simp [airyU]]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hden
    have hu := airyU_pos 1
    rw [← hcdef]
    nlinarith [mul_le_mul_of_nonneg_left hden (by linarith : (0 : ℝ) ≤ airyU 1 + 1 / 6)]

/-- `Ai(z₀ + t) ≠ 0` and `Ai′(z₀ + t) ≠ 0` for large `t`. -/
theorem eventually_airy_ne_zero (z₀ : ℂ) :
    ∀ᶠ t : ℝ in atTop, airyAi (z₀ + t) ≠ 0 ∧ airyAiD (z₀ + t) ≠ 0 := by
  have hK := (tendsto_norm_airyZeta_ray z₀).eventually_gt_atTop
    ((airyU 1 + 1 / 6) * (8 * Real.sqrt 2))
  filter_upwards [eventually_rem_bounds z₀, eventually_ray z₀ 1, hK] with t hb hr h4
  obtain ⟨h1, h2, h3⟩ := hb
  have hz0 : z₀ + t ≠ 0 := slitPlane_ne_zero hr.1
  have hζ0 : 0 < ‖airyZeta (z₀ + t)‖ := by linarith
  have hu := airyU_pos 1
  constructor
  · rw [airyAi_eq_rem hz0]
    refine div_ne_zero (fun h => ?_) ?_
    · rw [h, zero_sub, norm_neg, norm_one] at h1
      rw [le_div_iff₀ hζ0] at h1
      nlinarith
    · have hq : (z₀ + t) ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
      have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsp) hq) (Complex.exp_ne_zero _)
  · rw [airyAiD_eq_rem hz0, neg_ne_zero]
    refine div_ne_zero (mul_ne_zero (fun h => ?_) ?_) ?_
    · rw [h, zero_sub, norm_neg, norm_one] at h2
      rw [le_div_iff₀ hζ0] at h2
      nlinarith
    · rw [Ne, cpow_eq_zero_iff]; tauto
    · have hsp : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
      exact mul_ne_zero (mul_ne_zero two_ne_zero hsp) (Complex.exp_ne_zero _)

/-- `|Ai(z₀ + t)| |Ai′(z₀ + t)| → 0`. -/
theorem tendsto_airy_prod_ray (z₀ : ℂ) :
    Tendsto (fun t : ℝ => ‖airyAi (z₀ + t)‖ * ‖airyAiD (z₀ + t)‖) atTop (𝓝 0) := by
  set B := (1 + airyU 1 * (8 * Real.sqrt 2)) * (1 + (airyU 1 + 1 / 6) * (8 * Real.sqrt 2)) /
    (4 * π) with hB
  have hexp : Tendsto (fun t : ℝ => B * Real.exp (-‖airyZeta (z₀ + t)‖)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_norm_airyZeta_ray z₀)).const_mul B
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ hexp
  filter_upwards [eventually_rem_bounds z₀, eventually_ray z₀ 1] with t hb hr
  obtain ⟨h1, h2, h3⟩ := hb
  obtain ⟨hs, ha, -, -⟩ := hr
  have hz0 : z₀ + t ≠ 0 := slitPlane_ne_zero hs
  have hζ0 : 0 < ‖airyZeta (z₀ + t)‖ := by linarith
  have hq : (z₀ + t) ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  -- `|F_A|, |F_D| ≤ 1 + K`
  have hA : ‖airyAiRem 0 (z₀ + t)‖ ≤ 1 + airyU 1 * (8 * Real.sqrt 2) := by
    have := norm_le_norm_add_norm_sub' (airyAiRem 0 (z₀ + t)) 1
    rw [norm_one] at this
    have : airyU 1 * (8 * Real.sqrt 2) / ‖airyZeta (z₀ + t)‖ ≤ airyU 1 * (8 * Real.sqrt 2) :=
      div_le_self (by have := airyU_pos 1; positivity) h3
    rw [norm_sub_rev] at h1
    linarith [norm_sub_rev (airyAiRem 0 (z₀ + t)) 1]
  have hD : ‖airyAiDRem 0 (z₀ + t)‖ ≤ 1 + (airyU 1 + 1 / 6) * (8 * Real.sqrt 2) := by
    have := norm_le_norm_add_norm_sub' (airyAiDRem 0 (z₀ + t)) 1
    rw [norm_one] at this
    have : (airyU 1 + 1 / 6) * (8 * Real.sqrt 2) / ‖airyZeta (z₀ + t)‖ ≤
        (airyU 1 + 1 / 6) * (8 * Real.sqrt 2) :=
      div_le_self (by have := airyU_pos 1; positivity) h3
    linarith [norm_sub_rev (airyAiDRem 0 (z₀ + t)) 1]
  have hre := re_airyZeta_ge hz0 ha
  set e := Real.exp (airyZeta (z₀ + t)).re with he_def
  have he : 0 < e := Real.exp_pos _
  have hqn : 0 < ‖(z₀ + t) ^ (1 / 4 : ℂ)‖ := norm_pos_iff.2 hq
  have nA : ‖airyAi (z₀ + t)‖ =
      ‖airyAiRem 0 (z₀ + t)‖ / (2 * Real.sqrt π * ‖(z₀ + t) ^ (1 / 4 : ℂ)‖ * e) := by
    rw [airyAi_eq_rem hz0, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hsp.le, Complex.norm_two]
  have nD : ‖airyAiD (z₀ + t)‖ =
      ‖airyAiDRem 0 (z₀ + t)‖ * ‖(z₀ + t) ^ (1 / 4 : ℂ)‖ / (2 * Real.sqrt π * e) := by
    rw [airyAiD_eq_rem hz0, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg hsp.le, Complex.norm_two]
  have hπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hprod : ‖airyAi (z₀ + t)‖ * ‖airyAiD (z₀ + t)‖ =
      ‖airyAiRem 0 (z₀ + t)‖ * ‖airyAiDRem 0 (z₀ + t)‖ / (4 * π) * (1 / e ^ 2) := by
    have h4 : (4 : ℝ) * π = (2 * Real.sqrt π) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
    rw [nA, nD, h4]; field_simp
  have h1e : 1 / e ^ 2 ≤ Real.exp (-‖airyZeta (z₀ + t)‖) := by
    rw [he_def, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  rw [hprod, hB]
  have hnA := norm_nonneg (airyAiRem 0 (z₀ + t))
  have hnD := norm_nonneg (airyAiDRem 0 (z₀ + t))
  have hK2 : 0 ≤ 1 + (airyU 1 + 1 / 6) * (8 * Real.sqrt 2) := by
    have := airyU_pos 1; positivity
  have hu := airyU_pos 1
  refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hA hD hnD (by positivity))
    (by positivity)) h1e (by positivity) (by positivity)

/-! ### The monotonicity argument -/

/-- A function vanishing at `0` and at `+∞` with nonnegative derivative on `t > 0` has zero
derivative there. -/
theorem ray_vanish {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hpos : ∀ t, 0 < t → 0 ≤ g' t) (h0 : g 0 = 0) (hlim : Tendsto g atTop (𝓝 0)) {t : ℝ}
    (ht : 0 < t) : g' t = 0 := by
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Ici] at hs; rw [(hd s).deriv]; exact hpos s hs)
  have hzero : ∀ s, 0 ≤ s → g s = 0 := fun s hs => by
    refine le_antisymm (ge_of_tendsto hlim ?_) (h0 ▸ hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs)
    filter_upwards [eventually_ge_atTop s] with T hT
    exact hmono hs (show (0 : ℝ) ≤ T by linarith) hT
  have hev : g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hzero s (le_of_lt hs)
  exact ((hd t).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t 0) |>.symm ▸ rfl

theorem hasDerivAt_airyAi_ray (z₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => airyAi (z₀ + s)) (airyAiD (z₀ + t)) t := by
  have h : HasDerivAt (fun w : ℂ => airyAi (z₀ + w)) (airyAiD (z₀ + t)) (t : ℂ) :=
    (hasDerivAt_airyAi (z₀ + t)).comp_const_add z₀ (t : ℂ)
  exact h.comp_ofReal

theorem hasDerivAt_airyAiD_ray (z₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => airyAiD (z₀ + s)) ((z₀ + t) * airyAi (z₀ + t)) t := by
  have h : HasDerivAt (fun w : ℂ => airyAiD (z₀ + w)) ((z₀ + t) * airyAi (z₀ + t)) (t : ℂ) :=
    (hasDerivAt_airyAiD (z₀ + t)).comp_const_add z₀ (t : ℂ)
  exact h.comp_ofReal

/-- **DLMF §9.9(i)**: `Ai(z)` has no zeros off the negative real axis. -/
theorem airyAi_ne_zero {z₀ : ℂ} (h : 0 ≤ z₀.re ∨ z₀.im ≠ 0) : airyAi z₀ ≠ 0 := by
  intro h0
  set A : ℝ → ℂ := fun s => airyAi (z₀ + s) with hA
  set D : ℝ → ℂ := fun s => airyAiD (z₀ + s) with hD
  set P : ℝ → ℂ := fun s => D s * conj (A s) with hP
  have hPd : ∀ t : ℝ, HasDerivAt P ((z₀ + t) * (Complex.normSq (A t) : ℂ) +
      (Complex.normSq (D t) : ℂ)) t := fun t => by
    have h := (hasDerivAt_airyAiD_ray z₀ t).mul (hasDerivAt_airyAi_ray z₀ t).star
    refine h.congr_deriv ?_
    simp only [hA, hD, star_def]
    rw [mul_assoc, mul_conj, mul_conj]
  have hP0 : P 0 = 0 := by simp [hP, hA, h0]
  have hPlim : Tendsto P atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) (tendsto_airy_prod_ray z₀)
    simp only [hP, hA, hD, norm_mul, Complex.norm_conj]
    rw [mul_comm]
  -- `A(t) = 0` for all `t > 0`
  have hvan : ∀ t : ℝ, 0 < t → A t = 0 := by
    intro t ht
    by_cases him : z₀.im = 0
    · have hre : 0 ≤ z₀.re := h.resolve_right (not_not.2 him)
      have hd : ∀ s : ℝ, HasDerivAt (fun s => (P s).re)
          ((z₀.re + s) * Complex.normSq (A s) + Complex.normSq (D s)) s := fun s => by
        have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt s (hPd s)
        refine this.congr_deriv ?_
        simp [him]
      have hz := ray_vanish hd (fun s hs => by
          have := Complex.normSq_nonneg (A s); have := Complex.normSq_nonneg (D s)
          have : 0 ≤ z₀.re + s := by linarith
          positivity)
        (by simp [hP0]) (by simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hPlim) ht
      have h1 := Complex.normSq_nonneg (A t)
      have h2 := Complex.normSq_nonneg (D t)
      have h3 : 0 < z₀.re + t := by linarith
      have : Complex.normSq (A t) = 0 := by nlinarith
      exact Complex.normSq_eq_zero.1 this
    · have hd : ∀ s : ℝ, HasDerivAt (fun s => (P s).im / z₀.im) (Complex.normSq (A s)) s :=
        fun s => by
          have := ((Complex.imCLM.hasFDerivAt).comp_hasDerivAt s (hPd s)).div_const z₀.im
          refine this.congr_deriv ?_
          simp
          field_simp
      have hz := ray_vanish hd (fun s _ => Complex.normSq_nonneg _) (by simp [hP0])
        (by simpa [Function.comp_def] using ((Complex.continuous_im.tendsto 0).comp hPlim).div_const z₀.im) ht
      exact Complex.normSq_eq_zero.1 hz
  obtain ⟨t, ht, hne⟩ := ((eventually_airy_ne_zero z₀).and (eventually_gt_atTop 0)).exists
  exact ht.1 (hvan t hne)

/-- **DLMF §9.9(i)**: `Ai′(z)` has no zeros off the negative real axis. -/
theorem airyAiD_ne_zero {z₀ : ℂ} (h : 0 ≤ z₀.re ∨ z₀.im ≠ 0) : airyAiD z₀ ≠ 0 := by
  intro h0
  set A : ℝ → ℂ := fun s => airyAi (z₀ + s) with hA
  set D : ℝ → ℂ := fun s => airyAiD (z₀ + s) with hD
  set P : ℝ → ℂ := fun s => A s * conj (D s) with hP
  have hPd : ∀ t : ℝ, HasDerivAt P ((Complex.normSq (D t) : ℂ) +
      conj (z₀ + t) * (Complex.normSq (A t) : ℂ)) t := fun t => by
    have h := (hasDerivAt_airyAi_ray z₀ t).mul (hasDerivAt_airyAiD_ray z₀ t).star
    refine h.congr_deriv ?_
    simp only [hA, hD, star_def, map_mul]
    rw [mul_conj, show airyAi (z₀ + t) * (conj (z₀ + t) * conj (airyAi (z₀ + t))) =
      conj (z₀ + t) * (airyAi (z₀ + t) * conj (airyAi (z₀ + t))) by ring, mul_conj]
  have hP0 : P 0 = 0 := by simp [hP, hD, h0]
  have hPlim : Tendsto P atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) (tendsto_airy_prod_ray z₀)
    simp only [hP, hA, hD, norm_mul, Complex.norm_conj]
    exact le_rfl
  have hvan : ∀ t : ℝ, 0 < t → A t = 0 := by
    intro t ht
    by_cases him : z₀.im = 0
    · have hre : 0 ≤ z₀.re := h.resolve_right (not_not.2 him)
      have hd : ∀ s : ℝ, HasDerivAt (fun s => (P s).re)
          (Complex.normSq (D s) + (z₀.re + s) * Complex.normSq (A s)) s := fun s => by
        have := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt s (hPd s)
        refine this.congr_deriv ?_
        simp [him]
      have hz := ray_vanish hd (fun s hs => by
          have := Complex.normSq_nonneg (A s); have := Complex.normSq_nonneg (D s)
          have : 0 ≤ z₀.re + s := by linarith
          positivity)
        (by simp [hP0]) (by simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hPlim) ht
      have h1 := Complex.normSq_nonneg (A t)
      have h2 := Complex.normSq_nonneg (D t)
      have h3 : 0 < z₀.re + t := by linarith
      have : Complex.normSq (A t) = 0 := by nlinarith
      exact Complex.normSq_eq_zero.1 this
    · have hd : ∀ s : ℝ, HasDerivAt (fun s => -(P s).im / z₀.im) (Complex.normSq (A s)) s :=
        fun s => by
          have := ((Complex.imCLM.hasFDerivAt).comp_hasDerivAt s (hPd s)).neg.div_const z₀.im
          refine this.congr_deriv ?_
          simp
          field_simp
      have hz := ray_vanish hd (fun s _ => Complex.normSq_nonneg _) (by simp [hP0])
        (by simpa [Function.comp_def] using (((Complex.continuous_im.tendsto 0).comp hPlim).neg).div_const z₀.im) ht
      exact Complex.normSq_eq_zero.1 hz
  obtain ⟨t, ht, hne⟩ := ((eventually_airy_ne_zero z₀).and (eventually_gt_atTop 0)).exists
  exact ht.1 (hvan t hne)

end Azurite.DLMF
