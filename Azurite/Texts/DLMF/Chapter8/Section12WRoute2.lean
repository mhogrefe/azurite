/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WRoute

@[expose] public section

/-!
# DLMF §8.12: the individual routes

The routes listed in `Section12WRoute.lean`, for `0 ≤ θ = ph a ≤ π − δ₁`, `δ₁ ≤ π/2`. Each ends
with a bound `Bd a K (remC a * b * J) u ψ`, `J` a sum of the constants of its moves; the route to
the ray with `ph z = 2π` has the additional term `e^{−3σ|a|}`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

theorem le_log_two {u : ℝ} (hx : Real.exp u ≤ 2) : u ≤ Real.log 2 := by
  have := Real.log_le_log (Real.exp_pos u) hx
  rwa [Real.log_exp] at this

theorem abs_arg_le (hθ0 : 0 ≤ arg a) (hθ : arg a ≤ π - δ₁) : |arg a| ≤ π - δ₁ := by
  rw [abs_of_nonneg hθ0]; exact hθ

theorem sin_arg_nonneg (hθ0 : 0 ≤ arg a) : 0 ≤ Real.sin (arg a) :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (arg_le_pi a)

/-- Up to `ψ = 0` from the lower half-plane. -/
theorem route_up0 (h : RemCtx a K δ₁ b N) (hθ0 : 0 ≤ arg a) (hθ : arg a ≤ π - δ₁) {u ψ J : ℝ}
    (hx : Real.exp u ≤ 2) (h1 : -π ≤ ψ) (h2 : ψ ≤ 0) (hJ : 0 ≤ J)
    (h0 : Bd a K (remC a * b * J) u 0) :
    Bd a K (remC a * b * (J + Real.sqrt 3 * (2 * π))) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have key := bd_V h (u := u) (ψ := ψ) (ψ' := 0) (L := 2 * π)
    (fun r hr => by
      rw [uIcc_of_le h2] at hr
      exact strip_of_principal (abs_arg_le hθ0 hθ) (by rw [abs_le]; constructor <;>
        linarith [hr.1, hr.2, Real.pi_pos]))
    hx (by rw [zero_sub, abs_neg, abs_of_nonpos h2]; linarith [Real.pi_pos])
    (fun r hr => by
      rw [uIcc_of_le h2] at hr
      refine fr_mono_up hr.1 fun r' hr' => ?_
      have : Real.sin r' ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr'.2, hr.2]) (by linarith [hr'.1])
      nlinarith [Real.exp_pos u, sin_arg_nonneg hθ0])
    h0 (mul_nonneg hcb hJ)
  exact key.mono (le_of_eq (by ring))

/-- At `e^u = 2`, `−π ≤ ψ ≤ 5π/6`. -/
theorem route_r2 (h : RemCtx a K δ₁ b N) (hθ0 : 0 ≤ arg a) (hθ : arg a ≤ π - δ₁) {ψ : ℝ}
    (h1 : -π ≤ ψ) (h2 : ψ ≤ 5 * π / 6) :
    Bd a K (remC a * b * (4 + Real.sqrt 3 * (2 * π))) (Real.log 2) ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hanch : ∀ ψ' : ℝ, |ψ'| ≤ π → 3 / 4 ≤ Real.cos ψ' →
      Bd a K (remC a * b * 4) (Real.log 2) ψ' := fun ψ' h1 h2 =>
    anchor_right h (abs_arg_le hθ0 hθ) h1 exp_log_two.ge h2
  rcases le_or_gt ψ 0 with hψ0 | hψ0
  · exact route_up0 h hθ0 hθ exp_log_two.le h1 hψ0 (by norm_num)
      (hanch 0 (by simp; positivity) (by rw [Real.cos_zero]; norm_num))
  · by_cases hcos : 3 / 4 ≤ Real.cos ψ
    · refine (hanch ψ (by rw [abs_le]; constructor <;> linarith) hcos).mono ?_
      nlinarith [mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)]
    · push Not at hcos
      have hψ6 := pi_div_six_lt_of_cos_lt hψ0.le hcos
      have key := bd_V h (u := Real.log 2) (ψ := ψ) (ψ' := π / 6) (L := 2 * π)
        (fun r hr => by
          rw [uIcc_of_ge hψ6.le] at hr
          exact strip_of_principal (abs_arg_le hθ0 hθ) (by rw [abs_le]; constructor <;>
            linarith [hr.1, hr.2]))
        exp_log_two.le (by rw [abs_of_nonpos (by linarith)]; linarith)
        (fun r hr => by
          rw [uIcc_of_ge hψ6.le] at hr
          refine fr_mono_down hr.2 fun r' hr' => ?_
          have := half_le_sin (r := r') (by linarith [hr'.1, hr.1]) (by linarith [hr'.2])
          rw [exp_log_two]
          linarith [Real.sin_le_one (arg a)])
        (hanch (π / 6) (by rw [abs_of_nonneg (by positivity)]; linarith)
          three_quarters_le_cos_pi_div_six) (by positivity)
      exact key.mono (le_of_eq (by ring))

/-- Right to `e^u = 2` from a point with `cos ψ ≥ 0`, `e^u cos ψ ≥ cos θ`. -/
theorem route_to_r2 (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hxk : kap δ₁ ≤ Real.exp u) (hx : Real.exp u ≤ 2)
    (h1 : -π ≤ ψ) (h2 : ψ ≤ 5 * π / 6) (hcos : 0 ≤ Real.cos ψ)
    (hP : Real.cos (arg a) ≤ Real.exp u * Real.cos ψ) :
    Bd a K (remC a * b * (4 + Real.sqrt 3 * (2 * π) + Real.sqrt 3 * lenH δ₁)) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hul := le_log_two hx
  have key := bd_H h (u := u) (u' := Real.log 2) (ψ := ψ) (L := lenH δ₁)
    (strip_of_principal (abs_arg_le hθ0 hθ) (by rw [abs_le]; constructor <;> linarith))
    hx exp_log_two.le
    (by rw [abs_of_nonneg (by linarith)]; exact log_two_sub_le h.hδ₁ hδ hxk)
    (fun r hr => by
      rw [uIcc_of_le hul] at hr
      have := fr_right (θ := arg a) hcos hP (t := r - u) (by linarith [hr.1])
      rwa [add_sub_cancel] at this)
    (route_r2 h hθ0 hθ h1 h2) (by positivity)
  exact key.mono (le_of_eq (by ring))

/-- Left to `e^u = κ`, then the upward ray (`cos θ ≥ 0`, `e^u cos ψ ≤ cos θ`, `sin θ ≥ σ`). -/
theorem route_left_up (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hc0 : 0 ≤ Real.cos (arg a))
    (hs : sig δ₁ ≤ Real.sin (arg a)) (hxk : kap δ₁ ≤ Real.exp u) (hx : Real.exp u ≤ 2)
    (hψ : |ψ| ≤ π) (hP : Real.exp u * Real.cos ψ ≤ Real.cos (arg a)) :
    Bd a K (remC a * b * (upJ (sig δ₁) N + Real.sqrt 3 * lenH δ₁)) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hσ := sig_pos h.hδ₁ hδ
  have hκ := kap_pos h.hδ₁ hδ
  have hek := exp_log_kap h.hδ₁ hδ
  have hlk : Real.log (kap δ₁) ≤ u := by
    have := Real.log_le_log hκ hxk
    rwa [Real.log_exp] at this
  have hup : 0 ≤ upJ (sig δ₁) N := by unfold upJ; positivity
  have hanch : Bd a K (remC a * b * upJ (sig δ₁) N) (Real.log (kap δ₁)) ψ :=
    anchor_up h (abs_arg_le hθ0 hθ) hψ hσ hs
      (le_neg_two_of_exp_le_kap (by rw [hek])) (by rw [hek]; unfold kap; linarith)
  have key := bd_H h (u := u) (u' := Real.log (kap δ₁)) (ψ := ψ) (L := lenH δ₁)
    (strip_of_principal (abs_arg_le hθ0 hθ) hψ) hx (by rw [hek]; linarith [kap_le δ₁])
    (by rw [abs_of_nonpos (by linarith), neg_sub]; exact sub_log_kap_le h.hδ₁ hδ hx)
    (fun r hr => by
      rw [uIcc_of_ge hlk] at hr
      have := fr_left (θ := arg a) hc0 hP (t := u - r) (by linarith [hr.2])
      rwa [sub_sub_cancel] at this)
    hanch (mul_nonneg hcb hup)
  exact key.mono (le_of_eq (by ring))

/-- Down to `ψ = π/2`, then right (`cos θ ≤ 0`, `ψ ≥ π/2`, `e^u sin ψ ≥ sin θ`). -/
theorem route_down (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hc : Real.cos (arg a) ≤ 0)
    (hxk : kap δ₁ ≤ Real.exp u) (hx : Real.exp u ≤ 2) (hψ1 : π / 2 ≤ ψ) (hψ2 : ψ ≤ π)
    (hQ : Real.sin (arg a) ≤ Real.exp u * Real.sin ψ) :
    Bd a K (remC a * b * (4 + Real.sqrt 3 * (2 * π) + Real.sqrt 3 * lenH δ₁ +
      Real.sqrt 3 * (2 * π))) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlen := lenH_nonneg h.hδ₁ hδ
  have h0 := route_to_r2 h hδ hθ0 hθ (u := u) (ψ := π / 2) hxk hx (by linarith) (by linarith)
    (by rw [Real.cos_pi_div_two]) (by rw [Real.cos_pi_div_two, mul_zero]; exact hc)
  have key := bd_V h (u := u) (ψ := ψ) (ψ' := π / 2) (L := 2 * π)
    (fun r hr => by
      rw [uIcc_of_ge hψ1] at hr
      exact strip_of_principal (abs_arg_le hθ0 hθ) (by rw [abs_le]; constructor <;>
        linarith [hr.1, hr.2]))
    hx (by rw [abs_of_nonpos (by linarith)]; linarith)
    (fun r hr => by
      rw [uIcc_of_ge hψ1] at hr
      refine fr_mono_down hr.2 fun r' hr' => ?_
      have hsin : Real.sin ψ ≤ Real.sin r' := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - ψ) (y := π - r')
          (by linarith) (by linarith [hr'.1, hr.1]) (by linarith [hr'.2])
        rwa [Real.sin_pi_sub, Real.sin_pi_sub] at this
      nlinarith [Real.exp_pos u])
    h0 (by positivity)
  exact key.mono (le_of_eq (by ring))

/-- In the region of the last route, `Fr ≤ (1 + π/2) sin θ`. -/
theorem fr_pocket_le {θ u ψ : ℝ} (hθ1 : π / 2 ≤ θ) (hθ2 : θ ≤ π) (hψ1 : π / 2 ≤ ψ)
    (hψ2 : ψ ≤ π) (hQ : Real.exp u * Real.sin ψ ≤ Real.sin θ) :
    Fr θ u ψ ≤ (1 + π / 2) * Real.sin θ := by
  unfold Fr
  have hpi := Real.pi_pos
  have hx := Real.exp_pos u
  have hc : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 (by linarith)
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hθ2
  have hC : Real.cos ψ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hψ1 (by linarith)
  have hS : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hψ2
  have h1 : -Real.cos θ * (1 + u) ≤ -Real.cos θ * Real.exp u :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by linarith)
  have hcs := Real.sin_sq_add_cos_sq ψ
  have hk := Real.neg_one_le_cos θ
  -- `−cos θ + cos ψ ≤ sin ψ`
  have h2 : -Real.cos θ + Real.cos ψ ≤ Real.sin ψ := by nlinarith
  have h3 : Real.exp u * (-Real.cos θ + Real.cos ψ) ≤ Real.exp u * Real.sin ψ :=
    mul_le_mul_of_nonneg_left h2 hx.le
  have h4 : Real.sin θ * (ψ - θ) ≤ Real.sin θ * (π / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

theorem pi_div_two_le_of_cos_nonpos {θ : ℝ} (hθ0 : 0 ≤ θ) (hc : Real.cos θ ≤ 0) : π / 2 ≤ θ := by
  by_contra h
  push Not at h
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  linarith

/-- Up to `ψ = 2π`, right to `e^u = 2`, and the ray with `ph z = 2π` (`cos θ ≤ 0`, `ψ ≥ π/2`,
`e^u sin ψ ≤ sin θ`). -/
theorem route_two_pi (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hc : Real.cos (arg a) ≤ 0)
    (hs : sig δ₁ ≤ Real.sin (arg a)) (hxk : kap δ₁ ≤ Real.exp u) (hx : Real.exp u ≤ 2)
    (hψ1 : π / 2 ≤ ψ) (hψ2 : ψ ≤ π) (hQ : Real.exp u * Real.sin ψ ≤ Real.sin (arg a)) :
    Bd a K (remC a * b * (4 + Real.sqrt 3 * lenH δ₁ + Real.sqrt 3 * (2 * π)) +
      Real.exp (-(3 * sig δ₁ * ‖a‖))) u ψ := by
  set θ := arg a with hθdef
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlen := lenH_nonneg h.hδ₁ hδ
  have hθ1 : π / 2 ≤ θ := pi_div_two_le_of_cos_nonpos hθ0 hc
  have hθπ : θ ≤ π := arg_le_pi a
  have hul := le_log_two hx
  set q := cexp (2 * π * I * a) with hq
  have hstrip2 : |2 * π - θ| ≤ 2 * π - δ₁ := by
    rw [abs_of_nonneg (by linarith)]; linarith
  -- the anchor
  have hA : Bdq a K q (remC a * b * 4) (Real.log 2) (2 * π) :=
    anchor_right_two_pi h (by linarith) hθπ exp_log_two.ge
  -- right to `e^u = 2` on `ψ = 2π`
  have hB := bdq_H h q (u := u) (u' := Real.log 2) (ψ := 2 * π) (L := lenH δ₁) hstrip2 hx
    exp_log_two.le (by rw [abs_of_nonneg (by linarith)]; exact log_two_sub_le h.hδ₁ hδ hxk)
    (fun r hr => by
      rw [uIcc_of_le hul] at hr
      have := fr_right (θ := θ) (u := u) (ψ := 2 * π) (by rw [Real.cos_two_pi]; norm_num)
        (by rw [Real.cos_two_pi, mul_one]; linarith [Real.exp_pos u]) (t := r - u)
        (by linarith [hr.1])
      rwa [add_sub_cancel] at this)
    hA (by positivity)
  -- up from `ψ` to `2π`
  have hC := bdq_V h q (u := u) (ψ := ψ) (ψ' := 2 * π) (L := 2 * π)
    (fun r hr => by
      rw [uIcc_of_le (by linarith)] at hr
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2])
    hx (by rw [abs_of_nonneg (by linarith)]; linarith)
    (fun r hr => by
      rw [uIcc_of_le (by linarith)] at hr
      refine fr_mono_up hr.1 fun r' hr' => ?_
      rcases le_total r' π with hr'π | hr'π
      · have hsin : Real.sin r' ≤ Real.sin ψ := by
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - r') (y := π - ψ)
            (by linarith) (by linarith) (by linarith [hr'.1])
          rwa [Real.sin_pi_sub, Real.sin_pi_sub] at this
        nlinarith [Real.exp_pos u]
      · have hsin : Real.sin r' ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r' - π) (by linarith)
            (by linarith [hr'.2, hr.2])
          rw [Real.sin_sub_pi] at this
          linarith
        nlinarith [Real.exp_pos u, sin_arg_nonneg hθ0])
    hB (by positivity)
  -- remove `q`
  unfold Bdq at hC
  unfold Bd
  have hqn : ‖q‖ = Real.exp (-(2 * π * (‖a‖ * Real.sin θ))) := by
    rw [hq, Complex.norm_exp, ← im_eq_norm_mul_sin a]; congr 1; simp
  have hF := fr_pocket_le hθ1 hθπ hψ1 hψ2 hQ
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr h.ha
  have hσ := sig_pos h.hδ₁ hδ
  have hqle : ‖q‖ ≤ Real.exp (-(3 * sig δ₁ * ‖a‖)) * Real.exp (-(‖a‖ * Fr θ u ψ)) := by
    rw [hqn, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hs0 : 0 ≤ Real.sin θ := sin_arg_nonneg hθ0
    have hπs : 3 * Real.sin θ ≤ π * Real.sin θ :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hs0
    have h1 : Fr θ u ψ + 3 * sig δ₁ ≤ 2 * π * Real.sin θ := by linarith
    nlinarith
  have htri : ‖etaRW a K (wOf θ u ψ)‖ ≤ ‖etaRW a K (wOf θ u ψ) + q‖ + ‖q‖ := by
    have := norm_sub_le (etaRW a K (wOf θ u ψ) + q) q
    simpa using this
  calc ‖etaRW a K (wOf θ u ψ)‖ ≤ ‖etaRW a K (wOf θ u ψ) + q‖ + ‖q‖ := htri
    _ ≤ (remC a * b * 4 + remC a * b * (Real.sqrt 3 * lenH δ₁) +
          remC a * b * (Real.sqrt 3 * (2 * π))) * Real.exp (-(‖a‖ * Fr θ u ψ)) +
        Real.exp (-(3 * sig δ₁ * ‖a‖)) * Real.exp (-(‖a‖ * Fr θ u ψ)) := add_le_add hC hqle
    _ = _ := by ring

end Azurite.DLMF
