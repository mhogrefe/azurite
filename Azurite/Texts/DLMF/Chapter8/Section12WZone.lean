/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WRoute2

@[expose] public section

/-!
# DLMF §8.12: the remainder bound at every point with principal `z`

For `0 ≤ θ = ph a ≤ π − δ₁` (`δ₁ ≤ π/2`):

* `zoneM`: at every `(u, ψ)` with `e^u ≤ 2`, `|ψ| ≤ π`, by the routes of
  `Section12WRoute2.lean`. Two regimes: `cos θ ≥ ½` (anchors: left and right) and `cos θ < ½`,
  where `sin θ ≥ σ` (anchors: up, right, and the ray with `ph z = 2π`);
* `zoneL`: at every `(u, ψ)` with `|ψ| ≤ π`: for `e^u > 2`, the horizontal move in the `p`-plane
  (`hp_step`) leads to the circle `|p| = 2` or to a point with `cos ψ ≥ ¾`.

The bound is `|R_K| ≤ (remC a · b · (Jm + 2) + e^{−3σ|a|}) |e^{−aφ}|`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-- The sum of the constants of all moves in the zone `e^u ≤ 2`. -/
noncomputable def Jm (δ₁ : ℝ) (N : ℕ) : ℝ :=
  4 + 2 * Real.sqrt 3 * Real.exp (1 / 2) + upJ (sig δ₁) N + 3 * (Real.sqrt 3 * (2 * π)) +
    2 * (Real.sqrt 3 * lenH δ₁)

/-- **The zone `e^u ≤ 2`.** -/
theorem zoneM (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hx : Real.exp u ≤ 2) (hψ : |ψ| ≤ π) :
    Bd a K (remC a * b * Jm δ₁ N + Real.exp (-(3 * sig δ₁ * ‖a‖))) u ψ := by
  set θ := arg a with hθdef
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlen := lenH_nonneg h.hδ₁ hδ
  have hσ := sig_pos h.hδ₁ hδ
  have hκ := kap_pos h.hδ₁ hδ
  have hup : 0 ≤ upJ (sig δ₁) N := by unfold upJ; positivity
  have hL0 : 0 ≤ 2 * Real.sqrt 3 * Real.exp (1 / 2) := by positivity
  have hV0 : 0 ≤ Real.sqrt 3 * (2 * π) := by positivity
  have hH0 : 0 ≤ Real.sqrt 3 * lenH δ₁ := by positivity
  have he0 : 0 ≤ Real.exp (-(3 * sig δ₁ * ‖a‖)) := (Real.exp_pos _).le
  have habs := abs_arg_le hθ0 hθ
  have hψ1 := (abs_le.mp hψ).1
  have hψ2 := (abs_le.mp hψ).2
  have hE := Real.exp_pos u
  have fin : ∀ {J' u ψ : ℝ}, J' ≤ Jm δ₁ N → Bd a K (remC a * b * J') u ψ →
      Bd a K (remC a * b * Jm δ₁ N + Real.exp (-(3 * sig δ₁ * ‖a‖))) u ψ :=
    fun hJ hB => hB.mono (by nlinarith [mul_le_mul_of_nonneg_left hJ hcb])
  by_cases hreg : 1 / 2 ≤ Real.cos θ
  · -- regime I: `cos θ ≥ ½`
    by_cases hxs : Real.exp u ≤ 1 / 2
    · refine fin ?_ (anchor_left h habs hψ hreg hx
        (by nlinarith [Real.cos_le_one ψ]))
      unfold Jm; linarith
    push Not at hxs
    have hxk : kap δ₁ ≤ Real.exp u := by linarith [kap_le δ₁]
    rcases le_or_gt ψ 0 with hψ0 | hψ0
    · have h0 : Bd a K (remC a * b * (4 + Real.sqrt 3 * (2 * π) + Real.sqrt 3 * lenH δ₁ +
          2 * Real.sqrt 3 * Real.exp (1 / 2))) u 0 := by
        by_cases hc : Real.exp u ≤ Real.cos θ
        · refine (anchor_left h habs (ψ := 0) (by simp; positivity) hreg hx
            (by rw [Real.cos_zero, mul_one]; exact hc)).mono ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hcb
        · push Not at hc
          refine (route_to_r2 h hδ hθ0 hθ (ψ := 0) hxk hx (by linarith) (by positivity)
            (by rw [Real.cos_zero]; norm_num)
            (by rw [Real.cos_zero, mul_one]; exact hc.le)).mono ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hcb
      refine fin ?_ (route_up0 h hθ0 hθ hx hψ1 hψ0 (by positivity) h0)
      unfold Jm; linarith
    · by_cases hP : Real.exp u * Real.cos ψ ≤ Real.cos θ
      · refine fin ?_ (anchor_left h habs hψ hreg hx hP)
        unfold Jm; linarith
      · push Not at hP
        have hcosψ : 0 < Real.cos ψ := by
          by_contra hneg
          push Not at hneg
          nlinarith
        have hψlt := abs_lt_pi_div_two_of_cos_pos' hψ hcosψ
        refine fin ?_ (route_to_r2 h hδ hθ0 hθ hxk hx hψ1
          (by linarith [(abs_lt.mp hψlt).2]) hcosψ.le hP.le)
        unfold Jm; linarith
  · -- regime II: `cos θ < ½`, so `sin θ ≥ σ`
    push Not at hreg
    have hs := sig_le_sin h.hδ₁ hδ hθ0 hθ hreg
    by_cases hxs : Real.exp u ≤ kap δ₁
    · refine fin ?_ (anchor_up h habs hψ hσ hs (le_neg_two_of_exp_le_kap hxs)
        (by unfold kap at hxs; linarith))
      unfold Jm; linarith
    push Not at hxs
    have hxk : kap δ₁ ≤ Real.exp u := hxs.le
    rcases le_or_gt ψ 0 with hψ0 | hψ0
    · have h0 : Bd a K (remC a * b * (4 + Real.sqrt 3 * (2 * π) + Real.sqrt 3 * lenH δ₁ +
          upJ (sig δ₁) N)) u 0 := by
        by_cases hc : Real.cos θ ≤ Real.exp u
        · refine (route_to_r2 h hδ hθ0 hθ (ψ := 0) hxk hx (by linarith) (by positivity)
            (by rw [Real.cos_zero]; norm_num)
            (by rw [Real.cos_zero, mul_one]; exact hc)).mono ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hcb
        · push Not at hc
          refine (route_left_up h hδ hθ0 hθ (ψ := 0) (by linarith) hs hxk hx
            (by simp; positivity) (by rw [Real.cos_zero, mul_one]; exact hc.le)).mono ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hcb
      refine fin ?_ (route_up0 h hθ0 hθ hx hψ1 hψ0 (by positivity) h0)
      unfold Jm; linarith
    · by_cases hcψ : 0 ≤ Real.cos ψ
      · have hψle : ψ ≤ π / 2 := by
          by_contra hgt
          push Not at hgt
          have := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
          linarith
        by_cases hP : Real.cos θ ≤ Real.exp u * Real.cos ψ
        · refine fin ?_ (route_to_r2 h hδ hθ0 hθ hxk hx hψ1 (by linarith) hcψ hP)
          unfold Jm; linarith
        · push Not at hP
          have hc0 : 0 ≤ Real.cos θ := by nlinarith
          refine fin ?_ (route_left_up h hδ hθ0 hθ hc0 hs hxk hx hψ hP.le)
          unfold Jm; linarith
      · push Not at hcψ
        have hψge : π / 2 ≤ ψ := by
          by_contra hlt
          push Not at hlt
          have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
          linarith
        by_cases hc0 : 0 ≤ Real.cos θ
        · refine fin ?_ (route_left_up h hδ hθ0 hθ hc0 hs hxk hx hψ (by nlinarith))
          unfold Jm; linarith
        · push Not at hc0
          by_cases hQ : Real.sin θ ≤ Real.exp u * Real.sin ψ
          · refine fin ?_ (route_down h hδ hθ0 hθ hc0.le hxk hx hψge hψ2 hQ)
            unfold Jm; linarith
          · push Not at hQ
            refine (route_two_pi h hδ hθ0 hθ hc0.le hs hxk hx hψge hψ2 hQ.le).mono ?_
            have : remC a * b * (4 + Real.sqrt 3 * lenH δ₁ + Real.sqrt 3 * (2 * π)) ≤
                remC a * b * Jm δ₁ N :=
              mul_le_mul_of_nonneg_left (by unfold Jm; linarith) hcb
            linarith

/-! ### The zone `e^u > 2` -/

theorem two_le_norm_of_sq {z : ℂ} (h : 4 ≤ z.re ^ 2 + z.im ^ 2) : 2 ≤ ‖z‖ := by
  by_contra hlt
  push Not at hlt
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  nlinarith [norm_nonneg z]

theorem slit_of_re_pos {p : ℂ} {t : ℝ} (hp0 : p ≠ 0)
    (h : 0 < p.re * (p.re + t) + p.im ^ 2) : 1 + (t : ℂ) / p ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have hns : 0 < normSq p := normSq_pos.mpr hp0
  have : (1 + (t : ℂ) / p).re = (p.re * (p.re + t) + p.im ^ 2) / normSq p := by
    rw [add_re, one_re, div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero,
      eq_div_iff hns.ne', add_mul, div_mul_cancel₀ _ hns.ne', normSq_apply]
    ring
  rw [this]
  exact div_pos h hns

theorem slit_of_im_ne {p : ℂ} {t : ℝ} (ht : 0 < t) (him : p.im ≠ 0) :
    1 + (t : ℂ) / p ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  have hp0 : p ≠ 0 := fun h => him (by rw [h]; rfl)
  have hns : 0 < normSq p := normSq_pos.mpr hp0
  have : (1 + (t : ℂ) / p).im = -(t * p.im) / normSq p := by
    rw [add_im, one_im, zero_add, div_im, ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub,
      neg_div]
  rw [this]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht.ne' him)) hns.ne'

theorem cos_ge_of_re {X Cc Ss R I : ℝ} (hX : 0 < X) (hcs : Ss ^ 2 + Cc ^ 2 = 1)
    (hR : X * Cc = R) (hI : X * Ss = I) (hRI : 2 * |I| ≤ R) : 3 / 4 ≤ Cc := by
  have hR0 : 0 ≤ R := by linarith [abs_nonneg I]
  have hXsq : X ^ 2 = R ^ 2 + I ^ 2 := by
    rw [← hR, ← hI, mul_pow, mul_pow, ← mul_add, add_comm (Cc ^ 2), hcs, mul_one]
  have hI2 : I ^ 2 ≤ R ^ 2 / 4 := by
    have h1 : |I| ≤ R / 2 := by linarith
    have h2 := sq_abs I
    have h3 : |I| ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg I) h1 2
    nlinarith
  have h3 : (3 / 4 * X) ^ 2 ≤ R ^ 2 := by nlinarith
  have h4 : 3 / 4 * X ≤ R := le_of_sq_le_sq h3 hR0
  rw [← hR] at h4
  exact le_of_mul_le_mul_left (by linarith) hX

theorem sq_norm_add_ofReal (p : ℂ) (t : ℝ) :
    (p + (t : ℂ)).re ^ 2 + (p + (t : ℂ)).im ^ 2 = (p.re + t) ^ 2 + p.im ^ 2 := by simp

/-- The zone `e^u > 2`, first case: `|ℑp| ≥ 2` or `ℜp ≥ 0`. -/
theorem zoneL_right (h : RemCtx a K δ₁ b N) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π) (hx : 2 < Real.exp u)
    (hB : 2 ≤ |(pOf u ψ).im| ∨ 0 ≤ (pOf u ψ).re) :
    Bd a K (remC a * b * 4 + remC a * b * 2) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have habs := abs_arg_le hθ0 hθ
  set p := pOf u ψ with hp
  have hp0 : p ≠ 0 := pOf_ne_zero u ψ
  have hpn : p.re ^ 2 + p.im ^ 2 = Real.exp u ^ 2 := by
    have h1 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    rw [← h1, norm_pOf]
  have hpsq : 4 < p.re ^ 2 + p.im ^ 2 := by rw [hpn]; nlinarith
  set T := max 0 (2 * |p.im| + 2 - p.re) with hT
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTr : 2 * |p.im| + 2 ≤ p.re + T := by
    have := le_max_right 0 (2 * |p.im| + 2 - p.re)
    linarith
  obtain ⟨u', ψ', hψ', hp', htr⟩ := hp_step h habs hψ hT0
    (fun t ht => by
      refine two_le_norm_of_sq ?_
      rw [sq_norm_add_ofReal]
      rcases hB with hB | hB
      · have h4 : 4 ≤ p.im ^ 2 := by
          have h1 := sq_abs p.im
          have h2 : (2 : ℝ) ^ 2 ≤ |p.im| ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
          linarith
        linarith [sq_nonneg (p.re + t)]
      · have h1 : p.re ^ 2 ≤ (p.re + t) ^ 2 :=
          pow_le_pow_left₀ hB (by linarith [ht.1]) 2
        linarith)
    (fun t ht => by
      by_cases him0 : p.im = 0
      · have hre0 : 0 ≤ p.re := by
          rcases hB with hB | hB
          · rw [him0] at hB; norm_num at hB
          · exact hB
        have hrepos : 0 < p.re := by
          rcases hre0.eq_or_lt with h0 | h0
          · rw [him0, ← h0] at hpsq; norm_num at hpsq
          · exact h0
        refine slit_of_re_pos hp0 ?_
        rw [him0]
        have : 0 < p.re * (p.re + t) := mul_pos hrepos (by linarith [ht.1])
        linarith
      · rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact slit_of_im_ne h0 him0)
  have hre' : Real.exp u' * Real.cos ψ' = p.re + T := by
    have := congrArg Complex.re hp'
    rw [pOf_re] at this
    simpa using this
  have him' : Real.exp u' * Real.sin ψ' = p.im := by
    have := congrArg Complex.im hp'
    rw [pOf_im] at this
    simpa using this
  have hE' := Real.exp_pos u'
  have hx' : 2 ≤ Real.exp u' := by
    have h1 := Real.cos_le_one ψ'
    have h2 : Real.exp u' * Real.cos ψ' ≤ Real.exp u' * 1 :=
      mul_le_mul_of_nonneg_left h1 hE'.le
    linarith [abs_nonneg p.im]
  have hcos' : 3 / 4 ≤ Real.cos ψ' :=
    cos_ge_of_re hE' (Real.sin_sq_add_cos_sq ψ') hre' him' (by linarith)
  exact htr _ (by positivity) (anchor_right h habs hψ' hx' hcos')

/-- The zone `e^u > 2`, second case: `|ℑp| < 2`, `ℜp < 0`; the move ends on `|p| = 2`. -/
theorem zoneL_circle (h : RemCtx a K δ₁ b N) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π) (hx : 2 < Real.exp u)
    (hB1 : |(pOf u ψ).im| < 2) (hB2 : (pOf u ψ).re < 0) :
    ∃ u' ψ' : ℝ, |ψ'| ≤ π ∧ Real.exp u' ≤ 2 ∧
      ∀ D : ℝ, 0 ≤ D → Bd a K D u' ψ' → Bd a K (D + remC a * b * 2) u ψ := by
  have habs := abs_arg_le hθ0 hθ
  set p := pOf u ψ with hp
  have hp0 : p ≠ 0 := pOf_ne_zero u ψ
  have hpn : p.re ^ 2 + p.im ^ 2 = Real.exp u ^ 2 := by
    have h1 : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    rw [← h1, norm_pOf]
  have hpsq : 4 < p.re ^ 2 + p.im ^ 2 := by rw [hpn]; nlinarith
  have him2 : p.im ^ 2 < 4 := by
    have h1 := sq_abs p.im
    have h2 : |p.im| ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hB1 (abs_nonneg _) (by norm_num)
    linarith
  set r := Real.sqrt (4 - p.im ^ 2) with hr
  have hr2 : r ^ 2 = 4 - p.im ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrle : r ≤ -p.re := by
    have h1 : r ^ 2 ≤ (-p.re) ^ 2 := by rw [neg_sq]; linarith
    exact le_of_sq_le_sq h1 (by linarith)
  obtain ⟨u', ψ', hψ', hp', htr⟩ := hp_step h habs hψ (T := -p.re - r) (by linarith)
    (fun t ht => by
      refine two_le_norm_of_sq ?_
      rw [sq_norm_add_ofReal]
      have h1 : r ≤ -(p.re + t) := by linarith [ht.2]
      have h2 : r ^ 2 ≤ (-(p.re + t)) ^ 2 := pow_le_pow_left₀ hr0.le h1 2
      rw [neg_sq] at h2
      linarith)
    (fun t ht => by
      have h1 : p.re + t < 0 := by linarith [ht.2]
      refine slit_of_re_pos hp0 ?_
      have : 0 < p.re * (p.re + t) := mul_pos_of_neg_of_neg hB2 h1
      linarith [sq_nonneg p.im])
  refine ⟨u', ψ', hψ', ?_, htr⟩
  have hn' : Real.exp u' ^ 2 = 4 := by
    have h1 := norm_pOf u' ψ'
    have h2 : ‖pOf u' ψ'‖ ^ 2 = (pOf u' ψ').re ^ 2 + (pOf u' ψ').im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; ring
    rw [h1, hp', sq_norm_add_ofReal] at h2
    rw [h2, show p.re + (-p.re - r) = -r by ring, neg_sq, hr2]
    ring
  by_contra hgt
  push Not at hgt
  have : (2 : ℝ) ^ 2 < Real.exp u' ^ 2 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

/-- **The remainder bound for every principal `z`** (`θ = ph a ∈ [0, π − δ₁]`). -/
theorem zoneL (h : RemCtx a K δ₁ b N) (hδ : δ₁ ≤ π / 2) (hθ0 : 0 ≤ arg a)
    (hθ : arg a ≤ π - δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π) :
    Bd a K (remC a * b * (Jm δ₁ N + 2) + Real.exp (-(3 * sig δ₁ * ‖a‖))) u ψ := by
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) h.hb
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlen := lenH_nonneg h.hδ₁ hδ
  have hσ := sig_pos h.hδ₁ hδ
  have hup : 0 ≤ upJ (sig δ₁) N := by unfold upJ; positivity
  have hJm : 4 ≤ Jm δ₁ N := by
    unfold Jm
    have h1 : 0 ≤ 2 * Real.sqrt 3 * Real.exp (1 / 2) := by positivity
    have h2 : 0 ≤ Real.sqrt 3 * (2 * π) := by positivity
    have h3 : 0 ≤ Real.sqrt 3 * lenH δ₁ := by positivity
    linarith
  have he0 : 0 ≤ Real.exp (-(3 * sig δ₁ * ‖a‖)) := (Real.exp_pos _).le
  have hJle : remC a * b * 4 ≤ remC a * b * Jm δ₁ N := mul_le_mul_of_nonneg_left hJm hcb
  have hDM : 0 ≤ remC a * b * Jm δ₁ N + Real.exp (-(3 * sig δ₁ * ‖a‖)) := by
    have : 0 ≤ remC a * b * Jm δ₁ N := mul_nonneg hcb (by linarith)
    linarith
  have habs := abs_arg_le hθ0 hθ
  by_cases hx : Real.exp u ≤ 2
  · exact (zoneM h hδ hθ0 hθ hx hψ).mono (by linarith)
  push Not at hx
  by_cases hB : 2 ≤ |(pOf u ψ).im| ∨ 0 ≤ (pOf u ψ).re
  · exact (zoneL_right h hθ0 hθ hψ hx hB).mono (by linarith)
  · push Not at hB
    obtain ⟨u', ψ', hψ', hx', htr⟩ := zoneL_circle h hθ0 hθ hψ hx hB.1 hB.2
    exact (htr _ hDM (zoneM h hδ hθ0 hθ hx' hψ')).mono (le_of_eq (by ring))

end Azurite.DLMF
