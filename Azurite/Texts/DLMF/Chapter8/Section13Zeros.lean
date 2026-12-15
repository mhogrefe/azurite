/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section13

@[expose] public section

/-!
# DLMF §8.13(i): `x`-zeros of `γ*(a, x)`

The key is the integrating factor of `x ∂ₓγ* + a γ* = e^{−x}/Γ(a)`:

`∂ₓ(x^a γ*(a, x)) = x^{a−1} e^{−x}/Γ(a)` on `x > 0`, and
`∂ₓ((−x)^a γ*(a, x)) = −(−x)^{a−1} e^{−x}/Γ(a)` on `x < 0`.

So on each half-line `x^a γ*` (resp. `(−x)^a γ*`) is strictly monotone, in the direction given by
the sign of `1/Γ(a)`, and has at most one zero. The signs of `γ*` at `0` (`1/Γ(a + 1)`), at
`+∞` (positive) and at `−∞` (the sign of `1/Γ(a)`) decide whether it has one.

* **`dlmf_8_13_i_nonneg`**: no real zeros for `a ≥ 0`.
* **`dlmf_8_13_i_a`**: for `1 − 2n < a < 2 − 2n` exactly one zero, negative.
* **`dlmf_8_13_i_b`**: for `−2n < a < 1 − 2n` exactly two zeros, one negative and one positive.
* **`dlmf_8_13_i_mono`**: the negative zero decreases as `a` increases in `(−1, 0)`.
* **`dlmf_8_13_1`**: `1 + 1/a < xm(a) < ln|a|` for `−1 < a < 0`.
* `dlmf_8_13_i_neg_nat`: `γ*(−n, 0) = 0` (from 8.4.12).
-/

open Complex Finset Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The integrating factors -/

theorem hasDerivAt_phiPos (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x ^ a * gStar a x) (rG a * (x ^ (a - 1) * Real.exp (-x))) x := by
  obtain ⟨D, hD, hode⟩ := hasDerivAt_gStar a x
  have h1 := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
  refine (h1.mul hD).congr_deriv ?_
  have hxa : x ^ a = x ^ (a - 1) * x := by rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [hxa]
  linear_combination x ^ (a - 1) * hode

theorem hasDerivAt_phiNeg (a : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun x => (-x) ^ a * gStar a x)
      (-(rG a * ((-x) ^ (a - 1) * Real.exp (-x)))) x := by
  obtain ⟨D, hD, hode⟩ := hasDerivAt_gStar a x
  have hnx : 0 < -x := by linarith
  have h1 := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hnx.ne')).comp x (hasDerivAt_neg x)
  refine (h1.mul hD).congr_deriv ?_
  have hxa : (-x) ^ a = (-x) ^ (a - 1) * (-x) := by
    rw [← Real.rpow_add_one hnx.ne', sub_add_cancel]
  simp only [Function.comp_apply]
  rw [hxa]
  linear_combination -((-x) ^ (a - 1)) * hode

theorem continuousOn_phiPos (a : ℝ) :
    ContinuousOn (fun x => x ^ a * gStar a x) (Ioi 0) := fun _ hx =>
  (hasDerivAt_phiPos a hx).continuousAt.continuousWithinAt

theorem continuousOn_phiNeg (a : ℝ) :
    ContinuousOn (fun x => (-x) ^ a * gStar a x) (Iio 0) := fun _ hx =>
  (hasDerivAt_phiNeg a hx).continuousAt.continuousWithinAt

theorem phiPos_strictMonoOn {a : ℝ} (hc : 0 < rG a) :
    StrictMonoOn (fun x => x ^ a * gStar a x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_phiPos a) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_phiPos a hx).deriv]
  have : 0 < x ^ (a - 1) := Real.rpow_pos_of_pos hx _
  positivity

theorem phiPos_strictAntiOn {a : ℝ} (hc : rG a < 0) :
    StrictAntiOn (fun x => x ^ a * gStar a x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_phiPos a) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_phiPos a hx).deriv]
  have : 0 < x ^ (a - 1) * Real.exp (-x) := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  nlinarith

theorem phiNeg_strictAntiOn {a : ℝ} (hc : 0 < rG a) :
    StrictAntiOn (fun x => (-x) ^ a * gStar a x) (Iio 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iio 0) (continuousOn_phiNeg a) fun x hx => ?_
  rw [interior_Iio] at hx
  have hx' : x < 0 := hx
  rw [(hasDerivAt_phiNeg a hx').deriv]
  have : 0 < (-x) ^ (a - 1) * Real.exp (-x) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  nlinarith

theorem phiNeg_strictMonoOn {a : ℝ} (hc : rG a < 0) :
    StrictMonoOn (fun x => (-x) ^ a * gStar a x) (Iio 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 0) (continuousOn_phiNeg a) fun x hx => ?_
  rw [interior_Iio] at hx
  have hx' : x < 0 := hx
  rw [(hasDerivAt_phiNeg a hx').deriv]
  have : 0 < (-x) ^ (a - 1) * Real.exp (-x) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  nlinarith

/-! ### A monotone function with a sign change has exactly one zero -/

theorem existsUnique_zero_of_injOn {f : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hc : ContinuousOn f s) (hinj : InjOn f s) {p q : ℝ} (hp : p ∈ s) (hq : q ∈ s)
    (hneg : f p < 0) (hpos : 0 < f q) : ∃! x, x ∈ s ∧ f x = 0 := by
  have hex : ∃ x ∈ s, f x = 0 := by
    rcases le_total p q with hpq | hqp
    · have hsub : Icc p q ⊆ s := hs.out hp hq
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hpq (hc.mono hsub)
        ⟨hneg.le, hpos.le⟩
      exact ⟨x, hsub hx, hx0⟩
    · have hsub : Icc q p ⊆ s := hs.out hq hp
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hqp (hc.mono hsub)
        ⟨hneg.le, hpos.le⟩
      exact ⟨x, hsub hx, hx0⟩
  obtain ⟨x, hx, hx0⟩ := hex
  exact ⟨x, ⟨hx, hx0⟩, fun y ⟨hy, hy0⟩ => hinj hy hx (hy0.trans hx0.symm)⟩

/-! ### Points with a given sign -/

theorem exists_pos_near_zero {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) :
    ∃ x, 0 < x ∧ P x := by
  obtain ⟨x, hx, hP⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨x, hP, hx⟩

theorem exists_neg_near_zero {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, P x) : ∃ x, x < 0 ∧ P x := by
  obtain ⟨x, hx, hP⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  exact ⟨x, hP, hx⟩

theorem gStar_zero_right_eq (a : ℝ) (ha0 : a ≠ 0) : gStar a 0 = rG a / a := by
  rw [gStar_zero_right, rG_eq_mul a]; field_simp

/-- `γ*` has the sign of `1/Γ(a)` for large negative `x` (`a < 0`, not an integer). -/
theorem eventually_gStar_sign {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (ha0 : a < 0) :
    ∀ᶠ x in atBot, 0 < rG a * gStar a x := by
  filter_upwards [eventually_gG_pos ha ha0] with x hx
  rw [gStar_eq_rG_mul_gG ha, ← mul_assoc]
  have : rG a ≠ 0 := by
    intro h
    rw [rG, inv_eq_zero, Real.Gamma_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    exact ha m hm
  exact mul_pos (mul_self_pos.mpr this) hx

/-! ### The two cases for negative `a` -/

theorem zero_set_of_rG_pos {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (ha0 : a < 0) (hc : 0 < rG a) :
    ∃ xm xp : ℝ, xm < 0 ∧ 0 < xp ∧ ∀ x, gStar a x = 0 ↔ x = xm ∨ x = xp := by
  have hF0 : gStar a 0 < 0 := by
    rw [gStar_zero_right_eq a ha0.ne]; exact div_neg_of_pos_of_neg hc ha0
  have hnear : ∀ᶠ x in 𝓝 0, gStar a x < 0 :=
    (continuous_gStar a).continuousAt.eventually (gt_mem_nhds hF0)
  -- the positive zero
  obtain ⟨p, hp0, hp⟩ := exists_pos_near_zero hnear
  obtain ⟨q, hq, hq0⟩ := ((eventually_gStar_pos a).and (eventually_gt_atTop 0)).exists
  have hpos := existsUnique_zero_of_injOn ordConnected_Ioi (continuousOn_phiPos a)
    (phiPos_strictMonoOn hc).injOn (p := p) (q := q) hp0 hq0
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hp0 _) hp)
    (mul_pos (Real.rpow_pos_of_pos hq0 _) hq)
  -- the negative zero
  obtain ⟨p', hp'0, hp'⟩ := exists_neg_near_zero hnear
  obtain ⟨q', hq', hq'0⟩ := ((eventually_gStar_sign ha ha0).and (eventually_lt_atBot 0)).exists
  have hq'pos : 0 < gStar a q' := pos_of_mul_pos_right hq' hc.le
  have hneg := existsUnique_zero_of_injOn ordConnected_Iio (continuousOn_phiNeg a)
    (phiNeg_strictAntiOn hc).injOn (p := p') (q := q') hp'0 hq'0
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith) _) hp')
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hq'pos)
  obtain ⟨xp, ⟨hxp, hzp⟩, hup⟩ := hpos
  obtain ⟨xm, ⟨hxm, hzm⟩, hum⟩ := hneg
  refine ⟨xm, xp, hxm, hxp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases lt_trichotomy x 0 with h | h | h
    · left
      exact hum x ⟨h, by simp [hx]⟩
    · subst h; exact absurd hx hF0.ne
    · right
      exact hup x ⟨h, by simp [hx]⟩
  · rcases hx with h | h
    · rw [h]
      have hr := Real.rpow_pos_of_pos (show 0 < -xm by linarith [mem_Iio.mp hxm]) a
      exact (mul_eq_zero.mp hzm).resolve_left hr.ne'
    · rw [h]
      have hr := Real.rpow_pos_of_pos hxp a
      exact (mul_eq_zero.mp hzp).resolve_left hr.ne'

theorem zero_set_of_rG_neg {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (ha0 : a < 0) (hc : rG a < 0) :
    ∃ xm : ℝ, xm < 0 ∧ ∀ x, gStar a x = 0 ↔ x = xm := by
  have hF0 : 0 < gStar a 0 := by
    rw [gStar_zero_right_eq a ha0.ne]; exact div_pos_of_neg_of_neg hc ha0
  have hnear : ∀ᶠ x in 𝓝 0, 0 < gStar a x :=
    (continuous_gStar a).continuousAt.eventually (lt_mem_nhds hF0)
  -- no zeros for `x ≥ 0`
  have hposF : ∀ x, 0 ≤ x → 0 < gStar a x := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact hF0
    obtain ⟨X, hX, hXx⟩ := ((eventually_gStar_pos a).and (eventually_gt_atTop x)).exists
    have hlt := phiPos_strictAntiOn hc (a := a) hx (show (0 : ℝ) < X by linarith) hXx
    have h1 : 0 < X ^ a * gStar a X := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hX
    have h2 : 0 < x ^ a * gStar a x := h1.trans hlt
    exact pos_of_mul_pos_right h2 (Real.rpow_pos_of_pos hx _).le
  -- one negative zero
  obtain ⟨p', hp'0, hp'⟩ := exists_neg_near_zero hnear
  obtain ⟨q', hq', hq'0⟩ := ((eventually_gStar_sign ha ha0).and (eventually_lt_atBot 0)).exists
  have hq'neg : gStar a q' < 0 := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨xm, ⟨hxm, hzm⟩, hum⟩ := existsUnique_zero_of_injOn ordConnected_Iio
    (continuousOn_phiNeg a) (phiNeg_strictMonoOn hc).injOn (p := q') (q := p') hq'0 hp'0
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith) _) hq'neg)
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hp')
  refine ⟨xm, hxm, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases lt_or_ge x 0 with h | h
    · exact hum x ⟨h, by simp [hx]⟩
    · exact absurd hx (hposF x h).ne'
  · rw [hx]
    have hr := Real.rpow_pos_of_pos (show 0 < -xm by linarith [mem_Iio.mp hxm]) a
    exact (mul_eq_zero.mp hzm).resolve_left hr.ne'

/-! ### The theorems -/

/-- Values in `(−m − 1, −m)` are not nonpositive integers. -/
theorem ne_neg_nat_of_mem {m : ℕ} {a : ℝ} (h1 : -((m : ℝ) + 1) < a) (h2 : a < -(m : ℝ)) :
    ∀ n : ℕ, a ≠ -n := by
  intro n hn
  subst hn
  have h3 : (m : ℝ) < n := by linarith
  have h4 : (n : ℝ) < m + 1 := by linarith
  have h5 : m < n := by exact_mod_cast h3
  have h6 : n < m + 1 := by exact_mod_cast h4
  omega

/-- **DLMF §8.13(i)**: `γ*(a, x)` has no real zeros for `a ≥ 0`; it is positive. -/
theorem dlmf_8_13_i_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 < gStar a x := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [gStar_zero_left]; norm_num
  have hc := rG_pos ha
  have hF0 : 0 < gStar a 0 := by rw [gStar_zero_right]; exact rG_pos (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- `(−x)^a γ*` is strictly decreasing on `(−∞, 0]` and vanishes at `0`
    have hcont : ContinuousOn (fun x => (-x) ^ a * gStar a x) (Set.Iic 0) := by
      intro y hy
      refine ContinuousAt.continuousWithinAt ?_
      exact ((Real.continuousAt_rpow_const _ a (Or.inr ha.le)).comp
        (continuous_neg.continuousAt)).mul (continuous_gStar a).continuousAt
    have hanti : StrictAntiOn (fun x => (-x) ^ a * gStar a x) (Set.Iic 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic 0) hcont fun y hy => ?_
      rw [interior_Iic] at hy
      rw [(hasDerivAt_phiNeg a hy).deriv]
      have : 0 < (-y) ^ (a - 1) * Real.exp (-y) :=
        mul_pos (Real.rpow_pos_of_pos (by linarith [mem_Iio.mp hy]) _) (Real.exp_pos _)
      nlinarith
    have hlt := hanti (show x ∈ Set.Iic 0 from hx.le) (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hx
    simp only [neg_zero, Real.zero_rpow ha.ne', zero_mul] at hlt
    exact pos_of_mul_pos_right hlt (Real.rpow_pos_of_pos (by linarith) _).le
  · exact hF0
  · have hcont : ContinuousOn (fun x => x ^ a * gStar a x) (Set.Ici 0) := by
      intro y hy
      exact ((Real.continuousAt_rpow_const _ a (Or.inr ha.le)).mul
        (continuous_gStar a).continuousAt).continuousWithinAt
    have hmono : StrictMonoOn (fun x => x ^ a * gStar a x) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hasDerivAt_phiPos a hy).deriv]
      have : 0 < y ^ (a - 1) := Real.rpow_pos_of_pos hy _
      positivity
    have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (show x ∈ Set.Ici 0 from hx.le) hx
    simp only [Real.zero_rpow ha.ne', zero_mul] at hlt
    exact pos_of_mul_pos_right hlt (Real.rpow_pos_of_pos hx _).le

/-- **DLMF §8.13(i)(a)**: for `1 − 2n < a < 2 − 2n` (`n ≥ 1`), `γ*(a, x)` has exactly one real
zero `xm(a)`, which is negative. -/
theorem dlmf_8_13_i_a {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : 1 - 2 * (n : ℝ) < a)
    (h2 : a < 2 - 2 * (n : ℝ)) : ∃ xm : ℝ, xm < 0 ∧ ∀ x, gStar a x = 0 ↔ x = xm := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hl : -(((2 * j : ℕ) : ℝ) + 1) < a := by push_cast at h1 ⊢; linarith
  have hr : a < -((2 * j : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
  have hs := rG_sign (2 * j) hl hr
  rw [show 2 * j + 1 = 2 * j + 1 from rfl, pow_succ, pow_mul] at hs
  norm_num at hs
  have ha0 : a < 0 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; push_cast at hr; linarith
  exact zero_set_of_rG_neg (ne_neg_nat_of_mem hl hr) ha0 (by linarith)

/-- **DLMF §8.13(i)(b)**: for `−2n < a < 1 − 2n` (`n ≥ 1`), `γ*(a, x)` has exactly two real
zeros, `xm(a) < 0 < xp(a)`. -/
theorem dlmf_8_13_i_b {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (h1 : -2 * (n : ℝ) < a)
    (h2 : a < 1 - 2 * (n : ℝ)) :
    ∃ xm xp : ℝ, xm < 0 ∧ 0 < xp ∧ ∀ x, gStar a x = 0 ↔ x = xm ∨ x = xp := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hl : -(((2 * j + 1 : ℕ) : ℝ) + 1) < a := by push_cast at h1 ⊢; linarith
  have hr : a < -((2 * j + 1 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
  have hs := rG_sign (2 * j + 1) hl hr
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul] at hs
  norm_num at hs
  have ha0 : a < 0 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; push_cast at hr; linarith
  exact zero_set_of_rG_pos (ne_neg_nat_of_mem hl hr) ha0 hs

/-- **DLMF §8.13(i)**, from 8.4.12: `γ*(−n, 0) = 0`, `n = 1, 2, …`. -/
theorem dlmf_8_13_i_neg_nat {n : ℕ} (hn : 1 ≤ n) : gStar (-n) 0 = 0 := by
  rw [gStar_neg_nat, zero_pow (by omega)]

/-! ### The negative zero for `−1 < a < 0` -/

/-- The terms of `gG` as functions of `y = −x`. -/
theorem gG_term_eq (a y : ℝ) (k : ℕ) :
    y ^ k / ((k ! : ℝ) * (a + k)) = y ^ k / k ! * (1 / (a + k)) := by
  rw [div_mul_eq_div_div, div_eq_mul_one_div (y ^ k / k !)]

/-- For `x < 0`, `gG(·, x)` is strictly decreasing on `(−m − 1, −m)`. -/
theorem gG_strictAnti_param {m : ℕ} {a₁ a₂ x : ℝ} (hx : x < 0) (h1 : -((m : ℝ) + 1) < a₁)
    (h12 : a₁ < a₂) (h2 : a₂ < -(m : ℝ)) : gG a₂ x < gG a₁ x := by
  have hy : 0 < -x := by linarith
  have hterm : ∀ k : ℕ, (-x) ^ k / ((k ! : ℝ) * (a₂ + k)) < (-x) ^ k / ((k ! : ℝ) * (a₁ + k)) := by
    intro k
    rw [gG_term_eq a₂ (-x) k, gG_term_eq a₁ (-x) k]
    have hc : 0 < (-x) ^ k / (k ! : ℝ) := by positivity
    refine mul_lt_mul_of_pos_left ?_ hc
    rcases le_or_gt k m with hk | hk
    · have : (k : ℝ) ≤ m := by exact_mod_cast hk
      exact one_div_lt_one_div_of_neg_of_lt (by linarith) (by linarith)
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact (summable_gG a₂ x).tsum_lt_tsum (fun k => (hterm k).le) (hterm 0) (summable_gG a₁ x)

/-- For `−1 < a < 0`, `gG(a, ·)` is antitone on `(−∞, 0)`. -/
theorem gG_antitone_left {a x x' : ℝ} (ha1 : -1 < a) (_ha2 : a < 0) (hxx : x ≤ x')
    (hx' : x' < 0) : gG a x' ≤ gG a x := by
  refine (summable_gG a x').tsum_le_tsum (fun k => ?_) (summable_gG a x)
  rcases k with _ | k
  · simp
  · have hak : 0 < a + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h1 : (-x') ^ (k + 1) ≤ (-x) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact div_le_div_of_nonneg_right h1 (by positivity)

theorem rG_ne_zero_of {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) : rG a ≠ 0 := by
  intro h
  rw [rG, inv_eq_zero, Real.Gamma_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  exact ha m hm

theorem gG_eq_zero_of {a x : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (hz : gStar a x = 0) : gG a x = 0 := by
  rw [gStar_eq_rG_mul_gG ha] at hz
  exact (mul_eq_zero.mp hz).resolve_left (rG_ne_zero_of ha)

/-- **DLMF §8.13(i)**: the negative zero `xm(a)` decreases monotonically in `−1 < a < 0`. -/
theorem dlmf_8_13_i_mono {a₁ a₂ x₁ x₂ : ℝ} (h1 : -1 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < 0)
    (hx₁ : x₁ < 0) (hx₂ : x₂ < 0) (hz₁ : gStar a₁ x₁ = 0) (hz₂ : gStar a₂ x₂ = 0) : x₂ < x₁ := by
  have hm : ∀ a : ℝ, -1 < a → a < 0 → ∀ n : ℕ, a ≠ -n := fun a ha1 ha2 =>
    ne_neg_nat_of_mem (m := 0) (by simpa using ha1) (by simpa using ha2)
  have hz₁' := gG_eq_zero_of (hm a₁ h1 (by linarith)) hz₁
  have hz₂' := gG_eq_zero_of (hm a₂ (by linarith) h2) hz₂
  have hlt := gG_strictAnti_param (m := 0) hx₁ (by simpa using h1) h12 (by simpa using h2)
  rw [hz₁'] at hlt
  by_contra hge
  push Not at hge
  have := gG_antitone_left (a := a₂) (by linarith) h2 hge hx₂
  linarith

/-- **DLMF 8.13.1**: `1 + 1/a < xm(a) < ln|a|`, `−1 < a < 0`. -/
theorem dlmf_8_13_1 {a x : ℝ} (ha1 : -1 < a) (ha2 : a < 0) (hx : x < 0) (hz : gStar a x = 0) :
    1 + a⁻¹ < x ∧ x < Real.log |a| := by
  have hna : ∀ n : ℕ, a ≠ -n :=
    ne_neg_nat_of_mem (m := 0) (by simpa using ha1) (by simpa using ha2)
  have hzG := gG_eq_zero_of hna hz
  have hs := summable_gG a
  -- splitting off the first two terms
  have hsplit : ∀ x : ℝ, gG a x = 1 / a + -x / (1 + a) +
      ∑' k : ℕ, (-x) ^ (k + 2) / (((k + 2 : ℕ) ! : ℝ) * (a + ((k + 2 : ℕ) : ℝ))) := by
    intro x
    rw [gG, (hs x).tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr (hs x)).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, CharP.cast_eq_zero, add_zero,
      zero_add, pow_one, Nat.factorial_one]
    push_cast
    ring_nf
  have hab : 0 < -a := by linarith
  have ha1' : 0 < 1 + a := by linarith
  constructor
  · -- at `x = 1 + 1/a` the first two terms cancel and the rest is positive
    by_contra hle
    push Not at hle
    set xL := 1 + a⁻¹ with hxL
    have hxL0 : xL < 0 := by
      rw [hxL]
      have : a⁻¹ < -1 := by
        rw [inv_eq_one_div, div_lt_iff_of_neg ha2]; linarith
      linarith
    have hyL : 0 < -xL := by linarith
    have hpos : 0 < gG a xL := by
      rw [hsplit]
      have ha0 : a ≠ 0 := ha2.ne
      have h0 : 1 / a + -xL / (1 + a) = 0 := by
        rw [hxL]; field_simp; ring
      rw [h0, zero_add]
      refine ((summable_nat_add_iff 2).mpr (hs xL)).tsum_pos (fun k => ?_) 0 ?_
      · have : 0 < a + ((k + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        positivity
      · have : 0 < a + ((0 + 2 : ℕ) : ℝ) := by push_cast; linarith
        positivity
    have := gG_antitone_left ha1 ha2 hle hxL0
    linarith
  · -- at `x = ln|a|`
    by_contra hge
    push Not at hge
    set b := -a with hb
    set xU := Real.log |a| with hxU
    have habs : |a| = b := by rw [hb, abs_of_neg ha2]
    have hb1 : b < 1 := by linarith
    have hxU0 : xU < 0 := by rw [hxU, habs]; exact Real.log_neg hab hb1
    set y := -xU with hy
    have hy0 : 0 < y := by linarith
    have hey : Real.exp y = 1 / b := by
      rw [hy, hxU, habs, Real.exp_neg, Real.exp_log hab, one_div]
    have hneg : gG a xU < 0 := by
      rw [hsplit]
      -- the tail is below that of `e^y`
      have hexp : HasSum (fun k : ℕ => y ^ (k + 2) / ((k + 2 : ℕ) ! : ℝ))
          (Real.exp y - 1 - y) := by
        have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
        rw [← Real.exp_eq_exp_ℝ] at h
        have := (hasSum_nat_add_iff' 2).mpr h
        simpa [sum_range_succ, sub_sub] using this
      have htail : ∑' k : ℕ, (-xU) ^ (k + 2) / (((k + 2 : ℕ) ! : ℝ) * (a + ((k + 2 : ℕ) : ℝ))) <
          Real.exp y - 1 - y := by
        rw [← hexp.tsum_eq]
        refine ((summable_nat_add_iff 2).mpr (hs xU)).tsum_lt_tsum (i := 0) (fun k => ?_) ?_
          hexp.summable
        · have h1 : 1 ≤ a + ((k + 2 : ℕ) : ℝ) := by
            push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          rw [← hy, div_mul_eq_div_div]
          exact div_le_self (by positivity) h1
        · have h1 : 1 < a + ((0 + 2 : ℕ) : ℝ) := by push_cast; linarith
          rw [← hy, div_mul_eq_div_div]
          exact div_lt_self (by positivity) h1
      have hlog : b * y < 1 - b := by
        have := Real.log_lt_sub_one_of_pos (x := 1 / b) (by positivity)
          (by rw [ne_eq, one_div, inv_eq_one]; linarith)
        rw [← hey, Real.log_exp] at this
        rw [lt_sub_iff_add_lt] at this
        have hb0 : 0 < b := hab
        calc b * y < b * (1 / b - 1) := by nlinarith
          _ = 1 - b := by field_simp
      have hfirst : 1 / a + -xU / (1 + a) + (Real.exp y - 1 - y) = b * y / (1 - b) - 1 := by
        rw [hey, ← hy]
        have : a = -b := by rw [hb]; ring
        rw [this, show (1 : ℝ) + -b = 1 - b by ring]
        have hb0 : b ≠ 0 := by linarith
        have hb1' : 1 - b ≠ 0 := by linarith
        field_simp
        ring
      have : b * y / (1 - b) - 1 < 0 := by
        rw [sub_neg, div_lt_one (by linarith)]; exact hlog
      linarith
    have := gG_antitone_left ha1 ha2 hge hx
    linarith

end Azurite.DLMF
