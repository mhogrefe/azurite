/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section6Reciprocal
public import Azurite.Texts.DLMF.Chapter12.Section2Phase
public import Azurite.Texts.DLMF.Chapter12.Section5
public import Mathlib.Order.Monotone.Odd

@[expose] public section

/-!
# DLMF §12.3 Graphics: facts read from Figures 12.3.1–12.3.4, 12.3.8, 12.3.10

For real `a`, `x`:

* **Limits.** `U(a, x), U′(a, x) → 0` and `V(a, x) → ∞` as `x → ∞`, for every `a` (`tendsto_pcfUr_atTop`, `tendsto_pcfVr_atTop`). As `x → −∞`:
  `U(a, x) → ±∞` with the sign of `Γ(½ + a)`, or `→ 0` if `a = −½, −3/2, …` (`pcfUr_atBot`); `V(a, x) → ±∞` with the sign of `sin(πa)`, or `→ 0` if `a ∈ ℤ`
  (`pcfVr_atBot`). This explains every end of the curves in Figures 12.3.1–12.3.4.
* **Figure 12.3.1** (`a ≥ 0`): `U(a, ·)` is positive and strictly decreasing (`pcfUr_pos`, `pcfUr_strictAnti`). For `−½ < a < b` the quotient `U(b, x)/U(a, x)` is
  strictly decreasing, so two of the curves meet at most once (`pcfUr_ratio_strictAnti`); for `½ ≤ a < b` they do not meet for `x ≥ 0` (`pcfUr_lt_of_lt`).
* **Figure 12.3.2** (`a ≥ 0`): `V(a, ·)` is strictly increasing on `[0, ∞)`, positive on `(0, ∞)` (`pcfVr_pos`, `pcfVr_strictMonoOn`); for `a = n = 1, 2, …` it is
  positive and strictly increasing on `ℝ`, `V(n, x) = (Γ(n + ½)/π)U(n, −x)` (`pcfVr_nat`). `V(½, ·)` is even, `V(7/2, ·)` odd (12.2.14).
* **Figures 12.3.3, 12.3.4, 12.3.10**: `U(−½, z) = e^{−¼z²}`, `U(−7/2, z) = (z³ − 3z)e^{−¼z²}` with exactly the zeros `0, ±√3` (`pcfU_neg_seven_half`);
  `V(−½, ·)` is odd and strictly increasing (`pcfVr_neg_half`).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Real forms of the formulas used -/

theorem pcf_reflection_real (a x : ℝ) : pcfUr a (-x) = -Real.sin (π * a) * pcfUr a x + π / Real.Gamma (1 / 2 + a) * pcfVr a x ∧
    pcfVr a (-x) = Real.cos (π * a) / Real.Gamma (1 / 2 - a) * pcfUr a x + Real.sin (π * a) * pcfVr a x := by
  have h1 := dlmf_12_2_15 a x
  have h2 := dlmf_12_2_16 a x
  have g1 : Gamma (1 / 2 + (a : ℂ)) = Real.Gamma (1 / 2 + a) := by rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have g2 : Gamma (1 / 2 - (a : ℂ)) = Real.Gamma (1 / 2 - a) := by rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [← ofReal_neg, (pcf_ofReal a (-x)).1, (pcf_ofReal a x).1, (pcf_ofReal a x).2, g1, ← ofReal_mul, ← ofReal_sin] at h1
  rw [← ofReal_neg, (pcf_ofReal a (-x)).2, (pcf_ofReal a x).1, (pcf_ofReal a x).2, g2, ← ofReal_mul, ← ofReal_sin, ← ofReal_cos] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- 12.8.3 and 12.8.2, real. -/
theorem pcfUDr_eq (a x : ℝ) : pcfUDr a x = x / 2 * pcfUr a x - pcfUr (a - 1) x ∧ pcfUDr a x = -(x / 2) * pcfUr a x - (a + 1 / 2) * pcfUr (a + 1) x := by
  have h1 := congrArg re (pcfU_lower a x)
  have h2 := congrArg re (pcfU_raise a x)
  have e1 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : -((a : ℂ) + 1 / 2) = ((-(a + 1 / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [sub_re, e1, re_ofReal_mul, show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl] at h1
  rw [add_re, e1, e2, re_ofReal_mul, re_ofReal_mul, show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl] at h2
  unfold pcfUDr pcfUr
  exact ⟨by linarith, by linarith⟩

/-- 12.5.1 for real `a > −½`, `x`. -/
theorem pcfUr_eq_integral {a : ℝ} (ha : -1 / 2 < a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t))) (Ioi 0) ∧
    pcfUr a x = Real.exp (-(1 / 4 * x ^ 2)) / Real.Gamma (1 / 2 + a) * ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) := by
  have h := dlmf_12_5_1 (a := (a : ℂ)) (by simpa using ha) x
  have hs : 0 < ((a : ℂ) + 1 / 2).re := by rw [add_re, ofReal_re]; norm_num; linarith
  have hi := integrableOn_pcfJ hs x
  have e (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : (t : ℂ) ^ ((a : ℂ) - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + x * t)) =
      ((t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_cpow (le_of_lt ht)]; push_cast; rfl
  constructor
  · rw [show (a : ℂ) + 1 / 2 - 1 = a - 1 / 2 by ring] at hi
    have h2 : IntegrableOn (fun t : ℝ => (((t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) : ℝ) : ℂ))) (Ioi 0) := hi.congr_fun e measurableSet_Ioi
    exact h2.re.congr_fun (fun t _ => ofReal_re _) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal, (pcf_ofReal a x).1,
      show Gamma (1 / 2 + (a : ℂ)) = Real.Gamma (1 / 2 + a) by rw [← Complex.Gamma_ofReal]; push_cast; rfl,
      show cexp (-(1 / 4 * (x : ℂ) ^ 2)) = Real.exp (-(1 / 4 * x ^ 2)) by push_cast; rfl] at h
    exact_mod_cast h

/-- **Figure 12.3.1**: `U(a, x) > 0`, `a > −½`. -/
theorem pcfUr_pos {a : ℝ} (ha : -1 / 2 < a) (x : ℝ) : 0 < pcfUr a x := by
  obtain ⟨hi, he⟩ := pcfUr_eq_integral ha x
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + a by linarith)
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 < t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) := mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)
  have h1 : 0 < ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) hi]
    have : Ioi (0 : ℝ) ⊆ Function.support fun t : ℝ => t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) := fun t ht => (hp t ht).ne'
    rw [inter_eq_right.2 this, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [he]; positivity

theorem pcfUr_le {a : ℝ} (ha : -1 / 2 < a) {x : ℝ} (hx : 0 ≤ x) : pcfUr a x ≤ pcfUr a 0 * Real.exp (-(1 / 4 * x ^ 2)) := by
  obtain ⟨hi, he⟩ := pcfUr_eq_integral ha x
  obtain ⟨hi0, he0⟩ := pcfUr_eq_integral ha 0
  have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 2 + a by linarith)
  have h1 : ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + x * t)) ≤ ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + 0 * t)) := by
    refine setIntegral_mono_on hi hi0 measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [mul_nonneg hx ht0.le]
  rw [he, he0]
  calc _ ≤ Real.exp (-(1 / 4 * x ^ 2)) / Real.Gamma (1 / 2 + a) * ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2 * t ^ 2 + 0 * t)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by norm_num; ring

/-! ### Decay of `U` as `x → ∞`, every `a` -/

/-- `U(a, x) = O(e^{−cx²})`, `x ≥ 0`, for every `c < ¼` and every real `a`. -/
theorem pcfUr_decay (a : ℝ) {c : ℝ} (hc : c < 1 / 4) : ∃ C, ∀ x, 0 ≤ x → |pcfUr a x| ≤ C * Real.exp (-(c * x ^ 2)) := by
  have key : ∀ n : ℕ, ∀ a : ℝ, -1 / 2 - n < a → ∀ c < (1 / 4 : ℝ), ∃ C, ∀ x, 0 ≤ x → |pcfUr a x| ≤ C * Real.exp (-(c * x ^ 2)) := by
    intro n
    induction n with
    | zero =>
      intro a ha c hc
      have ha' : -1 / 2 < a := by simpa using ha
      refine ⟨pcfUr a 0, fun x hx => ?_⟩
      rw [abs_of_pos (pcfUr_pos ha' x)]
      refine (pcfUr_le ha' hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pcfUr_pos ha' 0).le)
      nlinarith [sq_nonneg x]
    | succ n ih =>
      intro a ha c hc
      push_cast at ha
      set c' := (c + 1 / 4) / 2 with hc'
      set δ := c' - c with hδ
      have hδ0 : 0 < δ := by simp only [hδ, hc']; linarith
      obtain ⟨C₁, h1⟩ := ih (a + 1) (by linarith) c' (by simp only [hc']; linarith)
      obtain ⟨C₂, h2⟩ := ih (a + 1 + 1) (by linarith) c hc
      have hC₁ : 0 ≤ C₁ := by have := (abs_nonneg _).trans (h1 0 le_rfl); simpa using this
      refine ⟨C₁ * (1 + 1 / δ) + |a + 3 / 2| * C₂, fun x hx => ?_⟩
      have e : pcfUr a x = x * pcfUr (a + 1) x + (a + 3 / 2) * pcfUr (a + 1 + 1) x := by
        obtain ⟨p1, p2⟩ := pcfUDr_eq (a + 1) x
        rw [add_sub_cancel_right] at p1; linarith
      have hxe : x * Real.exp (-(c' * x ^ 2)) ≤ (1 + 1 / δ) * Real.exp (-(c * x ^ 2)) := by
        have e1 : Real.exp (-(c * x ^ 2)) = Real.exp (-(c' * x ^ 2)) * Real.exp (δ * x ^ 2) := by rw [← Real.exp_add]; congr 1; simp only [hδ]; ring
        have e2 : x ≤ (1 + 1 / δ) * Real.exp (δ * x ^ 2) := by
          have h3 := Real.add_one_le_exp (δ * x ^ 2)
          have h4 : (1 + 1 / δ) * (δ * x ^ 2 + 1) = 1 + δ * x ^ 2 + 1 / δ + x ^ 2 := by field_simp; ring
          have h5 : 0 < 1 / δ := by positivity
          have h6 : 0 ≤ δ * x ^ 2 := by positivity
          calc x ≤ (1 + 1 / δ) * (δ * x ^ 2 + 1) := by rw [h4]; nlinarith [sq_nonneg (x - 1)]
            _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
        rw [e1]
        calc _ = Real.exp (-(c' * x ^ 2)) * x := by ring
          _ ≤ Real.exp (-(c' * x ^ 2)) * ((1 + 1 / δ) * Real.exp (δ * x ^ 2)) := mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
          _ = _ := by ring
      rw [e]
      calc _ ≤ x * |pcfUr (a + 1) x| + |a + 3 / 2| * |pcfUr (a + 1 + 1) x| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hx]
        _ ≤ x * (C₁ * Real.exp (-(c' * x ^ 2))) + |a + 3 / 2| * (C₂ * Real.exp (-(c * x ^ 2))) :=
            add_le_add (mul_le_mul_of_nonneg_left (h1 x hx) hx) (mul_le_mul_of_nonneg_left (h2 x hx) (abs_nonneg _))
        _ = C₁ * (x * Real.exp (-(c' * x ^ 2))) + |a + 3 / 2| * C₂ * Real.exp (-(c * x ^ 2)) := by ring
        _ ≤ C₁ * ((1 + 1 / δ) * Real.exp (-(c * x ^ 2))) + |a + 3 / 2| * C₂ * Real.exp (-(c * x ^ 2)) := by
            have := mul_le_mul_of_nonneg_left hxe hC₁; linarith
        _ = _ := by ring
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a)
  exact key n a (by linarith) c hc

/-- **Figures 12.3.1, 12.3.3**: `U(a, x) → 0`, `U′(a, x) → 0` as `x → ∞`, every real `a`. -/
theorem tendsto_pcfUr_atTop (a : ℝ) : Tendsto (pcfUr a) atTop (𝓝 0) ∧ Tendsto (pcfUDr a) atTop (𝓝 0) := by
  have key (a : ℝ) : Tendsto (pcfUr a) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := pcfUr_decay a (show (1 / 8 : ℝ) < 1 / 4 by norm_num)
    have h1 : Tendsto (fun x : ℝ => C * Real.exp (-(1 / 8 * x ^ 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => -(1 / 8 * x ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with x hx using hC x hx
  refine ⟨key a, ?_⟩
  have h := ((key (a - 1)).add ((key (a + 1)).const_mul (a + 1 / 2))).const_mul (-(1 / 2))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun x => ?_
  obtain ⟨p1, p2⟩ := pcfUDr_eq a x
  linarith

/-- If `U(a, ·) > 0` and `¼x² + a > 0` for `x > X`, then `U′ < 0` there. -/
theorem pcfUDr_neg_of {a X : ℝ} (hq : ∀ x, X < x → 0 < 1 / 4 * x ^ 2 + a) (hU : ∀ x, X < x → 0 < pcfUr a x) {x : ℝ} (hx : X < x) : pcfUDr a x < 0 := by
  have hm : StrictMonoOn (pcfUDr a) (Ioi X) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi X) (fun y _ => (hasDerivAt_pcf_real a y).1.2.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_pcf_real a y).1.2.deriv]; exact mul_pos (hq y hy) (hU y hy)
  have h1 : pcfUDr a x < pcfUDr a (x + 1) := hm hx (show X < x + 1 by linarith) (by linarith)
  refine h1.trans_le (ge_of_tendsto (tendsto_pcfUr_atTop a).2 ?_)
  filter_upwards [eventually_ge_atTop (x + 1)] with y hy
  exact hm.monotoneOn (show X < x + 1 by linarith) (show X < y by linarith) hy

/-- `U(a, x) > 0`, `U′(a, x) < 0` for large `x`, every real `a`. -/
theorem pcfUr_eventually (a : ℝ) : ∃ X, 0 ≤ X ∧ ∀ x, X < x → 0 < 1 / 4 * x ^ 2 + a ∧ 0 < pcfUr a x ∧ pcfUDr a x < 0 := by
  have hq (a : ℝ) (x : ℝ) (hx : 2 * (1 + |a|) < x) : 0 < 1 / 4 * x ^ 2 + a := by
    have := neg_abs_le a
    have := abs_nonneg a
    nlinarith
  have key : ∀ n : ℕ, ∀ a : ℝ, -1 / 2 - n < a → ∃ X, 0 ≤ X ∧ ∀ x, X < x → 0 < 1 / 4 * x ^ 2 + a ∧ 0 < pcfUr a x ∧ pcfUDr a x < 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have ha' : -1 / 2 < a := by simpa using ha
      exact ⟨2 * (1 + |a|), by positivity, fun x hx => ⟨hq a x hx, pcfUr_pos ha' x, pcfUDr_neg_of (hq a) (fun y _ => pcfUr_pos ha' y) hx⟩⟩
    | succ n ih =>
      intro a ha
      push_cast at ha
      obtain ⟨X, hX0, hX⟩ := ih (a + 1) (by linarith)
      set Y := max X (2 * (1 + |a|))
      have hU : ∀ x, Y < x → 0 < pcfUr a x := fun x hx => by
        obtain ⟨-, h1, h2⟩ := hX x ((le_max_left _ _).trans_lt hx)
        have p1 := (pcfUDr_eq (a + 1) x).1
        rw [add_sub_cancel_right] at p1
        have hx0 : 0 < x := hX0.trans_lt ((le_max_left _ _).trans_lt hx)
        have : 0 < x / 2 * pcfUr (a + 1) x := by positivity
        linarith
      have hq' : ∀ x, Y < x → 0 < 1 / 4 * x ^ 2 + a := fun x hx => hq a x ((le_max_right _ _).trans_lt hx)
      exact ⟨Y, hX0.trans (le_max_left _ _), fun x hx => ⟨hq' x hx, hU x hx, pcfUDr_neg_of hq' hU hx⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 / 2 - a)
  exact key n a (by linarith)

/-! ### Growth of `V` as `x → ∞`, every `a` -/

theorem hasDerivAt_pcf_quot {a x : ℝ} (hU : pcfUr a x ≠ 0) : HasDerivAt (fun x => pcfVr a x / pcfUr a x) (√(2 / π) / pcfUr a x ^ 2) x := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := hasDerivAt_pcf_real a x
  refine (h2.div h1 hU).congr_deriv ?_
  rw [← pcf_wronskian_real a x]; ring

/-- A function with `f′ ≥ c > 0` for `x > X` tends to `∞`. -/
theorem tendsto_atTop_of_deriv_ge {f f' : ℝ → ℝ} {X c : ℝ} (hc : 0 < c) (hd : ∀ x, X < x → HasDerivAt f (f' x) x) (h : ∀ x, X < x → c ≤ f' x) :
    Tendsto f atTop atTop := by
  have h1 : ∀ x, X + 1 ≤ x → f (X + 1) + c * (x - (X + 1)) ≤ f x := fun x hx => by
    have := (convex_Ioi X).mul_sub_le_image_sub_of_le_deriv (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (by rwa [interior_Ioi] at hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [interior_Ioi] at hy; rw [(hd y hy).deriv]; exact h y hy) (X + 1) (show X < X + 1 by linarith) x (show X < x by linarith) hx
    linarith
  refine tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (X + 1)] with x hx using h1 x hx) ?_
  exact tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hc)

/-- **Figures 12.3.2, 12.3.4**: `V(a, x) → ∞` as `x → ∞`, every real `a`. -/
theorem tendsto_pcfVr_atTop (a : ℝ) : Tendsto (pcfVr a) atTop atTop := by
  obtain ⟨X, hX0, hX⟩ := pcfUr_eventually a
  have hc : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨tU, tU'⟩ := tendsto_pcfUr_atTop a
  -- `V/U → ∞`
  have hquot : Tendsto (fun x => pcfVr a x / pcfUr a x) atTop atTop := by
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (tU.eventually_lt_const one_pos)
    refine tendsto_atTop_of_deriv_ge (X := max X Y) hc (fun x hx => hasDerivAt_pcf_quot (hX x ((le_max_left _ _).trans_lt hx)).2.1.ne') fun x hx => ?_
    have h1 := (hX x ((le_max_left _ _).trans_lt hx)).2.1
    have h2 := hY x ((le_max_right _ _).trans hx.le)
    rw [le_div_iff₀ (by positivity)]
    have : pcfUr a x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hquot.eventually_gt_atTop 0)
  set Y := max X Z
  have hV : ∀ x, Y < x → 0 < pcfVr a x := fun x hx => by
    have h1 := (hX x ((le_max_left _ _).trans_lt hx)).2.1
    exact (div_pos_iff_of_pos_right h1).1 (hZ x ((le_max_right _ _).trans hx.le))
  have hV2 : StrictMonoOn (pcfVDr a) (Ioi Y) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi Y) (fun y _ => (hasDerivAt_pcf_real a y).2.2.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_pcf_real a y).2.2.deriv]; exact mul_pos (hX y ((le_max_left _ _).trans_lt hy)).1 (hV y hy)
  by_cases h : ∃ x, Y < x ∧ 0 < pcfVDr a x
  · obtain ⟨x₁, hx₁, hp⟩ := h
    exact tendsto_atTop_of_deriv_ge hp (fun x _ => (hasDerivAt_pcf_real a x).2.1) fun x hx => (hV2 hx₁ (show Y < x by linarith) hx).le
  -- otherwise `V` decreases and `−U′V ≥ √(2/π)`
  push Not at h
  exfalso
  have hanti : AntitoneOn (pcfVr a) (Ioi Y) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi Y) (fun y _ => (hasDerivAt_pcf_real a y).2.1.continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_pcf_real a y).2.1.differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_pcf_real a y).2.1.deriv]; exact h y hy
  have h1 : Tendsto (fun x => -pcfUDr a x * pcfVr a (Y + 1)) atTop (𝓝 0) := by simpa using tU'.neg.mul_const (pcfVr a (Y + 1))
  obtain ⟨x, hx1, hx2⟩ := ((h1.eventually_lt_const hc).and (eventually_ge_atTop (Y + 1))).exists
  have hx : Y < x := by linarith
  obtain ⟨-, h2, h3⟩ := hX x ((le_max_left _ _).trans_lt hx)
  have hW := pcf_wronskian_real a x
  have h4 := hanti (show Y < Y + 1 by linarith) hx hx2
  have h5 := mul_nonneg h2.le (neg_nonneg.2 (h x hx))
  have h6 := mul_le_mul_of_nonneg_left h4 (neg_pos.2 h3).le
  linarith

/-! ### Limits as `x → −∞` -/

/-- **Figures 12.3.1, 12.3.3** as `x → −∞`: `U(a, x)` tends to `±∞` with the sign of `Γ(½ + a)`; for `a = −½, −3/2, …` it tends to `0`. -/
theorem pcfUr_atBot (a : ℝ) : ((∀ n : ℕ, 1 / 2 + a ≠ -n) → Tendsto (fun x => Real.Gamma (1 / 2 + a) * pcfUr a x) atBot atTop) ∧
    ∀ n : ℕ, a = -n - 1 / 2 → Tendsto (pcfUr a) atBot (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  obtain ⟨tU, -⟩ := tendsto_pcfUr_atTop a
  constructor
  · intro ha
    have hG := Real.Gamma_ne_zero ha
    have h := (((tendsto_pcfVr_atTop a).const_mul_atTop Real.pi_pos).atTop_add (tU.const_mul (-(Real.Gamma (1 / 2 + a) * Real.sin (π * a))))).comp hneg
    refine h.congr fun x => ?_
    have h1 := (pcf_reflection_real a (-x)).1
    rw [neg_neg] at h1
    simp only [Function.comp_apply]
    rw [h1]
    generalize Real.Gamma (1 / 2 + a) = G at hG ⊢
    field_simp; ring
  · rintro n rfl
    have h := (tU.const_mul (-Real.sin (π * (-n - 1 / 2)))).comp hneg
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    have h1 := (pcf_reflection_real (-n - 1 / 2) (-x)).1
    rw [neg_neg, show (1 / 2 : ℝ) + (-n - 1 / 2) = -n by ring, Real.Gamma_neg_nat_eq_zero, div_zero, zero_mul, add_zero] at h1
    exact h1.symm

/-- **Figures 12.3.2, 12.3.4** as `x → −∞`: `V(a, x)` tends to `±∞` with the sign of `sin(πa)`; for `a ∈ ℤ` it tends to `0`. -/
theorem pcfVr_atBot (a : ℝ) : (0 < Real.sin (π * a) → Tendsto (pcfVr a) atBot atTop) ∧ (Real.sin (π * a) < 0 → Tendsto (pcfVr a) atBot atBot) ∧
    (Real.sin (π * a) = 0 → Tendsto (pcfVr a) atBot (𝓝 0)) := by
  have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have tU := (tendsto_pcfUr_atTop a).1.const_mul (Real.cos (π * a) / Real.Gamma (1 / 2 - a))
  have hr (x : ℝ) := (pcf_reflection_real a (-x)).2
  simp only [neg_neg] at hr
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · exact ((tU.add_atTop ((tendsto_pcfVr_atTop a).const_mul_atTop hs)).comp hneg).congr fun x => (hr x).symm
  · exact ((tU.add_atBot ((tendsto_pcfVr_atTop a).const_mul_atTop_of_neg hs)).comp hneg).congr fun x => (hr x).symm
  · rw [mul_zero] at tU
    exact (tU.comp hneg).congr fun x => by rw [hr, hs, zero_mul, add_zero]; rfl

/-! ### Figures 12.3.1 and 12.3.2 -/

/-- **Figure 12.3.1**: `U(a, ·)` is strictly decreasing on `ℝ`, `a ≥ 0`. -/
theorem pcfUr_strictAnti {a : ℝ} (ha : 0 ≤ a) : StrictAnti (pcfUr a) := by
  have ha' : -1 / 2 < a := by linarith
  have hm : Monotone (pcfUDr a) := monotone_of_deriv_nonneg (fun y => (hasDerivAt_pcf_real a y).1.2.differentiableAt) fun y => by
    rw [(hasDerivAt_pcf_real a y).1.2.deriv]; exact mul_nonneg (by positivity) (pcfUr_pos ha' y).le
  refine strictAnti_of_deriv_neg fun x => ?_
  rw [(hasDerivAt_pcf_real a x).1.1.deriv]
  have h1 : pcfUDr a (max x 1) < 0 := pcfUDr_neg_of (X := 0) (fun y hy => by positivity) (fun y _ => pcfUr_pos ha' y) (lt_max_of_lt_right one_pos)
  exact (hm (le_max_left x 1)).trans_lt h1

/-- **Figure 12.3.1**: for `−½ < a < b` the quotient `U(b, x)/U(a, x)` is strictly decreasing on `ℝ`; so the two curves meet at most once. -/
theorem pcfUr_ratio_strictAnti {a b : ℝ} (ha : -1 / 2 < a) (hab : a < b) : StrictAnti fun x => pcfUr b x / pcfUr a x := by
  have hb : -1 / 2 < b := ha.trans hab
  set N : ℝ → ℝ := fun x => pcfUDr b x * pcfUr a x - pcfUr b x * pcfUDr a x with hN
  have hd (x : ℝ) : HasDerivAt N ((b - a) * (pcfUr a x * pcfUr b x)) x := by
    obtain ⟨⟨h1, h2⟩, -⟩ := hasDerivAt_pcf_real a x
    obtain ⟨⟨h3, h4⟩, -⟩ := hasDerivAt_pcf_real b x
    exact ((h4.mul h1).sub (h3.mul h2)).congr_deriv (by ring)
  have hm : StrictMono N := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]; exact mul_pos (by linarith) (mul_pos (pcfUr_pos ha x) (pcfUr_pos hb x))
  have hl : Tendsto N atTop (𝓝 0) := by
    obtain ⟨t1, t2⟩ := tendsto_pcfUr_atTop a
    obtain ⟨t3, t4⟩ := tendsto_pcfUr_atTop b
    simpa using (t4.mul t1).sub (t3.mul t2)
  refine strictAnti_of_deriv_neg fun x => ?_
  have hU := pcfUr_pos ha x
  have hq : HasDerivAt (fun x => pcfUr b x / pcfUr a x) _ x := (hasDerivAt_pcf_real b x).1.1.div (hasDerivAt_pcf_real a x).1.1 hU.ne'
  rw [hq.deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  exact (hm (lt_add_one x)).trans_le (ge_of_tendsto hl (by filter_upwards [eventually_ge_atTop (x + 1)] with y hy using hm.monotone hy))

/-- `V(a, 0) ≥ 0`, `V′(a, 0) ≥ 0`, `a > −½`; real values at `0`. -/
theorem pcf_zero_real (a : ℝ) : pcfUr a 0 = √π / (2 ^ (a / 2 + 1 / 4) * Real.Gamma (3 / 4 + a / 2)) ∧
    pcfVr a 0 = π * 2 ^ (a / 2 + 1 / 4) / (Real.Gamma (3 / 4 - a / 2) ^ 2 * Real.Gamma (1 / 4 + a / 2)) ∧
    pcfVDr a 0 = π * 2 ^ (a / 2 + 3 / 4) / (Real.Gamma (1 / 4 - a / 2) ^ 2 * Real.Gamma (3 / 4 + a / 2)) := by
  have gr (y : ℝ) (z : ℂ) (h : z = y) : Gamma z = Real.Gamma y := by rw [h, Complex.Gamma_ofReal]
  have pr (y : ℝ) (z : ℂ) (h : z = y) : (2 : ℂ) ^ z = ((2 ^ y : ℝ) : ℂ) := by rw [h, ofReal_cpow two_pos.le]; push_cast; rfl
  obtain ⟨⟨u0, -⟩, v0, v1⟩ := pcf_values a
  refine ⟨?_, ?_, ?_⟩
  · rw [pcfUr, ofReal_zero, u0, pcfU0, gr (3 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 1 / 4) _ (by push_cast; ring), ← ofReal_mul, ← ofReal_div, ofReal_re]
  · rw [pcfVr, ofReal_zero, v0, pcfV0, gr (3 / 4 - a / 2) _ (by push_cast; ring), gr (1 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 1 / 4) _ (by push_cast; ring),
      ← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, ofReal_re]
  · rw [pcfVDr, ofReal_zero, v1, pcfV1, gr (1 / 4 - a / 2) _ (by push_cast; ring), gr (3 / 4 + a / 2) _ (by push_cast; ring), pr (a / 2 + 3 / 4) _ (by push_cast; ring),
      ← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, ofReal_re]

/-- `2ᶜΓ(c)` is strictly increasing for `c ≥ 1`, since `ln 2 + ψ(1) = ln 2 − γ > 0`. -/
theorem two_rpow_mul_Gamma_strictMonoOn : StrictMonoOn (fun c : ℝ => 2 ^ c * Real.Gamma c) (Ici 1) := by
  have hd {c : ℝ} (hc : 0 < c) : HasDerivAt (fun c : ℝ => 2 ^ c * Real.Gamma c) (2 ^ c * Real.Gamma c * (Real.log 2 + psiR c)) c := by
    have h1 : HasDerivAt (fun c : ℝ => (2 : ℝ) ^ c) (2 ^ c * Real.log 2) c := by
      simpa [mul_comm] using (hasDerivAt_id c).const_rpow two_pos
    refine (h1.mul (hasDerivAt_Gamma_real (not_mem_gammaPoles_of_re_pos (by simpa using hc)))).congr_deriv ?_
    rw [psiR]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun c hc => (hd (one_pos.trans_le hc)).continuousAt.continuousWithinAt) fun c hc => ?_
  rw [interior_Ici] at hc
  have hc0 : (0 : ℝ) < c := one_pos.trans hc
  have h1 : psiR 1 < psiR c := psiR_strictMonoOn_pos (show (0 : ℝ) < 1 from one_pos) hc0 hc
  rw [psiR_one] at h1
  have h2 := Real.eulerMascheroniConstant_lt_two_thirds
  have h3 := Real.log_two_gt_d9
  have h4 := Real.Gamma_pos_of_pos hc0
  rw [(hd hc0).deriv]
  exact mul_pos (by positivity) (by linarith)

/-- **Figure 12.3.1**: `U(b, x) < U(a, x)` for `x ≥ 0`, `½ ≤ a < b`. -/
theorem pcfUr_lt_of_lt {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) {x : ℝ} (hx : 0 ≤ x) : pcfUr b x < pcfUr a x := by
  have ha' : -1 / 2 < a := by linarith
  have h0 : pcfUr b 0 < pcfUr a 0 := by
    have hc : (3 / 4 + a / 2) ∈ Ici (1 : ℝ) := show (1 : ℝ) ≤ _ by linarith
    have hc' : (3 / 4 + b / 2) ∈ Ici (1 : ℝ) := show (1 : ℝ) ≤ _ by linarith
    have h1 := two_rpow_mul_Gamma_strictMonoOn hc hc' (show 3 / 4 + a / 2 < 3 / 4 + b / 2 by linarith)
    simp only at h1
    have e (c : ℝ) : (2 : ℝ) ^ (3 / 4 + c / 2) = 2 ^ (1 / 2 : ℝ) * 2 ^ (c / 2 + 1 / 4) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [e, e, mul_assoc, mul_assoc] at h1
    have h2 := lt_of_mul_lt_mul_left h1 (by positivity)
    have hG := Real.Gamma_pos_of_pos (show 0 < 3 / 4 + a / 2 by linarith)
    rw [(pcf_zero_real a).1, (pcf_zero_real b).1]
    exact div_lt_div_of_pos_left (Real.sqrt_pos.2 Real.pi_pos) (by positivity) h2
  have h1 := (pcfUr_ratio_strictAnti ha' hab).antitone hx
  have p0 := pcfUr_pos ha' 0
  have px := pcfUr_pos ha' x
  exact (div_lt_one px).1 (h1.trans_lt ((div_lt_one p0).2 h0))

/-- **Figure 12.3.2**: `V(a, x) > 0`, `x > 0`, `a > −½`. -/
theorem pcfVr_pos {a : ℝ} (ha : -1 / 2 < a) {x : ℝ} (hx : 0 < x) : 0 < pcfVr a x := by
  have hm : StrictMono fun x => pcfVr a x / pcfUr a x := strictMono_of_deriv_pos fun y => by
    have hU := pcfUr_pos ha y
    rw [(hasDerivAt_pcf_quot hU.ne').deriv]
    have : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h0 : 0 ≤ pcfVr a 0 / pcfUr a 0 := by
    have hG := Real.Gamma_pos_of_pos (show 0 < 1 / 4 + a / 2 by linarith)
    have hU := pcfUr_pos ha 0
    refine div_nonneg ?_ hU.le
    rw [(pcf_zero_real a).2.1]; have := Real.pi_pos; positivity
  have h1 := h0.trans_lt (hm hx)
  exact (div_pos_iff_of_pos_right (pcfUr_pos ha x)).1 h1

/-- **Figure 12.3.2**: `V(a, ·)` is strictly increasing on `[0, ∞)`, `a ≥ 0`. -/
theorem pcfVr_strictMonoOn {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn (pcfVr a) (Ici 0) := by
  have ha' : -1 / 2 < a := by linarith
  have h1 : StrictMonoOn (pcfVDr a) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y _ => (hasDerivAt_pcf_real a y).2.2.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy0 : (0 : ℝ) < y := hy
    rw [(hasDerivAt_pcf_real a y).2.2.deriv]; exact mul_pos (by positivity) (pcfVr_pos ha' hy0)
  have h0 : 0 ≤ pcfVDr a 0 := by
    have hG := Real.Gamma_pos_of_pos (show 0 < 3 / 4 + a / 2 by linarith)
    rw [(pcf_zero_real a).2.2]; have := Real.pi_pos; positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y _ => (hasDerivAt_pcf_real a y).2.1.continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_pcf_real a y).2.1.deriv]
  exact h0.trans_lt (h1 self_mem_Ici (le_of_lt hy) hy)

/-- **Figure 12.3.2**, `a = 1, 2, …`: `V(n, x) = (Γ(n + ½)/π)U(n, −x)`, positive and strictly increasing on `ℝ` (also for `n = 0`). -/
theorem pcfVr_nat (n : ℕ) : (∀ x, pcfVr n x = Real.Gamma (n + 1 / 2) / π * pcfUr n (-x)) ∧ (∀ x, 0 < pcfVr n x) ∧ StrictMono (pcfVr n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < n + 1 / 2 by linarith)
  have hπ := Real.pi_pos
  have h (x : ℝ) : pcfVr n x = Real.Gamma (n + 1 / 2) / π * pcfUr n (-x) := by
    have h1 := (pcf_reflection_real n x).1
    rw [mul_comm π, Real.sin_nat_mul_pi, neg_zero, zero_mul, zero_add, add_comm (1 / 2 : ℝ)] at h1
    rw [h1]; field_simp
  refine ⟨h, fun x => by rw [h]; have := pcfUr_pos (show -1 / 2 < (n : ℝ) by linarith) (-x); positivity, fun x y hxy => ?_⟩
  rw [h, h]
  exact mul_lt_mul_of_pos_left (pcfUr_strictAnti hn (neg_lt_neg hxy)) (by positivity)

/-! ### `a = −½` and `a = −7/2` -/

/-- **Figure 12.3.3**, `a = −½`: `U(−½, z) = e^{−¼z²}`. -/
theorem pcfU_neg_half (z : ℂ) : pcfU (-(1 / 2)) z = cexp (-(1 / 4 * z ^ 2)) := by
  have h : IsPCFOn univ (-(1 / 2)) (fun z : ℂ => cexp (-(1 / 4 * z ^ 2))) (fun z => -(z / 2) * cexp (-(1 / 4 * z ^ 2))) := fun z _ =>
    ⟨hasDerivAt_exp_quarter z, ((((hasDerivAt_id z).div_const 2).neg).mul (hasDerivAt_exp_quarter z)).congr_deriv (by simp only [id, Pi.neg_apply]; ring)⟩
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values (-(1 / 2))
  refine (isPCFOn_pcfU _).ext h ?_ ?_ z
  · have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [u0, pcfU0, show (-(1 / 2) : ℂ) / 2 + 1 / 4 = 0 by norm_num, show (3 / 4 : ℂ) + -(1 / 2) / 2 = 1 / 2 by norm_num, cpow_zero, one_mul, Complex.Gamma_one_half_eq,
      show ((π : ℂ)) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) by rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl, div_self hs]
    simp
  · rw [u1, pcfU1, show (1 / 4 : ℂ) + -(1 / 2) / 2 = 0 by norm_num, Complex.Gamma_zero]; simp

/-- **Figures 12.3.3, 12.3.10**: `U(−7/2, z) = (z³ − 3z)e^{−¼z²}`; its zeros are `0`, `√3`, `−√3`, all real. -/
theorem pcfU_neg_seven_half (z : ℂ) : pcfU (-(7 / 2)) z = (z ^ 3 - 3 * z) * cexp (-(1 / 4 * z ^ 2)) ∧
    (pcfU (-(7 / 2)) z = 0 ↔ z = 0 ∨ z = (√3 : ℝ) ∨ z = -((√3 : ℝ) : ℂ)) := by
  have step {b : ℂ} {p : ℂ → ℂ} {p' : ℂ → ℂ} (hp : ∀ z, HasDerivAt p (p' z) z) (h : ∀ z, pcfU b z = p z * cexp (-(1 / 4 * z ^ 2))) (z : ℂ) :
      pcfU (b - 1) z = (z * p z - p' z) * cexp (-(1 / 4 * z ^ 2)) := by
    have h1 : HasDerivAt (pcfU b) (pcfUD b z) z := (isPCFOn_pcfU b z (mem_univ z)).1
    have h2 := ((hp z).mul (hasDerivAt_exp_quarter z)).congr_of_eventuallyEq (Eventually.of_forall h)
    rw [pcfU_lower, h1.unique h2, h]; ring
  have s1 : ∀ z, pcfU (-(3 / 2)) z = z * cexp (-(1 / 4 * z ^ 2)) := fun z => by
    have := step (p := fun _ => 1) (p' := fun _ => 0) (fun z => hasDerivAt_const z 1) (fun z => by rw [pcfU_neg_half, one_mul]) z
    rw [show (-(1 / 2) : ℂ) - 1 = -(3 / 2) by norm_num] at this; rw [this]; ring
  have s2 : ∀ z, pcfU (-(5 / 2)) z = (z ^ 2 - 1) * cexp (-(1 / 4 * z ^ 2)) := fun z => by
    have := step (p := fun z => z) (p' := fun _ => 1) (fun z => hasDerivAt_id z) s1 z
    rw [show (-(3 / 2) : ℂ) - 1 = -(5 / 2) by norm_num] at this; rw [this]; ring
  have s3 : pcfU (-(7 / 2)) z = (z ^ 3 - 3 * z) * cexp (-(1 / 4 * z ^ 2)) := by
    have := step (p := fun z => z ^ 2 - 1) (p' := fun z => 2 * z) (fun z => ((hasDerivAt_pow 2 z).sub_const 1).congr_deriv (by push_cast; ring)) s2 z
    rw [show (-(5 / 2) : ℂ) - 1 = -(7 / 2) by norm_num] at this; rw [this]; ring
  refine ⟨s3, ?_⟩
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [s3, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), show z ^ 3 - 3 * z = z * ((z - (√3 : ℝ)) * (z + (√3 : ℝ))) by linear_combination z * h3, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Figure 12.3.4**, `a = −½`: `V(−½, ·)` is odd and strictly increasing on `ℝ`. -/
theorem pcfVr_neg_half : (∀ x, pcfVr (-(1 / 2)) (-x) = -pcfVr (-(1 / 2)) x) ∧ StrictMono (pcfVr (-(1 / 2))) := by
  have hodd (x : ℝ) : pcfVr (-(1 / 2)) (-x) = -pcfVr (-(1 / 2)) x := by
    have h := (pcf_reflection_real (-(1 / 2)) x).2
    rw [show π * -(1 / 2) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, zero_div, zero_mul, zero_add, neg_one_mul] at h
    exact h
  have hU (x : ℝ) : pcfUr (-(1 / 2)) x = Real.exp (-(1 / 4 * x ^ 2)) := by
    have h := pcfU_neg_half x
    rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, (pcf_ofReal _ x).1, show cexp (-(1 / 4 * (x : ℂ) ^ 2)) = Real.exp (-(1 / 4 * x ^ 2)) by push_cast; rfl] at h
    exact_mod_cast h
  have hU' (x : ℝ) : pcfUDr (-(1 / 2)) x = -(x / 2) * Real.exp (-(1 / 4 * x ^ 2)) := by rw [(pcfUDr_eq _ x).2, hU]; ring
  set c := √(2 / π)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hV0 : pcfVr (-(1 / 2)) 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  -- `V(x)e^{¼x²} ≤ (2c/x)(e^{½x²} − 1)`, `x > 0`
  have hpos (x : ℝ) (hx : 0 < x) : 0 < pcfVDr (-(1 / 2)) x := by
    set m : ℝ → ℝ := fun s => c * (2 / x) * Real.exp (x / 2 * s) - pcfVr (-(1 / 2)) s / pcfUr (-(1 / 2)) s with hm
    have hd (s : ℝ) : HasDerivAt m (c * Real.exp (x / 2 * s) - c / pcfUr (-(1 / 2)) s ^ 2) s := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (x / 2 * s)) (x / 2 * Real.exp (x / 2 * s)) s := by
        have h2 : HasDerivAt (fun s : ℝ => x / 2 * s) (x / 2) s := ((hasDerivAt_id s).const_mul (x / 2)).congr_deriv (mul_one _)
        exact h2.exp.congr_deriv (mul_comm _ _)
      exact ((h1.const_mul (c * (2 / x))).sub (hasDerivAt_pcf_quot (by rw [hU]; exact (Real.exp_pos _).ne'))).congr_deriv (by
        rw [show √(2 / π) = c from rfl]; congr 1; field_simp)
    have hmono : MonotoneOn m (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      rw [interior_Icc] at hs
      have e2 : c / Real.exp (-(1 / 4 * s ^ 2)) ^ 2 = c * Real.exp (1 / 2 * s ^ 2) := by
        rw [div_eq_iff (by positivity), mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, show 1 / 2 * s ^ 2 + (-(1 / 4 * s ^ 2) + -(1 / 4 * s ^ 2)) = 0 by ring,
          Real.exp_zero, mul_one]
      rw [(hd s).deriv, hU, e2, ← mul_sub]
      refine mul_nonneg hc.le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
      nlinarith [hs.1, hs.2]
    have h1 := hmono (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx.le
    simp only [hm, mul_zero, Real.exp_zero, mul_one, hV0, zero_div, sub_zero] at h1
    have hW := pcf_wronskian_real (-(1 / 2)) x
    have hE := Real.exp_pos (-(1 / 4 * x ^ 2))
    have e1 : Real.exp (x / 2 * x) * (Real.exp (-(1 / 4 * x ^ 2)) * Real.exp (-(1 / 4 * x ^ 2))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show x / 2 * x + (-(1 / 4 * x ^ 2) + -(1 / 4 * x ^ 2)) = 0 by ring, Real.exp_zero]
    rw [hU, hU'] at hW
    rw [hU] at h1
    set E := Real.exp (-(1 / 4 * x ^ 2))
    set V := pcfVr (-(1 / 2)) x
    have h2 : V / E ≤ c * (2 / x) * (Real.exp (x / 2 * x) - 1) := by linarith
    have h3 : x / 2 * E * V < c := by
      have h4 : V = V / E * E := by field_simp
      calc x / 2 * E * V = x / 2 * (E * E) * (V / E) := by nth_rw 1 [h4]; ring
        _ ≤ x / 2 * (E * E) * (c * (2 / x) * (Real.exp (x / 2 * x) - 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c * (Real.exp (x / 2 * x) * (E * E)) - c * (E * E) := by field_simp
        _ < c := by rw [e1]; have : 0 < c * (E * E) := by positivity
                    linarith
    refine pos_of_mul_pos_right (a := E) ?_ hE.le
    linarith
  refine ⟨hodd, ?_⟩
  have hmon : StrictMonoOn (pcfVr (-(1 / 2))) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (fun y _ => (hasDerivAt_pcf_real _ y).2.1.continuousAt.continuousWithinAt) fun y hy => by
      rw [interior_Ici] at hy
      rw [(hasDerivAt_pcf_real _ y).2.1.deriv]; exact hpos y hy
  exact strictMono_of_odd_strictMonoOn_nonneg hodd hmon

end Azurite.DLMF
