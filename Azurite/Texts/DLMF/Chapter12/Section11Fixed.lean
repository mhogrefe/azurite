/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11ZeroEq
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# DLMF §12.11(ii): solution of the zero equation and the expansion 12.11.1

`T = Φ_c(T)`, `Φ_c(T) = c − iaλ(T) − ih(T)`, is a contraction (constant `½`) on `ℜT ≥ R` (`exists_pczΦ_lip`); it has exactly one solution there for `c = τ_s`, `s` large (`exists_pcz_fixed`).
`pcz_expansion` turns it into 12.11.1 with an error `O(λ³τ^{−3})`.
-/

open Complex Filter Topology Set
open scoped Real NNReal

namespace Azurite.DLMF

noncomputable def pczPhi (a : ℝ) (c T : ℂ) : ℂ := c - I * a * pczLam T - I * pczH a T

theorem exists_pczPhi_lip (a : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ c T T' : ℂ, R ≤ T.re → R ≤ T'.re → ‖pczPhi a c T - pczPhi a c T'‖ ≤ 1 / 2 * ‖T - T'‖ := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_pczH_deriv a
  refine ⟨R + 4 * C + 4 * |a|, by have := abs_nonneg a; linarith, fun c T T' h1 h2 => ?_⟩
  have ha := abs_nonneg a
  have hd (z : ℂ) (hz : z ∈ {z : ℂ | R + 4 * C + 4 * |a| ≤ z.re}) : HasDerivAt (pczPhi a c) (-(I * a * z⁻¹) - I * deriv (pczH a) z) z := by
    have hz' : R + 4 * C + 4 * |a| ≤ z.re := hz
    have hs : z ∈ slitPlane := Or.inl (by linarith)
    refine ((((hasDerivAt_log hs).sub_const (π / 2 * I)).const_mul (I * a)).const_sub c |>.sub ((h z (by linarith)).1.hasDerivAt.const_mul I)).congr_deriv ?_
    ring
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {z : ℂ | R + 4 * C + 4 * |a| ≤ z.re}) (fun z hz => (hd z hz).hasDerivWithinAt) (fun z hz => ?_)
    (convex_halfSpace_re_ge _) h2 h1
  have hz' : R + 4 * C + 4 * |a| ≤ z.re := hz
  have hz0 : 0 < z.re := by linarith
  have hzn : z.re ≤ ‖z‖ := re_le_norm z
  have b1 : ‖-(I * a * z⁻¹)‖ ≤ 1 / 4 := by
    rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have b2 : ‖I * deriv (pczH a) z‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_I, one_mul]
    refine (h z (by linarith)).2.trans ?_
    rw [div_le_iff₀ hz0]; linarith
  exact (norm_sub_le _ _).trans (by linarith)

/-- `‖λ(T)‖ ≤ ln‖T‖ + π` for `‖T‖ ≥ 1`. -/
theorem norm_pczLam_le {T : ℂ} (hT : 1 ≤ ‖T‖) : ‖pczLam T‖ ≤ Real.log ‖T‖ + 2 * π := by
  have hπ := Real.pi_pos
  have h1 : ‖log T‖ ≤ Real.log ‖T‖ + π := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg hT)]
    exact add_le_add_right (abs_arg_le_pi T) _
  have h2 : ‖(π / 2 * I : ℂ)‖ ≤ π := by
    rw [show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  rw [pczLam]; exact (norm_sub_le _ _).trans (by linarith)

/-- Existence of the solution near `c`, for `ℜc` large and `|ℑc|` bounded. -/
theorem exists_pcz_fixed (a M : ℝ) {R : ℝ} (hR : 1 ≤ R) (hlip : ∀ c T T' : ℂ, R ≤ T.re → R ≤ T'.re → ‖pczPhi a c T - pczPhi a c T'‖ ≤ 1 / 2 * ‖T - T'‖) :
    ∃ X : ℝ, ∀ c : ℂ, X ≤ c.re → |c.im| ≤ M → ∃ T : ℂ, R ≤ T.re ∧ T = pczPhi a c T ∧ ‖T - c‖ ≤ ‖c‖ / 4 := by
  obtain ⟨C, R₁, hC, hR₁, h⟩ := exists_pczH_bound a
  have hπ := Real.pi_pos
  -- `|a|(ln(3x) + 2π) + C ≤ x/4` for large `x`
  have hlog : ∀ᶠ x : ℝ in atTop, |a| * (Real.log (3 * x) + 2 * π) + C ≤ x / 4 := by
    have h1 : Tendsto (fun x : ℝ => (|a| * (Real.log 3 + Real.log x + 2 * π) + C) / x) atTop (𝓝 0) := by
      have l1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have l2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have := (l1.const_mul |a|).add (l2.const_mul (|a| * (Real.log 3 + 2 * π) + C))
      rw [mul_zero, mul_zero, add_zero] at this
      exact this.congr fun x => by ring
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), eventually_gt_atTop 0] with x hx hx0
    rw [Real.log_mul (by norm_num) hx0.ne']
    rw [div_lt_iff₀ hx0] at hx; linarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 hlog
  refine ⟨max X (4 * R + 4 * R₁ + |M|), fun c hc hcM => ?_⟩
  have hc1 : X ≤ c.re := (le_max_left _ _).trans hc
  have hc2 : 4 * R + 4 * R₁ + |M| ≤ c.re := (le_max_right _ _).trans hc
  have hM := abs_nonneg M
  have hx0 : 0 < c.re := by linarith
  have hcn : ‖c‖ ≤ 2 * c.re := by
    refine (norm_le_abs_re_add_abs_im c).trans ?_
    rw [abs_of_pos hx0]; have := le_abs_self M; linarith
  have hball (T : ℂ) (hT : T ∈ Metric.closedBall c (c.re / 4)) : R ≤ T.re ∧ R₁ ≤ ‖T‖ ∧ ‖T‖ ≤ 3 * c.re := by
    have h1 : ‖T - c‖ ≤ c.re / 4 := by simpa [dist_eq_norm] using hT
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
    rw [sub_re] at h2
    have h3 := re_le_norm T
    have h4 := norm_le_norm_add_norm_sub' T c
    exact ⟨by linarith, by linarith, by linarith⟩
  have hmaps : MapsTo (pczPhi a c) (Metric.closedBall c (c.re / 4)) (Metric.closedBall c (c.re / 4)) := fun T hT => by
    obtain ⟨h1, h2, h3⟩ := hball T hT
    have hT1 : 1 ≤ ‖T‖ := by linarith
    rw [Metric.mem_closedBall, dist_eq_norm, show pczPhi a c T - c = -(I * a * pczLam T) - I * pczH a T by rw [pczPhi]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_I, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have k1 := (h T (by linarith) h2).2.2.2.2
    have k2 : C / ‖T‖ ≤ C := div_le_self hC hT1
    have k3 := norm_pczLam_le hT1
    have k4 : Real.log ‖T‖ ≤ Real.log (3 * c.re) := Real.log_le_log (by linarith) h3
    have k5 := hX c.re hc1
    have k6 : |a| * ‖pczLam T‖ ≤ |a| * (Real.log (3 * c.re) + 2 * π) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
    linarith
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (pczPhi a c) _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun T T' => ?_⟩
    have := hlip c T T' (hball T T.2).1 (hball T' T'.2).1
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨T, hT, hfix, -⟩ := hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps (x := c) (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  refine ⟨T, (hball T hT).1, hfix.symm, ?_⟩
  have h1 : ‖T - c‖ ≤ c.re / 4 := by simpa [dist_eq_norm] using hT
  exact h1.trans (div_le_div_of_nonneg_right (re_le_norm c) (by norm_num))

/-- `(1 + u)^{½} = 1 + u/2 − u²/8 + O(u³)`. -/
theorem norm_sqrt_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : ‖(1 + u) ^ (1 / 2 : ℂ) - (1 + u / 2 - u ^ 2 / 8)‖ ≤ ‖u‖ ^ 3 := by
  set q := (1 + u) ^ (1 / 2 : ℂ) with hq
  set p := 1 + u / 2 - u ^ 2 / 8 with hp
  have h1 : (1 + u) ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (by linarith))
  have hq2 : q ^ 2 = 1 + u := by rw [hq, ← cpow_nat_mul]; norm_num
  have hqr : 0 ≤ q.re := by
    rw [hq, cpow_def_of_ne_zero h1, exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have : (log (1 + u) * (1 / 2)).im = arg (1 + u) / 2 := by
      rw [show (log (1 + u) * (1 / 2) : ℂ) = ((1 / 2 : ℝ) : ℂ) * log (1 + u) by push_cast; ring, im_ofReal_mul, log_im]; ring
    rw [this]; have := abs_le.1 (abs_arg_le_pi (1 + u)); constructor <;> linarith
  have hpr : 1 / 2 ≤ p.re := by
    have e : ‖u / 2 - u ^ 2 / 8‖ ≤ 1 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, norm_pow, RCLike.norm_ofNat, RCLike.norm_ofNat]; nlinarith [norm_nonneg u]
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans e)).1
    have : p.re = 1 + (u / 2 - u ^ 2 / 8).re := by rw [hp, add_sub_assoc, add_re, one_re]
    rw [this]; linarith
  have hsum : 1 / 2 ≤ ‖q + p‖ := by have := re_le_norm (q + p); rw [add_re] at this; linarith
  have hne : q + p ≠ 0 := fun h => by rw [h, norm_zero] at hsum; linarith
  have e : q - p = u ^ 3 * (1 / 8 - u / 64) / (q + p) := by
    rw [eq_div_iff hne]; linear_combination hq2 - (1 + u / 2 - u ^ 2 / 8 + p) * hp
  rw [e, norm_div, norm_mul, norm_pow, div_le_iff₀ (by linarith)]
  have h3 : ‖(1 / 8 - u / 64 : ℂ)‖ ≤ 1 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat, norm_one]; linarith
  exact mul_le_mul_of_nonneg_left (h3.trans hsum) (by positivity)

/-- `z` and the printed series: `T` solves the zero equation with `c = τ`. -/
theorem pcz_expansion (a : ℝ) : ∃ K R : ℝ, ∀ τ T : ℂ, R ≤ ‖τ‖ → 0 < τ.re → 0 < T.re → 1 ≤ ‖pczLam τ‖ → ‖T - τ‖ ≤ ‖τ‖ / 4 → T = pczPhi a τ T →
    ‖cexp (pczW T) / (cexp (3 * π / 4 * I) * (2 * τ) ^ (1 / 2 : ℂ)) -
      (1 - I * a * pczLam τ / (2 * τ) + (2 * a ^ 2 * pczLam τ ^ 2 - 8 * a ^ 2 * pczLam τ + 4 * a ^ 2 + 3) / (16 * τ ^ 2))‖ ≤ K * (‖pczLam τ‖ / ‖τ‖) ^ 3 ∧ ‖T - τ + I * a * pczLam τ‖ ≤ K * (‖pczLam τ‖ / ‖τ‖) := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_pczH_bound a
  set A := |a| with hA
  have hA0 : 0 ≤ A := abs_nonneg a
  set K₀ := 2 * A + 2 * C with hK₀
  set K₁ := 2 * A * K₀ + 2 * C with hK₁
  set K₂ := A * K₁ + A * K₀ ^ 2 + 4 * C + 2 * K₀ * (4 * a ^ 2 + 3) with hK₂
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₀ ^ 3 + K₂ + K₁ * (K₀ + A) + K₁, 2 * R, fun τ T hτR hτ hT hl hd hfix => ?_⟩
  have hτ0 := ne_zero_of_re_pos_pcz hτ
  have hT0 := ne_zero_of_re_pos_pcz hT
  set ℓ := ‖pczLam τ‖ with hℓ
  set n := ‖τ‖ with hn
  have hn0 : 0 < n := by linarith
  have hTn : n / 2 ≤ ‖T‖ := by have := norm_le_norm_add_norm_sub T τ; linarith
  obtain ⟨-, -, -, hH1, hH2⟩ := h T hT (by linarith)
  set x := ℓ / n with hx
  have hx0 : 0 < x := by positivity
  have hnx : 1 / n ≤ x := by rw [hx]; exact div_le_div_of_nonneg_right hl hn0.le
  set u := (T - τ) / τ with hu
  have hun : ‖u‖ = ‖T - τ‖ / n := by rw [hu, norm_div]
  have hu4 : ‖u‖ ≤ 1 / 4 := by rw [hun, div_le_iff₀ hn0]; linarith
  have hTu : T = τ * (1 + u) := by rw [hu]; field_simp; ring
  have h1u : (1 + u) ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith)
  have h1u0 := slitPlane_ne_zero h1u
  have h1ur : 0 < (1 + u).re := by have := (abs_le.1 ((abs_re_le_norm u).trans hu4)).1; rw [add_re, one_re]; linarith
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hτ))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1ur))
  have hlogT : log T = log τ + log (1 + u) := by
    rw [hTu]; exact log_mul hτ0 h1u0 ⟨by linarith, by linarith⟩
  -- `log(1 + u)`
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hlu : ‖log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := (norm_log_one_add_sub_self_le (by linarith)).trans (by nlinarith [sq_nonneg ‖u‖])
  have hlu2 : ‖log (1 + u)‖ ≤ 2 * ‖u‖ := by
    have := norm_le_norm_add_norm_sub' (log (1 + u)) u
    nlinarith [norm_nonneg u]
  have hHb : ‖pczH a T‖ ≤ 2 * C / n := hH2.trans (by rw [div_le_div_iff₀ (by linarith) hn0]; nlinarith)
  have hdeq : T - τ = -(I * a * pczLam τ) - I * a * log (1 + u) - I * pczH a T := by
    nth_rw 1 [hfix]; rw [pczPhi, pczLam, pczLam, hlogT]; ring
  have nI (X : ℂ) : ‖I * a * X‖ = A * ‖X‖ := by rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have nI' (X : ℂ) : ‖I * X‖ = ‖X‖ := by rw [norm_mul, norm_I, one_mul]
  have hn1 : 1 ≤ n := by linarith
  have hd1 : ‖T - τ‖ ≤ K₀ * ℓ := by
    rw [hdeq]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (by rw [norm_neg, nI]) (nI _).le)) (nI' _).le).trans ?_)
    have h3 : 2 * C / n ≤ 2 * C := div_le_self (by positivity) hn1
    have h4 : A * ‖log (1 + u)‖ ≤ A * 1 := mul_le_mul_of_nonneg_left (by linarith) hA0
    have h5 : A + 2 * C ≤ (A + 2 * C) * ℓ := le_mul_of_one_le_right (by positivity) hl
    calc A * ℓ + A * ‖log (1 + u)‖ + ‖pczH a T‖ ≤ A * ℓ + (A + 2 * C) := by linarith
      _ ≤ K₀ * ℓ := by rw [hK₀]; linarith
  have hux : ‖u‖ ≤ K₀ * x := by rw [hun, hx, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hd1 hn0.le
  set e₁ := u + I * a * pczLam τ / τ with he₁
  have he1 : ‖T - τ + I * a * pczLam τ‖ ≤ K₁ * x := by
    rw [hdeq, show -(I * a * pczLam τ) - I * a * log (1 + u) - I * pczH a T + I * a * pczLam τ = -(I * a * log (1 + u)) - I * pczH a T by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, nI, nI']
    have h3 : A * ‖log (1 + u)‖ ≤ A * (2 * (K₀ * x)) := mul_le_mul_of_nonneg_left (hlu2.trans (by linarith)) hA0
    have h4 : 2 * C / n ≤ 2 * C * x := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hnx (by positivity)
    rw [hK₁]; exact (add_le_add h3 (hHb.trans h4)).trans_eq (by ring)
  have he1n : ‖e₁‖ ≤ K₁ * x / n := by
    have e : e₁ = (T - τ + I * a * pczLam τ) / τ := by rw [he₁, hu]; field_simp
    rw [e, norm_div]; exact div_le_div_of_nonneg_right he1 hn0.le
  have hdx {X : ℝ} (hX : 0 ≤ X) : X / n ≤ X * x := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hnx hX
  have he1x : ‖e₁‖ ≤ K₁ * x * x := he1n.trans (hdx (by positivity))
  -- second order
  set e₂ := u - (-(I * a * pczLam τ / τ) - a ^ 2 * pczLam τ / τ ^ 2 + (4 * a ^ 2 + 3) / (8 * τ ^ 2)) with he₂
  have he2 : ‖e₂‖ ≤ K₂ * x ^ 3 := by
    have e : e₂ = (-(I * a * (log (1 + u) - u)) - I * a * e₁ - I * (pczH a T - I * (4 * a ^ 2 + 3) / (8 * T)) - (4 * a ^ 2 + 3) / 8 * ((T - τ) / (T * τ))) / τ := by
      have h5 : u * τ = -(I * a * pczLam τ) - I * a * log (1 + u) - I * pczH a T := by rw [← hdeq, hu]; field_simp
      rw [he₂, eq_div_iff hτ0, sub_mul, h5, he₁]
      field_simp
      linear_combination (8 * pczLam τ * a ^ 2 * T - τ * (4 * a ^ 2 + 3)) * I_sq
    have n1 : ‖-(I * a * (log (1 + u) - u))‖ ≤ A * K₀ ^ 2 * x ^ 2 := by
      rw [norm_neg, nI, mul_assoc, ← mul_pow]; exact mul_le_mul_of_nonneg_left (hlu.trans (pow_le_pow_left₀ (norm_nonneg _) hux 2)) hA0
    have n2 : ‖I * a * e₁‖ ≤ A * K₁ * x ^ 2 := by rw [nI]; exact (mul_le_mul_of_nonneg_left he1x hA0).trans_eq (by ring)
    have hn2 : 1 / n ^ 2 ≤ x ^ 2 := by rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hnx 2
    have hTi : 1 / ‖T‖ ≤ 2 * (1 / n) := by rw [show 2 * (1 / n) = 1 / (n / 2) by field_simp]; exact one_div_le_one_div_of_le (by positivity) hTn
    have n3 : ‖I * (pczH a T - I * (4 * a ^ 2 + 3) / (8 * T))‖ ≤ 4 * C * x ^ 2 := by
      rw [nI']; refine hH1.trans ?_
      have : 1 / ‖T‖ ^ 2 ≤ 4 * (1 / n ^ 2) := by
        rw [← one_div_pow, ← one_div_pow]; exact (pow_le_pow_left₀ (by positivity) hTi 2).trans_eq (by ring)
      rw [div_eq_mul_one_div]; exact (mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left hn2 (by norm_num))) hC).trans_eq (by ring)
    have n4 : ‖(4 * a ^ 2 + 3 : ℂ) / 8 * ((T - τ) / (T * τ))‖ ≤ 2 * K₀ * (4 * a ^ 2 + 3) * x ^ 2 := by
      have e8 : ‖(4 * a ^ 2 + 3 : ℂ) / 8‖ ≤ 4 * a ^ 2 + 3 := by
        rw [show ((4 * a ^ 2 + 3 : ℂ) / 8) = (((4 * a ^ 2 + 3) / 8 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_le_self (by positivity) (by norm_num)
      have e9 : ‖(T - τ) / (T * τ)‖ ≤ 2 * K₀ * x ^ 2 := by
        rw [norm_div, norm_mul, div_eq_mul_one_div, one_div, mul_inv, ← one_div, ← one_div]
        calc ‖T - τ‖ * (1 / ‖T‖ * (1 / n)) ≤ K₀ * ℓ * (2 * (1 / n) * (1 / n)) := mul_le_mul hd1 (mul_le_mul_of_nonneg_right hTi (by positivity)) (by positivity) (by positivity)
          _ = 2 * K₀ * (x * (1 / n)) := by rw [hx]; ring
          _ ≤ 2 * K₀ * x ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnx hx0.le) (by positivity)
      rw [norm_mul]; exact (mul_le_mul e8 e9 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [e, norm_div]
    have n5 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2)) n3)) n4)
    refine (div_le_div_of_nonneg_right n5 hn0.le).trans ((hdx (by positivity)).trans_eq ?_)
    rw [hK₂]; ring
  -- the square root
  have hroot : cexp (pczW T) / (cexp (3 * π / 4 * I) * (2 * τ) ^ (1 / 2 : ℂ)) = (1 + u) ^ (1 / 2 : ℂ) := by
    have h2 (X : ℂ) (hX : X ≠ 0) : log (2 * X) = Real.log 2 + log X := by
      have := log_ofReal_mul (r := 2) two_pos hX
      push_cast at this ⊢; exact this
    rw [div_eq_iff (mul_ne_zero (exp_ne_zero _) fun h0 => mul_ne_zero two_ne_zero hτ0 ((cpow_eq_zero_iff _ _).1 h0).1), cpow_def_of_ne_zero h1u0, cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hτ0),
      ← Complex.exp_add, ← Complex.exp_add, pczW, h2 T hT0, h2 τ hτ0, hlogT]
    congr 1; ring
  have hKs : K₁ ≤ K₀ ^ 3 + K₂ + K₁ * (K₀ + A) + K₁ := by
    have : 0 ≤ K₀ ^ 3 := by positivity
    have : 0 ≤ K₁ * (K₀ + A) := by positivity
    linarith
  refine ⟨?_, he1.trans (mul_le_mul_of_nonneg_right hKs hx0.le)⟩
  rw [hroot]
  have e : (1 + u) ^ (1 / 2 : ℂ) - (1 - I * a * pczLam τ / (2 * τ) + (2 * a ^ 2 * pczLam τ ^ 2 - 8 * a ^ 2 * pczLam τ + 4 * a ^ 2 + 3) / (16 * τ ^ 2)) =
      ((1 + u) ^ (1 / 2 : ℂ) - (1 + u / 2 - u ^ 2 / 8)) + e₂ / 2 - e₁ * (u - I * a * pczLam τ / τ) / 8 := by
    rw [he₂, he₁]; field_simp; linear_combination (-32 * pczLam τ ^ 2 * a ^ 2) * I_sq
  have m1 : ‖e₁ * (u - I * a * pczLam τ / τ)‖ ≤ K₁ * (K₀ + A) * x ^ 3 := by
    have : ‖u - I * a * pczLam τ / τ‖ ≤ (K₀ + A) * x := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div (I * a * pczLam τ), nI, mul_div_assoc]; linarith
    rw [norm_mul]; exact (mul_le_mul he1x this (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have m2 : ‖(1 + u) ^ (1 / 2 : ℂ) - (1 + u / 2 - u ^ 2 / 8)‖ ≤ K₀ ^ 3 * x ^ 3 := (norm_sqrt_one_add_sub_le hu4).trans ((pow_le_pow_left₀ (norm_nonneg _) hux 3).trans_eq (by ring))
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add m2 le_rfl)) le_rfl).trans ?_)
  rw [norm_div, norm_div, RCLike.norm_ofNat, RCLike.norm_ofNat]
  have m3 : 0 ≤ K₁ * x ^ 3 := by positivity
  have m4 : 0 ≤ K₂ * x ^ 3 := by positivity
  have m5 : 0 ≤ K₁ * (K₀ + A) * x ^ 3 := by positivity
  have m6 : (K₀ ^ 3 + K₂ + K₁ * (K₀ + A) + K₁) * x ^ 3 = K₀ ^ 3 * x ^ 3 + K₂ * x ^ 3 + K₁ * (K₀ + A) * x ^ 3 + K₁ * x ^ 3 := by ring
  rw [m6]; linarith

end Azurite.DLMF
