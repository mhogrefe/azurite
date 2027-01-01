/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Complex
public import Azurite.Texts.DLMF.Chapter12.Section7
public import Azurite.Texts.DLMF.Chapter7.Section13Asymp

@[expose] public section

/-!
# DLMF §12.11(ii): the ray `ph z = ¾π`, the erratum in 12.11.2, and the case `a = ½`

* `dlmf_12_11_ii_ray`: large zeros in the upper half-plane are close to the ray `ph z = ¾π`.
* `dlmf_12_11_2_erratum`: with the printed `τ_s = (2s + ½ − a)π + i ln(π^{−½}2^{−a−½}Γ(½ + a))` 12.11.1 is false for `a = 0`.
* `dlmf_12_11_ii_half`: for `a = ½` (zeros of `erfc(z/√2)`) `z_{½,s}` is the `s`th zero, by modulus, in the upper half-plane. DLMF gives this as a numerical observation.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- "a string of complex zeros that approaches the ray `ph z = ¾π`". -/
theorem dlmf_12_11_ii_ray {a : ℝ} (ha : -1 / 2 < a) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ z.im → pcfU a z = 0 → |arg z - 3 * π / 4| < ε := by
  have hπ := Real.pi_pos
  obtain ⟨T, s₀, -, h2, h3⟩ := exists_pcz_seq ha
  obtain ⟨t1, t2, t3⟩ := tendsto_pczτ a
  -- `T_s/τ_s → 1`
  have hq : Tendsto (fun s => T s / pczτ a s) atTop (𝓝 1) := by
    have e1 : Tendsto (fun s => (T s - pczτ a s + I * a * pczLam (pczτ a s)) / pczτ a s) atTop (𝓝 0) := by
      have := h2.mul (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 t1))
      rw [mul_zero] at this
      exact this.congr fun s => (div_eq_mul_inv _ _).symm
    have e2 : Tendsto (fun s => I * a * pczLam (pczτ a s) / pczτ a s) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun s => |a| * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖)) (fun s => ?_) (by simpa using t3.const_mul |a|)
      rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
    have e3 := (e1.sub e2).const_add 1
    rw [sub_zero, add_zero] at e3
    refine e3.congr' ?_
    filter_upwards [t2.eventually_gt_atTop 0] with s hs
    have := ne_zero_of_re_pos_pcz hs
    field_simp; ring
  have harg : Tendsto (fun s => arg (2 * T s)) atTop (𝓝 0) := by
    have c1 : ContinuousAt arg 1 := continuousAt_arg (by simp)
    have e1 := c1.tendsto.comp hq
    rw [arg_one] at e1
    have e2 := (tendsto_arg_pczτ a).add e1
    rw [add_zero] at e2
    refine e2.congr' ?_
    have hπ4 : (0 : ℝ) < π / 4 := by positivity
    filter_upwards [t2.eventually_gt_atTop 0, (tendsto_arg_pczτ a).eventually (Metric.ball_mem_nhds 0 hπ4), e1.eventually (Metric.ball_mem_nhds 0 hπ4), hq.eventually (eventually_ne_nhds one_ne_zero)] with s h1 h4 h5 h6
    simp only [Real.dist_eq, sub_zero, Function.comp_apply] at h4 h5
    have h0 := ne_zero_of_re_pos_pcz h1
    have e : (2 * T s : ℂ) = ((2 : ℝ) : ℂ) * (pczτ a s * (T s / pczτ a s)) := by push_cast; field_simp
    rw [e, arg_ofReal_mul two_pos]
    obtain ⟨a1, a2⟩ := abs_lt.1 h4
    obtain ⟨a3, a4⟩ := abs_lt.1 h5
    exact (arg_mul h0 h6 ⟨by linarith, by linarith⟩).symm
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (harg.eventually (Metric.ball_mem_nhds 0 (lt_min hε (by positivity : (0 : ℝ) < π / 4))))
  obtain ⟨R, hR⟩ := h3 s₁
  refine ⟨R, fun z hz him h0 => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hR z hz him h0
  have h4 := hs₁ s hs
  rw [Real.dist_eq, sub_zero] at h4
  have h5 := h4.trans_le (min_le_left _ _)
  obtain ⟨h6, h7⟩ := abs_lt.1 (h4.trans_le (min_le_right _ _))
  have e1 : (pczW (T s)).im = 3 * π / 4 + 1 / 2 * arg (2 * T s) := by
    rw [pczW, show (3 * π / 4 * I + 1 / 2 * log (2 * T s) : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * log (2 * T s) by push_cast; ring, add_im, im_ofReal_mul, im_ofReal_mul, log_im, I_im, mul_one]
  have e2 : arg (cexp (pczW (T s))) = (pczW (T s)).im := by
    have := congrArg im (log_exp (x := pczW (T s)) (by rw [e1]; linarith) (by rw [e1]; linarith))
    rwa [log_im] at this
  rw [e2, e1, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_nonneg (arg (2 * T s))]

/-- **Erratum for DLMF 12.11.2**: with the printed `τ_s = (2s + ½ − a)π + i ln(π^{−½}2^{−a−½}Γ(½ + a))`, 12.11.1 does not hold for `a = 0`. -/
theorem dlmf_12_11_2_erratum : ¬∃ (z : ℕ → ℂ) (s₀ : ℕ) (K : ℝ), ∀ s, s₀ ≤ s → pcfU (0 : ℝ) (z s) = 0 ∧
    let τ : ℂ := (2 * s + 1 / 2 - (0 : ℝ)) * π + pczL 0 * I
    ∃ ρ : ℂ, ‖ρ‖ ≤ K * (‖pczLam τ‖ / ‖τ‖) ^ 3 ∧ z s = cexp (3 * π / 4 * I) * (2 * τ) ^ (1 / 2 : ℂ) *
      (1 - I * (0 : ℝ) * pczLam τ / (2 * τ) + (2 * (0 : ℝ) ^ 2 * pczLam τ ^ 2 - 8 * (0 : ℝ) ^ 2 * pczLam τ + 4 * (0 : ℝ) ^ 2 + 3) / (16 * τ ^ 2) + ρ) := by
  rintro ⟨z, s₀, K, h⟩
  have hπ := Real.pi_pos
  obtain ⟨T, s₁, h1, h2, h3⟩ := exists_pcz_seq (a := 0) (by norm_num)
  set τ : ℕ → ℂ := fun s => (2 * s + 1 / 2 - (0 : ℝ)) * π + pczL 0 * I with hτ
  have hτre (s : ℕ) : (τ s).re = (2 * s + 1 / 2) * π ∧ (τ s).im = pczL 0 := by
    have e : τ s = (((2 * s + 1 / 2) * π : ℝ) : ℂ) + (pczL 0 : ℂ) * I := by rw [hτ]; push_cast; ring
    rw [e]; simp
  have t1 : Tendsto (fun s => (τ s).re) atTop atTop := by
    have h2 : Tendsto (fun s : ℕ => 2 * (s : ℝ) + 1 / 2) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    exact (h2.atTop_mul_const hπ).congr fun s => (hτre s).1.symm
  have t2 : Tendsto (fun s => ‖τ s‖) atTop atTop := tendsto_atTop_mono (fun s => re_le_norm _) t1
  -- `e_s = 3/(16τ²) + ρ`, `τe → 0`
  choose! hz ρ hρ hzρ using h
  set e : ℕ → ℂ := fun s => 3 / (16 * τ s ^ 2) + ρ s with he
  have hτe : Tendsto (fun s => τ s * e s) atTop (𝓝 0) := by
    have l0 : Tendsto (fun x : ℝ => 3 / x + |K| * ((Real.log x + 2 * π) ^ 3 / x ^ 2)) atTop (𝓝 0) := by
      have l1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have l2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have l3 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
      have := (l2.const_mul 3).add (((l1.add (l2.const_mul (2 * π))).mul ((l3.add (l1.const_mul (4 * π))).add (l2.const_mul (4 * π ^ 2)))).const_mul |K|)
      simp only [mul_zero, add_zero] at this
      refine this.congr fun x => ?_
      ring
    refine squeeze_zero_norm' ?_ (l0.comp t2)
    filter_upwards [eventually_ge_atTop s₀, t2.eventually_ge_atTop 1] with s hs hs1
    have hn0 : 0 < ‖τ s‖ := by linarith
    rw [he, Function.comp_apply]
    simp only
    rw [norm_mul]
    have b1 : ‖3 / (16 * τ s ^ 2)‖ ≤ 3 / ‖τ s‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, RCLike.norm_ofNat, RCLike.norm_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ‖τ s‖])
    have b2 : ‖ρ s‖ ≤ |K| * ((Real.log ‖τ s‖ + 2 * π) / ‖τ s‖) ^ 3 := by
      refine (hρ s hs).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)))
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (norm_pczLam_le hs1) hn0.le) 3
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2)) hn0.le).trans_eq ?_
    field_simp
  -- `½iz² = τ(1 + e)²`
  have hzT (s : ℕ) (hs : s₀ ≤ s) (h0 : 0 < (τ s).re) : I / 2 * z s ^ 2 = τ s * (1 + e s) ^ 2 := by
    have hi : (1 - I * ((0 : ℝ) : ℂ) * pczLam (τ s) / (2 * τ s) + (2 * ((0 : ℝ) : ℂ) ^ 2 * pczLam (τ s) ^ 2 - 8 * ((0 : ℝ) : ℂ) ^ 2 * pczLam (τ s) + 4 * ((0 : ℝ) : ℂ) ^ 2 + 3) / (16 * τ s ^ 2) + ρ s) = 1 + e s := by
      simp only [he, ofReal_zero]; ring
    have hz2 : z s = cexp (3 * π / 4 * I) * (2 * τ s) ^ (1 / 2 : ℂ) * (1 + e s) := by rw [← hi]; exact hzρ s hs
    rw [hz2, mul_pow, mul_pow, ← exp_natCast_mul, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * (3 * π / 4 * I) = π * I + π / 2 * I by push_cast; ring, Complex.exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I,
      show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by push_cast; ring, cpow_one]
    linear_combination (-(τ s * (1 + e s) ^ 2)) * I_sq
  have hdiff : Tendsto (fun s => I / 2 * z s ^ 2 - τ s) atTop (𝓝 0) := by
    have he0 : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hτe)
      filter_upwards [t2.eventually_ge_atTop 1] with s hs
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) hs
    have := (hτe.const_mul 2).add (hτe.mul he0)
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop s₀, t1.eventually_gt_atTop 0] with s hs h0
    rw [hzT s hs h0]; ring
  -- `T_s` for `a = 0`
  have h2' : Tendsto (fun s => T s - pczτ 0 s) atTop (𝓝 0) := by simpa using h2
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (h2'.eventually (Metric.ball_mem_nhds 0 (one_pos)))
  obtain ⟨R, hR⟩ := h3 (s₁ + s₂ + 1)
  obtain ⟨s, k1, k2, k3⟩ := ((eventually_ge_atTop s₀).and ((hdiff.eventually (Metric.ball_mem_nhds 0 (one_pos))).and (t1.eventually_ge_atTop (|R| ^ 2 + 2)))).exists
  rw [dist_zero_right] at k2
  have k4 := (abs_lt.1 ((abs_re_le_norm _).trans_lt k2))
  rw [sub_re] at k4
  have k5 : |R| ^ 2 + 1 ≤ (I / 2 * z s ^ 2).re := by linarith [k4.1]
  have k6 : R ≤ ‖z s‖ := by
    have h5 := re_le_norm (I / 2 * z s ^ 2)
    rw [norm_mul, norm_div, norm_I, norm_pow, RCLike.norm_ofNat] at h5
    have h6 : |R| ^ 2 ≤ ‖z s‖ ^ 2 := by nlinarith [sq_nonneg ‖z s‖]
    exact (le_abs_self R).trans ((pow_le_pow_iff_left₀ (abs_nonneg R) (norm_nonneg _) two_ne_zero).1 h6)
  have hfinal (s' : ℕ) (hs' : s₁ + s₂ + 1 ≤ s') (h7 : I / 2 * z s ^ 2 = T s') : False := by
    have h8 := hs₂ s' (by omega)
    rw [dist_zero_right] at h8
    have h9 : ‖τ s - pczτ 0 s'‖ < 2 := by
      rw [show τ s - pczτ 0 s' = (T s' - pczτ 0 s') - (I / 2 * z s ^ 2 - τ s) by rw [h7]; ring]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h10 := (abs_re_le_norm _).trans_lt h9
    rw [sub_re, (hτre s).1, (pczτ_re_im 0 s').1, show (2 * (s : ℝ) + 1 / 2) * π - (2 * s' - 1 / 2 + 0) * π = ((2 * ((s : ℤ) - s') + 1 : ℤ) : ℝ) * π by push_cast; ring, abs_mul, abs_of_pos hπ] at h10
    have h11 : (1 : ℝ) ≤ |((2 * ((s : ℤ) - s') + 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by omega)
    nlinarith [Real.pi_gt_three]
  rcases le_total 0 (z s).im with h | h
  · obtain ⟨s', hs', e1⟩ := hR (z s) k6 h (hz s k1)
    refine hfinal s' hs' ?_
    rw [e1, (h1 s' (by omega)).2]; linear_combination (-(T s')) * I_sq
  · have hc : pcfU ((0 : ℝ) : ℂ) (conj (z s)) = 0 := by
      have := (pcf_conj ((0 : ℝ) : ℂ) (z s)).1
      rwa [conj_ofReal, hz s k1, map_zero] at this
    obtain ⟨s', hs', e1⟩ := hR (conj (z s)) (by rwa [norm_conj]) (by rw [conj_im]; linarith) hc
    have e2 : I / 2 * conj (z s) ^ 2 = T s' := by rw [e1, (h1 s' (by omega)).2]; linear_combination (-(T s')) * I_sq
    have e3 : (T s').re = -(I / 2 * z s ^ 2).re := by
      rw [← e2]
      have : I / 2 * conj (z s) ^ 2 = -conj (I / 2 * z s ^ 2) := by simp only [map_mul, map_div₀, conj_I, map_pow, map_ofNat]; ring
      rw [this, neg_re, conj_re]
    have h8 := hs₂ s' (by omega)
    rw [dist_zero_right] at h8
    have h9 := (abs_lt.1 ((abs_re_le_norm _).trans_lt h8)).1
    have hs1 : (1 : ℝ) ≤ (pczτ 0 s').re := by
      rw [(pczτ_re_im 0 s').1]
      have : (1 : ℝ) ≤ s' := by exact_mod_cast (by omega : 1 ≤ s')
      nlinarith [Real.pi_gt_three]
    rw [sub_re] at h9
    have hR2 := sq_nonneg |R|
    linarith

/-- `−2ℜZ ℑZ = 2λ² + o(1)` for the zeros 7.13.3 of `erfc`. -/
theorem tendsto_erfc_zero_prod {x y lam μ : ℕ → ℝ} {C : ℝ} (hl : Tendsto lam atTop atTop) (hμ : ∀ n, μ n = Real.log (2 * lam n * √(2 * π)))
    (h : ∀ᶠ n in atTop, |x n - (-lam n + μ n / (4 * lam n) - (1 - μ n + μ n ^ 2 / 2) / (16 * lam n ^ 3))| ≤ C * μ n ^ 3 / lam n ^ 5 ∧
      |y n - (lam n + μ n / (4 * lam n) + (1 - μ n + μ n ^ 2 / 2) / (16 * lam n ^ 3))| ≤ C * μ n ^ 3 / lam n ^ 5) :
    Tendsto (fun n => -2 * x n * y n - 2 * lam n ^ 2) atTop (𝓝 0) := by
  set c := 2 * √(2 * π) with hc
  have hc0 : 0 < c := by positivity
  have hi : Tendsto (fun n => (lam n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have hk (k : ℕ) : Tendsto (fun n => μ n ^ k / lam n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (𝓝 0) := (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
    have h2 := (h1.comp (hl.const_mul_atTop hc0)).const_mul c
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, hμ, show 2 * lam n * √(2 * π) = c * lam n by rw [hc]; ring]; field_simp
  set p : ℕ → ℝ := fun n => μ n / (4 * lam n) with hp
  set q : ℕ → ℝ := fun n => (1 - μ n + μ n ^ 2 / 2) / (16 * lam n ^ 3) with hq
  set e₁ : ℕ → ℝ := fun n => x n - (-lam n + p n - q n) with he₁
  set e₂ : ℕ → ℝ := fun n => y n - (lam n + p n + q n) with he₂
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have := (hk 1).const_mul (1 / 4); rw [mul_zero] at this
    exact this.congr fun n => by simp only [hp]; ring
  have hlq : Tendsto (fun n => lam n * q n) atTop (𝓝 0) := by
    have := ((((hk 0).sub (hk 1)).add ((hk 2).const_mul (1 / 2))).mul hi).const_mul (1 / 16)
    simp only [mul_zero, sub_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    simp only [hq]; field_simp
  have hE : Tendsto (fun n => lam n * (C * μ n ^ 3 / lam n ^ 5)) atTop (𝓝 0) := by
    have := (((hk 3).mul (hi.mul (hi.mul hi)))).const_mul C
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    field_simp
  have hle₁ : Tendsto (fun n => lam n * e₁ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [hl.eventually_gt_atTop 0, h] with n hn hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]; exact mul_le_mul_of_nonneg_left hh.1 hn.le
  have hle₂ : Tendsto (fun n => lam n * e₂ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [hl.eventually_gt_atTop 0, h] with n hn hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]; exact mul_le_mul_of_nonneg_left hh.2 hn.le
  have down {f : ℕ → ℝ} (hf : Tendsto (fun n => lam n * f n) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
    have := hf.mul hi; rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    field_simp
  have hq0 := down hlq
  have h10 := down hle₁
  have h20 := down hle₂
  have := ((((hlq.const_mul 4).add ((hle₂.sub hle₁).const_mul 2)).sub (((hp0.sub hq0).add h10).mul ((hp0.add hq0).add h20) |>.const_mul 2)))
  simp only [mul_zero, sub_zero, add_zero] at this
  refine this.congr fun n => ?_
  simp only [he₁, he₂]; ring

/-- **DLMF §12.11(ii)**, `a = ½`: the zeros of `U(½, z)` in the upper half-plane are the zeros of `erfc(z/√2)`; ordered by modulus, the `s`th zero is `z_{½,s}` of 12.11.1. -/
theorem dlmf_12_11_ii_half : (∀ z : ℂ, pcfU (1 / 2) z = 0 ↔ erfc (z / (√2 : ℝ)) = 0) ∧
    ∃ z : ℕ → ℂ, (∀ n, pcfU (1 / 2) (z n) = 0 ∧ 0 < (z n).im) ∧ (∀ w, pcfU (1 / 2) w = 0 → 0 < w.im → ∃! n, z n = w) ∧ Monotone (fun n => ‖z n‖) ∧
      ∃ (s₀ : ℕ) (K : ℝ), ∀ s, s₀ ≤ s → 1 ≤ s ∧ ∃ ρ : ℂ, ‖ρ‖ ≤ K * (‖pczLam (pczτ (1 / 2) s)‖ / ‖pczτ (1 / 2) s‖) ^ 3 ∧
        z (s - 1) = cexp (3 * π / 4 * I) * (2 * pczτ (1 / 2) s) ^ (1 / 2 : ℂ) *
          (1 - I * (1 / 2 : ℝ) * pczLam (pczτ (1 / 2) s) / (2 * pczτ (1 / 2) s) +
            (2 * (1 / 2 : ℝ) ^ 2 * pczLam (pczτ (1 / 2) s) ^ 2 - 8 * (1 / 2 : ℝ) ^ 2 * pczLam (pczτ (1 / 2) s) + 4 * (1 / 2 : ℝ) ^ 2 + 3) / (16 * pczτ (1 / 2) s ^ 2) + ρ) := by
  have hπ := Real.pi_pos
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := sqrt_two_ne_zero_c
  have hiff (z : ℂ) : pcfU (1 / 2) z = 0 ↔ erfc (z / (√2 : ℝ)) = 0 := by
    rw [(dlmf_12_7_5 z).1, (dlmf_12_7_5 z).2, mul_eq_zero, or_iff_right]
    exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (exp_ne_zero _)
  refine ⟨hiff, ?_⟩
  obtain ⟨Z, hZ1, hZ2, hZ3, C, n₀, hZ4⟩ := dlmf_7_13_3
  have him (w : ℂ) : (w / (√2 : ℝ)).im = w.im / √2 := div_ofReal_im w (√2)
  have hpos : (0 : ℝ) < √2 := by positivity
  refine ⟨fun n => (√2 : ℝ) * Z n, fun n => ⟨(hiff _).2 (by rw [mul_div_cancel_left₀ _ hs2]; exact (hZ1 n).1), by rw [im_ofReal_mul]; exact mul_pos hpos (hZ1 n).2⟩, fun w hw hwi => ?_, fun m n hmn => ?_, ?_⟩
  · obtain ⟨n, hn, hu⟩ := hZ2 (w / (√2 : ℝ)) ((hiff w).1 hw) (by rw [him]; positivity)
    refine ⟨n, by simp only [hn]; field_simp, fun m hm => hu m ?_⟩
    simp only at hm; rw [← hm, mul_div_cancel_left₀ _ hs2]
  · simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hZ3 hmn) (norm_nonneg _)
  obtain ⟨T, s₀, K, h1, h2⟩ := exists_pcz_string (a := 1 / 2) (by norm_num)
  have hhalf : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; rfl
  set lam : ℕ → ℝ := fun n => √((n + 1 - 1 / 8) * π) with hlam
  have hlarg (n : ℕ) : 0 ≤ ((n : ℝ) + 1 - 1 / 8) * π := by have : (0 : ℝ) ≤ n := n.cast_nonneg; exact mul_nonneg (by linarith) hπ.le
  have hl : Tendsto lam atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hπ ?_)
    exact (tendsto_atTop_add_const_right _ (1 - 1 / 8) tendsto_natCast_atTop_atTop).congr fun n => by ring
  have hprod := tendsto_erfc_zero_prod (x := fun n => (Z n).re) (y := fun n => (Z n).im) (C := C) hl (fun n => rfl) (eventually_atTop.2 ⟨n₀, fun n hn => hZ4 n hn⟩)
  -- `ℜT_s = 2sπ − ¼π + o(1)`
  have hTre : Tendsto (fun s => (T s).re - (2 * s * π - π / 4)) atTop (𝓝 0) := by
    have k1 : Tendsto (fun s => T s - pczτ (1 / 2) s + I * (1 / 2 : ℝ) * pczLam (pczτ (1 / 2) s)) atTop (𝓝 0) := by
      have h3 := (tendsto_pczτ (1 / 2)).2.2.const_mul K
      rw [mul_zero] at h3
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_ge_atTop s₀] with s hs using (h1 s hs).2.2.2.2.2.2
    have k2 := (continuous_re.tendsto _).comp k1
    have k3 := k2.add ((tendsto_arg_pczτ (1 / 2)).const_mul (1 / 2))
    simp only [zero_re, mul_zero, add_zero] at k3
    refine k3.congr fun s => ?_
    have e : (I * (1 / 2 : ℝ) * pczLam (pczτ (1 / 2) s)).re = -(1 / 2) * (arg (pczτ (1 / 2) s) - π / 2) := by
      have e2 : (pczLam (pczτ (1 / 2) s)).im = arg (pczτ (1 / 2) s) - π / 2 := by
        rw [pczLam, show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, sub_im, log_im, im_ofReal_mul, I_im, mul_one]
      rw [mul_comm I, mul_assoc, re_ofReal_mul, I_mul_re, e2]; ring
    rw [Function.comp_apply, add_re, sub_re, (pczτ_re_im _ s).1, e]; ring
  -- `‖Z_n‖ → ∞`
  have hZn : Tendsto (fun n => ‖((√2 : ℝ) : ℂ) * Z n‖) atTop atTop := by
    have k1 : Tendsto (fun n => -2 * (Z n).re * (Z n).im) atTop atTop := by
      have k2 : Tendsto (fun n => 2 * lam n ^ 2) atTop atTop := ((tendsto_pow_atTop two_ne_zero).comp hl).const_mul_atTop two_pos
      exact (hprod.add_atTop k2).congr fun n => by ring
    have k3 : Tendsto (fun n => ‖((√2 : ℝ) : ℂ) * Z n‖ ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) k1
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, Real.sq_sqrt two_pos.le, Complex.sq_norm, normSq_apply]
      nlinarith [sq_nonneg ((Z n).re + (Z n).im)]
    exact (Real.tendsto_sqrt_atTop.comp k3).congr fun n => Real.sqrt_sq (norm_nonneg _)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hTre.eventually (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨R, hR⟩ := h2 (s₀ + s₁)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hprod.eventually (Metric.ball_mem_nhds 0 one_pos)).and (hZn.eventually_ge_atTop R))
  have hindex (n : ℕ) (hn : n₁ ≤ n) : s₀ ≤ n + 1 ∧ ((√2 : ℝ) : ℂ) * Z n = cexp (pczW (T (n + 1))) := by
    obtain ⟨a1, a2⟩ := hn₁ n hn
    obtain ⟨s, hs, e⟩ := hR _ a2 (by rw [im_ofReal_mul]; exact (mul_pos hpos (hZ1 n).2).le) (by rw [hhalf]; exact (hiff _).2 (by rw [mul_div_cancel_left₀ _ hs2]; exact (hZ1 n).1))
    have a3 := hs₁ s (by omega)
    rw [Real.dist_eq, sub_zero] at a1 a3
    have hTZ : (T s).re = -2 * (Z n).re * (Z n).im := by
      have e2 := congrArg (· ^ 2) e
      simp only [pczW_sq (ne_zero_of_re_pos_pcz (h1 s (by omega)).1), mul_pow, sqrt_two_sq_c] at e2
      have e3 : T s = I * (Z n) ^ 2 := by linear_combination (-I / 2) * e2 + T s * I_sq
      rw [e3, I_mul_re, pow_two, mul_im]; ring
    have hl2 : lam n ^ 2 = (n + 1 - 1 / 8) * π := Real.sq_sqrt (hlarg n)
    rw [← hTZ, hl2] at a1
    have hsn : s = n + 1 := by
      have b1 : |((2 * ((n : ℤ) + 1 - s) : ℤ) : ℝ) * π| < 2 := by
        rw [show ((2 * ((n : ℤ) + 1 - s) : ℤ) : ℝ) * π = ((T s).re - (2 * s * π - π / 4)) - ((T s).re - 2 * ((n + 1 - 1 / 8) * π)) by push_cast; ring]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul, abs_of_pos hπ, ← Int.cast_abs] at b1
      have b2 : ((|2 * ((n : ℤ) + 1 - s)| : ℤ) : ℝ) < 1 := by
        by_contra h5; nlinarith [Real.pi_gt_three, not_lt.1 h5]
      have b3 : |2 * ((n : ℤ) + 1 - s)| < 1 := by exact_mod_cast b2
      have b4 := Int.abs_lt_one_iff.1 b3
      omega
    subst hsn
    exact ⟨by omega, e⟩
  refine ⟨n₁ + 1, K, fun s hs => ⟨by omega, ?_⟩⟩
  obtain ⟨c1, c2⟩ := hindex (s - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at c1 c2
  obtain ⟨-, -, -, -, k5, k6, -⟩ := h1 s c1
  obtain ⟨ρ, hρ, e⟩ := pcz_rho k5 k6
  exact ⟨ρ, hρ, c2.trans e⟩

end Azurite.DLMF
