/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WMain
public import Azurite.Texts.DLMF.Chapter8.Section12WTZone

@[expose] public section

/-!
# DLMF 8.12.7 beyond the principal sheet of `z`

`dlmf_8_12_7_surface` is the expansion of `S(a, η)` for `|ph z| ≤ π` (`ph z = ph a + ℑ ln λ`).
Beyond it the expansion holds **up to the constant `−e^{2πia}`**: for `0 ≤ ph a ≤ π − δ`,
`|λ| ≥ 2`, `ph z ≥ π` and `ℑ ln λ ≤ 2π − δ`,

`|S(a, η) + e^{2πia} − e^{−aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k(η) a^{−k}|
  ≤ C |a|^{−K} |e^{−aη²/2}/(2πa)^{1/2}|`

(**`dlmf_8_12_7_sheet`**; for `ph a ≤ 0`, `ph z ≤ −π` the constant is `−e^{−2πia}`, by
conjugation). Real `a` is included: for a positive integer `a` this is `S = −1 + ⋯`, since
`Q(a, z)` is entire in `z`. So there 8.12.7 holds exactly where `e^{2πia}` is of the size of the error term
(`dlmf_8_12_7_sheet_valid`): for large `|λ|` this is the range `ph z < 3π/2`, where
`e^{−aη²/2}` grows.

Proof: `R_K + e^{2πia}` has the derivative of `R_K`, so it is a `RemSys`
(`RemCtx.remSys`), and it tends to `0` along the rays to the right with `ph z` near `2π`
(`lim_right_sheet`: `Q → 1 − e^{2πia}`, `½ erfc → 1`). Routes (`sheet_zone`): for `|p| > 2`
(`p = z/|a|`) the horizontal move in the `p`-plane (`ghp_step` on the sheet `k = 1`) to
`ℜp ≥ 2|ℑp| + 2` or to the circle `|p| = 2`; on the circle, arcs to `ph z = 11π/6` (from below,
`sin ≤ 0`) or to `2π + π/6` (from above, where `2 sin(ph z) ≥ sin(ph a)`). For `ph a < δ₁` the
phase `2π` is outside the strip `ℑ ln λ ≤ 2π − δ₁`, and the horizontal move is stopped at the
phase `2π − (δ₁ − ph a)` at the latest (`ghp_step'`, `sheet_high_near`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-- The remainder of `S` plus a constant, as a general remainder system. -/
theorem RemCtx.remSys (h : RemCtx a K δ₁ b N) (c : ℂ) :
    RemSys a (fun w => etaRW a K w + c) (remB a K) δ₁ b := by
  refine ⟨h.ha, h.hA, h.hb, h.hδ₁, ⟨-(halfSqrt a / (Real.sqrt π : ℂ)), ?_, fun w hw => ?_⟩, h.hB1⟩
  · rw [norm_neg, remC, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg π)]
  · exact ((hasDerivAt_etaRW h.ha h.hG K hw).add_const c).congr_deriv (by rw [remB]; ring)

/-- `R_K + e^{2πia} → 0` along a ray to the right with `ph z = ψ₀ + 2π`, `cos ψ₀ ≥ ¾`. -/
theorem lim_right_sheet (ha : a ≠ 0) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁) {u ψ₀ : ℝ}
    (hψ : |ψ₀| ≤ π) (hstrip : |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁) (hx : 2 ≤ Real.exp u)
    (hcos : 3 / 4 ≤ Real.cos ψ₀) :
    Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u + t) (ψ₀ + 2 * π)) + cexp (2 * π * I * a))
      atTop (𝓝 0) := by
  set θ := arg a
  set ψ := ψ₀ + 2 * π with hψdef
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hψ2 := abs_lt_pi_div_two_of_cos_pos' hψ (by linarith)
  have hcosψ : (3 : ℝ) / 4 ≤ Real.cos ψ := by rw [hψdef, Real.cos_add_two_pi]; exact hcos
  have hF : ∀ t : ℝ, 0 ≤ t → 1 / 2 * t - -Fr θ u ψ ≤ Fr θ (u + t) ψ := fun t ht =>
    fr_right_lin hx hcosψ ht
  have hΩ : ∀ t : ℝ, wOf θ (u + t) ψ ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hQ : Tendsto (fun t : ℝ => etaQU a (wOf θ (u + t) ψ)) atTop
      (𝓝 (1 - cexp (2 * π * I * a))) := by
    refine (tendsto_etaQU_right_two_pi a (w := wOf θ u ψ) (by
      rw [wOf_im, show arg a + (ψ - θ) - 2 * π = ψ₀ by simp [θ, hψdef]]; exact hψ2)).congr
      fun t => ?_
    rw [wOf_add_re]
  have hg := tendsto_gaussEW_zero ha hA (u := fun t => u + t) (ψ := fun _ => ψ)
    (by norm_num : (0 : ℝ) < 1 / 2) hF
  have hE : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u + t) ψ) * halfSqrt a)) atTop (𝓝 2) := by
    refine tendsto_erfc_two (Eventually.of_forall hΩ) ?_ hg
    filter_upwards [eventually_gt_atTop (4 - u)] with t ht
    refine re_etaW_mul_halfSqrt_right_nonpos ha (by rw [wOf_re]; linarith)
      (by rw [wOf_im]; linarith) ?_
    rw [wOf_im, show (ψ - θ + arg a) / 2 = ψ₀ / 2 + π by simp [θ, hψdef]; ring,
      Real.cos_add_pi, Real.sin_add_pi, abs_neg]
    linarith [abs_sin_half_le_cos_half hψ (by linarith)]
  have hG := tendsto_gauss_sum ha hA (u := fun t => u + t) (ψ := fun _ => ψ)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u + t) ψ) * a⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) (by norm_num : (0 : ℝ) < 1 / 2) hF
    (fun t _ => by simpa using hC a _ hA (by rw [wOf_im]; exact hstrip))
  have h1 := (tendsto_etaRW_of hQ hE hG).add_const (cexp (2 * π * I * a))
  rwa [show (1 : ℂ) - cexp (2 * π * I * a) - 2 / 2 + cexp (2 * π * I * a) = 0 by ring] at h1

/-- The bound for `R_K + e^{2πia}` at the start of a ray with `ph z = ψ₀ + 2π`. -/
theorem anchor_sheet (h : RemCtx a K δ₁ b N) {u ψ₀ : ℝ} (hψ : |ψ₀| ≤ π)
    (hstrip : |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁) (hx : 2 ≤ Real.exp u)
    (hcos : 3 / 4 ≤ Real.cos ψ₀) :
    BdG a (fun w => etaRW a K w + cexp (2 * π * I * a)) (remC a * b * 4) u (ψ₀ + 2 * π) := by
  have := gray_right (h.remSys (cexp (2 * π * I * a))) hstrip hx
    (by rw [Real.cos_add_two_pi]; exact hcos)
    (lim_right_sheet h.ha h.hA K h.hδ₁ hψ hstrip hx hcos)
  unfold BdG
  rw [zero_sub, norm_neg] at this
  linarith

/-! ### The routes on the sheet `ph z ∈ [π, 3π)` -/

section Routes

variable {R B : ℂ → ℂ} {D₀ : ℝ}

/-- On the circle `|p| = 2`. -/
theorem sheet_r2 (S : RemSys a R B δ₁ b) (hδ : δ₁ ≤ π / 6) (hθ0 : 0 ≤ arg a) (hD₀ : 0 ≤ D₀)
    (hanch : ∀ u ψ₀ : ℝ, |ψ₀| ≤ π → |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
      3 / 4 ≤ Real.cos ψ₀ → BdG a R D₀ u (ψ₀ + 2 * π))
    {ψ : ℝ} (h1 : π ≤ ψ) (h2 : ψ - arg a ≤ 2 * π - δ₁) :
    BdG a R (D₀ + remC a * b * (Real.sqrt 3 * (2 * π))) (Real.log 2) ψ := by
  have hpi := Real.pi_pos
  have hδ0 := S.hδ₁
  have hθ2 := arg_le_pi a
  have hs0 : 0 ≤ Real.sin (arg a) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ2
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) S.hb
  have hstr : ∀ r : ℝ, π ≤ r → r - arg a ≤ 2 * π - δ₁ → |r - arg a| ≤ 2 * π - δ₁ := fun r hr1 hr2 => by
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt ψ (11 * π / 6) with hA | hA
  · -- up to `11π/6`
    have hanch' := hanch (Real.log 2) (-(π / 6))
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
      (by rw [show -(π / 6) + 2 * π = 11 * π / 6 by ring]; exact hstr _ (by linarith) (by linarith))
      exp_log_two.ge (by rw [Real.cos_neg]; exact three_quarters_le_cos_pi_div_six)
    rw [show -(π / 6) + 2 * π = 11 * π / 6 by ring] at hanch'
    refine gbd_V S (ψ' := 11 * π / 6) (fun r hr => ?_) exp_log_two.le
      (by rw [abs_of_nonneg (by linarith)]; linarith) (fun r hr => ?_) hanch' hD₀
    · rw [uIcc_of_le hA] at hr
      exact hstr r (by linarith [hr.1]) (by linarith [hr.2])
    · rw [uIcc_of_le hA] at hr
      refine fr_mono_up hr.1 fun r' hr' => ?_
      have hsin : Real.sin r' ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r' - π) (by linarith [hr'.1])
          (by linarith [hr'.2, hr.2])
        rw [Real.sin_sub_pi] at this
        linarith
      nlinarith [Real.exp_pos (Real.log 2)]
  rcases le_or_gt ψ (2 * π + π / 6) with hB | hB
  · -- already at an anchor
    have hcos : 3 / 4 ≤ Real.cos (ψ - 2 * π) := by
      have h3 : Real.cos (π / 6) ≤ Real.cos |ψ - 2 * π| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (by rw [abs_le]; constructor <;> linarith)
      rw [Real.cos_abs] at h3
      linarith [three_quarters_le_cos_pi_div_six]
    have := hanch (Real.log 2) (ψ - 2 * π) (by rw [abs_le]; constructor <;> linarith)
      (by rw [sub_add_cancel]; exact hstr ψ h1 h2) exp_log_two.ge hcos
    rw [sub_add_cancel] at this
    exact this.mono (by nlinarith [mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)])
  · -- down to `2π + π/6`
    have hanch' := hanch (Real.log 2) (π / 6)
      (by rw [abs_of_nonneg (by positivity)]; linarith)
      (by rw [show π / 6 + 2 * π = 2 * π + π / 6 by ring]
          exact hstr _ (by linarith) (by linarith))
      exp_log_two.ge three_quarters_le_cos_pi_div_six
    rw [show π / 6 + 2 * π = 2 * π + π / 6 by ring] at hanch'
    refine gbd_V S (ψ' := 2 * π + π / 6) (fun r hr => ?_) exp_log_two.le
      (by rw [abs_of_nonpos (by linarith)]; linarith) (fun r hr => ?_) hanch' hD₀
    · rw [uIcc_of_ge hB.le] at hr
      exact hstr r (by linarith [hr.1]) (by linarith [hr.2])
    · rw [uIcc_of_ge hB.le] at hr
      refine fr_mono_down hr.2 fun r' hr' => ?_
      rw [exp_log_two, ← Real.sin_sub_two_pi r']
      set y := r' - 2 * π with hy
      have hy1 : π / 6 ≤ y := by rw [hy]; linarith [hr'.1, hr.1]
      have hy2 : y ≤ arg a - δ₁ := by rw [hy]; linarith [hr'.2]
      rcases le_or_gt y (5 * π / 6) with h5 | h5
      · have := half_le_sin hy1 h5
        linarith [Real.sin_le_one (arg a)]
      · have hsin : Real.sin (arg a) ≤ Real.sin y := by
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - arg a) (y := π - y)
            (by linarith) (by linarith) (by linarith)
          rwa [Real.sin_pi_sub, Real.sin_pi_sub] at this
        linarith

/-- Outside the circle `|p| = 2`. -/
theorem sheet_high (S : RemSys a R B δ₁ b) (hδ : δ₁ ≤ π / 6) (hθ1 : δ₁ ≤ arg a) (hD₀ : 0 ≤ D₀)
    (hanch : ∀ u ψ₀ : ℝ, |ψ₀| ≤ π → |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
      3 / 4 ≤ Real.cos ψ₀ → BdG a R D₀ u (ψ₀ + 2 * π))
    {u ψ : ℝ} (hx : 2 < Real.exp u) (h1 : π ≤ ψ) (h2 : ψ - arg a ≤ 2 * π - δ₁) :
    BdG a R (D₀ + remC a * b * (Real.sqrt 3 * (2 * π)) + remC a * b * 2) u ψ := by
  have hpi := Real.pi_pos
  have hδ0 := S.hδ₁
  have hθ2 := arg_le_pi a
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) S.hb
  set ψ₀ := ψ - 2 * π with hψ₀def
  have hψeq : ψ₀ + 2 * π * ((1 : ℤ) : ℝ) = ψ := by rw [hψ₀def]; push_cast; ring
  have hψ₀ : |ψ₀| ≤ π := by rw [abs_le]; constructor <;> linarith
  have hstr : ∀ r ∈ uIcc (ψ₀ + 2 * π * ((1 : ℤ) : ℝ)) (2 * π * ((1 : ℤ) : ℝ)),
      |r - arg a| ≤ 2 * π - δ₁ := by
    intro r hr
    rw [hψeq, Int.cast_one, mul_one] at hr
    rw [abs_le]
    rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith [h.1, h.2]
  have hin : ∀ ψ' : ℝ, ψ' ∈ uIcc ψ₀ 0 → -π ≤ ψ' ∧ ψ' ≤ arg a - δ₁ := by
    intro ψ' hm
    rcases mem_uIcc.mp hm with h | h <;> constructor <;> linarith [h.1, h.2]
  set p := pOf u ψ₀ with hp
  have hpsq : 4 < p.re ^ 2 + p.im ^ 2 := by rw [hp, sq_norm_pOf]; nlinarith
  by_cases hB : 2 ≤ |p.im| ∨ 0 ≤ p.re
  · obtain ⟨hT0, hTr, hp2, hslit⟩ := hp_caseB hpsq hB
    obtain ⟨u', ψ', hm, hp', htr⟩ := ghp_step S 1 hψ₀ hstr hT0 hp2 hslit
    have hre' : Real.exp u' * Real.cos ψ' = p.re + max 0 (2 * |p.im| + 2 - p.re) := by
      have := congrArg Complex.re hp'
      rw [pOf_re] at this
      simpa using this
    have him' : Real.exp u' * Real.sin ψ' = p.im := by
      have := congrArg Complex.im hp'
      rw [pOf_im] at this
      simpa using this
    have hE' := Real.exp_pos u'
    have hx' : 2 ≤ Real.exp u' := by
      have h3 := Real.cos_le_one ψ'
      have h4 : Real.exp u' * Real.cos ψ' ≤ Real.exp u' * 1 :=
        mul_le_mul_of_nonneg_left h3 hE'.le
      linarith [abs_nonneg p.im]
    have hcos' : 3 / 4 ≤ Real.cos ψ' :=
      cos_ge_of_re hE' (Real.sin_sq_add_cos_sq ψ') hre' him' (by linarith)
    obtain ⟨hl, hu⟩ := hin ψ' hm
    have hA := hanch u' ψ' (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith) hx' hcos'
    have := htr D₀ hD₀ (by rw [Int.cast_one, mul_one]; exact hA)
    rw [hψeq] at this
    exact this.mono (by nlinarith [mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)])
  · push Not at hB
    obtain ⟨T, hT0, hcirc, hp2, hslit⟩ := hp_caseC hpsq hB.1 hB.2
    obtain ⟨u', ψ', hm, hp', htr⟩ := ghp_step S 1 hψ₀ hstr hT0 hp2 hslit
    have hu' : u' = Real.log 2 := by
      have h3 := sq_norm_pOf u' ψ'
      rw [hp', sq_norm_add_ofReal, hcirc] at h3
      have h4 : Real.exp u' ^ 2 = 2 ^ 2 := by linarith
      have h5 : Real.exp u' = 2 :=
        (pow_left_inj₀ (Real.exp_pos u').le (by norm_num) two_ne_zero).mp h4
      rw [← h5, Real.log_exp]
    obtain ⟨hl, hu⟩ := hin ψ' hm
    have hr2 := sheet_r2 S hδ (by linarith) hD₀ hanch (ψ := ψ' + 2 * π) (by linarith) (by linarith)
    have hD : 0 ≤ D₀ + remC a * b * (Real.sqrt 3 * (2 * π)) := by
      have := mul_nonneg hcb (by positivity : (0 : ℝ) ≤ Real.sqrt 3 * (2 * π)); linarith
    have := htr _ hD (by rw [Int.cast_one, mul_one, hu']; exact hr2)
    rwa [hψeq] at this

/-- The point `p + t` in polar form with the phase `ψ + ph(1 + t/p)`. -/
theorem pOf_add_polar {u ψ t : ℝ} (hslit : 1 + (t : ℂ) / pOf u ψ ∈ slitPlane) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (pOf u ψ).re + t = ρ * Real.cos (ψ + arg (1 + (t : ℂ) / pOf u ψ)) ∧
      (pOf u ψ).im = ρ * Real.sin (ψ + arg (1 + (t : ℂ) / pOf u ψ)) := by
  set z := 1 + (t : ℂ) / pOf u ψ with hz
  have hp0 := pOf_ne_zero u ψ
  have hz0 : z ≠ 0 := slitPlane_ne_zero hslit
  have hprod : pOf u ψ * z = pOf u ψ + t := by rw [hz]; field_simp
  have h1 : pOf u ψ * z =
      ((Real.exp u * ‖z‖ : ℝ) : ℂ) * cexp (((ψ + arg z : ℝ) : ℂ) * I) := by
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [pOf]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [hprod] at h1
  refine ⟨Real.exp u * ‖z‖, mul_pos (Real.exp_pos u) (norm_pos_iff.mpr hz0), ?_, ?_⟩
  · have := congrArg Complex.re h1
    rwa [re_ofReal_mul, Complex.exp_ofReal_mul_I_re, add_re, ofReal_re] at this
  · have := congrArg Complex.im h1
    rwa [im_ofReal_mul, Complex.exp_ofReal_mul_I_im, add_im, ofReal_im, add_zero] at this

/-- Below the real axis, the phase of `p + t` stays `≤ −ε` while
`ℜ(p + t) sin ε ≤ −ℑp cos ε`. -/
theorem phase_le_neg {u ψ₀ t ε : ℝ} (hψ : |ψ₀| ≤ π) (hψ0 : ψ₀ ≤ 0) (ht : 0 ≤ t)
    (hslit : 1 + (t : ℂ) / pOf u ψ₀ ∈ slitPlane) (hε : ε ≤ π / 2)
    (hX : ((pOf u ψ₀).re + t) * Real.sin ε ≤ -(pOf u ψ₀).im * Real.cos ε) :
    ψ₀ + arg (1 + (t : ℂ) / pOf u ψ₀) ≤ -ε := by
  obtain ⟨ρ, hρ, hre, him⟩ := pOf_add_polar hslit
  have hmem := add_arg_mem hψ ht hslit
  rw [uIcc_of_le hψ0] at hmem
  set ph := ψ₀ + arg (1 + (t : ℂ) / pOf u ψ₀) with hphd
  by_contra hgt
  push Not at hgt
  have hsin : 0 < Real.sin (ph + ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2, Real.pi_pos])
  rw [Real.sin_add] at hsin
  rw [hre, him] at hX
  have : ρ * (Real.sin ph * Real.cos ε + Real.cos ph * Real.sin ε) ≤ 0 := by nlinarith
  nlinarith [mul_pos hρ hsin]

/-- Outside the circle `|p| = 2`, for `0 ≤ ph a < δ₁`: the horizontal move stops at the phase
`−(δ₁ − ph a)` at the latest. -/
theorem sheet_high_near (S : RemSys a R B δ₁ b) (hδ : δ₁ ≤ π / 6) (hθ0 : 0 ≤ arg a)
    (hθ : arg a < δ₁) (hD₀ : 0 ≤ D₀)
    (hanch : ∀ u ψ₀ : ℝ, |ψ₀| ≤ π → |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
      3 / 4 ≤ Real.cos ψ₀ → BdG a R D₀ u (ψ₀ + 2 * π))
    {u ψ : ℝ} (hx : 2 < Real.exp u) (h1 : π ≤ ψ) (h2 : ψ - arg a ≤ 2 * π - δ₁) :
    BdG a R (D₀ + remC a * b * (Real.sqrt 3 * (2 * π)) + remC a * b * 2) u ψ := by
  have hpi := Real.pi_pos
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcb : 0 ≤ remC a * b := mul_nonneg (remC_nonneg a) S.hb
  set ε := δ₁ - arg a with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; linarith
  have hε6 : ε ≤ π / 6 := by rw [hεdef]; linarith
  have hsε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hcε : 3 / 4 ≤ Real.cos ε :=
    three_quarters_le_cos_pi_div_six.trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hε0.le (by linarith) hε6)
  set ψ₀ := ψ - 2 * π with hψ₀def
  have hψeq : ψ₀ + 2 * π * ((1 : ℤ) : ℝ) = ψ := by rw [hψ₀def]; push_cast; ring
  have hψ₀ε : ψ₀ ≤ -ε := by rw [hψ₀def, hεdef]; linarith
  have hψ₀ : |ψ₀| ≤ π := by rw [abs_le]; constructor <;> linarith
  set p := pOf u ψ₀ with hp
  have hpsq : 4 < p.re ^ 2 + p.im ^ 2 := by rw [hp, sq_norm_pOf]; nlinarith
  have hE := Real.exp_pos u
  have him0 : p.im ≤ 0 := by
    rw [hp, pOf_im]
    exact mul_nonpos_of_nonneg_of_nonpos hE.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have hinit : p.re * Real.sin ε ≤ -p.im * Real.cos ε := by
    have hsin : Real.sin (ψ₀ + ε) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [Real.sin_add] at hsin
    rw [hp, pOf_re, pOf_im]
    nlinarith
  -- the strip along the path, from the phase bound
  have hstrOf : ∀ T : ℝ, (∀ t ∈ Icc 0 T, 1 + (t : ℂ) / p ∈ slitPlane) →
      (∀ t ∈ Icc 0 T, (p.re + t) * Real.sin ε ≤ -p.im * Real.cos ε) →
      ∀ t ∈ Icc 0 T,
        |ψ₀ + arg (1 + (t : ℂ) / p) + 2 * π * ((1 : ℤ) : ℝ) - arg a| ≤ 2 * π - δ₁ := by
    intro T hslit hX t ht
    have hle := phase_le_neg hψ₀ (by linarith) ht.1 (hslit t ht) (by linarith) (hX t ht)
    have hmem := add_arg_mem hψ₀ ht.1 (hslit t ht)
    rw [uIcc_of_le (by linarith)] at hmem
    rw [Int.cast_one, mul_one, abs_le]
    constructor <;> linarith [hmem.1, arg_le_pi a]
  by_cases hB : 2 ≤ |p.im| ∨ 0 ≤ p.re
  · obtain ⟨hT0, hTr, hp2, hslit⟩ := hp_caseB hpsq hB
    set TB := max 0 (2 * |p.im| + 2 - p.re) with hTB
    set Tε := -p.im * Real.cos ε / Real.sin ε - p.re with hTε
    have hTε0 : 0 ≤ Tε := by
      rw [hTε, sub_nonneg, le_div_iff₀ hsε]; exact hinit
    set T := min TB Tε with hTdef
    have hTT0 : 0 ≤ T := le_min hT0 hTε0
    have hsub : ∀ t ∈ Icc 0 T, t ∈ Icc 0 TB := fun t ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have hX : ∀ t ∈ Icc 0 T, (p.re + t) * Real.sin ε ≤ -p.im * Real.cos ε := by
      intro t ht
      have h3 : p.re + t ≤ -p.im * Real.cos ε / Real.sin ε := by
        have := ht.2.trans (min_le_right TB Tε)
        rw [hTε] at this
        linarith
      rwa [le_div_iff₀ hsε] at h3
    have hslit' : ∀ t ∈ Icc 0 T, 1 + (t : ℂ) / p ∈ slitPlane := fun t ht => hslit t (hsub t ht)
    obtain ⟨u', hp', htr⟩ := ghp_step' S 1 hψ₀ (hstrOf T hslit' hX) hTT0
      (fun t ht => hp2 t (hsub t ht)) hslit'
    have hT' : T ∈ Icc 0 T := ⟨hTT0, le_rfl⟩
    set ph := ψ₀ + arg (1 + (T : ℂ) / p) with hphd
    have hphle := phase_le_neg hψ₀ (by linarith) hTT0 (hslit' T hT') (by linarith) (hX T hT')
    have hphm := add_arg_mem hψ₀ hTT0 (hslit' T hT')
    rw [uIcc_of_le (by linarith)] at hphm
    have hE' := Real.exp_pos u'
    have hx' : 2 ≤ Real.exp u' := by
      have := hp2 T (hsub T hT')
      rwa [← hp', norm_pOf] at this
    have hre' : Real.exp u' * Real.cos ph = p.re + T := by
      have := congrArg Complex.re hp'
      rw [pOf_re] at this
      simpa using this
    have him' : Real.exp u' * Real.sin ph = p.im := by
      have := congrArg Complex.im hp'
      rw [pOf_im] at this
      simpa using this
    have hcos' : 3 / 4 ≤ Real.cos ph := by
      rcases le_total TB Tε with hle | hle
      · have hTeq : T = TB := min_eq_left hle
        exact cos_ge_of_re hE' (Real.sin_sq_add_cos_sq ph) hre' him' (by rw [hTeq]; linarith)
      · have hTeq : T = Tε := min_eq_right hle
        have hX' : p.re + T = -p.im * Real.cos ε / Real.sin ε := by rw [hTeq, hTε]; ring
        have hrel : Real.cos ph * Real.sin ε + Real.sin ph * Real.cos ε = 0 := by
          have h3 : Real.exp u' * Real.cos ph * Real.sin ε = -(Real.exp u' * Real.sin ph) * Real.cos ε := by
            rw [hre', him', hX']; field_simp
          have h4 : Real.exp u' * (Real.cos ph * Real.sin ε + Real.sin ph * Real.cos ε) = 0 := by
            linear_combination h3
          rcases mul_eq_zero.mp h4 with h | h
          · exact absurd h hE'.ne'
          · exact h
        have hc0 : 0 ≤ Real.cos ph := by
          have : 0 ≤ p.re + T := by
            rw [hX']; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hsε.le
          rw [← hre'] at this
          exact nonneg_of_mul_nonneg_right this hE'
        have hsq : Real.cos ph ^ 2 = Real.cos ε ^ 2 := by
          have hph1 := Real.sin_sq_add_cos_sq ph
          have hε1 := Real.sin_sq_add_cos_sq ε
          linear_combination (Real.cos ph * Real.sin ε - Real.sin ph * Real.cos ε) * hrel -
            Real.cos ph ^ 2 * hε1 + Real.cos ε ^ 2 * hph1
        have : Real.cos ph = Real.cos ε :=
          (pow_left_inj₀ hc0 (by linarith) two_ne_zero).mp hsq
        rw [this]; exact hcε
    have hA := hanch u' ph (by rw [abs_le]; constructor <;> linarith [hphm.1])
      (by rw [abs_le]; constructor <;> linarith [hphm.1, arg_le_pi a]) hx' hcos'
    have := htr D₀ hD₀ (by rw [Int.cast_one, mul_one]; exact hA)
    rw [hψeq] at this
    exact this.mono (by nlinarith [mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)])
  · push Not at hB
    obtain ⟨T, hT0, hcirc, hp2, hslit⟩ := hp_caseC hpsq hB.1 hB.2
    have hXneg : ∀ t ∈ Icc 0 T, p.re + t ≤ 0 := by
      intro t ht
      by_contra hpos
      push Not at hpos
      have h3 := hp2 (-p.re) ⟨by linarith, by linarith [ht.2]⟩
      have h4 : ‖p + ((-p.re : ℝ) : ℂ)‖ ^ 2 = p.im ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]; simp; ring
      have h5 : p.im ^ 2 < 4 := by
        have h6 := sq_abs p.im
        have h7 : |p.im| ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hB.1 (abs_nonneg _) (by norm_num)
        linarith
      nlinarith [norm_nonneg (p + ((-p.re : ℝ) : ℂ))]
    have hX : ∀ t ∈ Icc 0 T, (p.re + t) * Real.sin ε ≤ -p.im * Real.cos ε := fun t ht => by
      have := hXneg t ht
      nlinarith [mul_nonneg (neg_nonneg.mpr him0) (by linarith : (0 : ℝ) ≤ Real.cos ε)]
    obtain ⟨u', hp', htr⟩ := ghp_step' S 1 hψ₀ (hstrOf T hslit hX) hT0 hp2 hslit
    have hT' : T ∈ Icc 0 T := ⟨hT0, le_rfl⟩
    set ph := ψ₀ + arg (1 + (T : ℂ) / p) with hphd
    have hphle := phase_le_neg hψ₀ (by linarith) hT0 (hslit T hT') (by linarith) (hX T hT')
    have hphm := add_arg_mem hψ₀ hT0 (hslit T hT')
    rw [uIcc_of_le (by linarith)] at hphm
    have hu' : u' = Real.log 2 := by
      have h3 := sq_norm_pOf u' ph
      rw [hp', sq_norm_add_ofReal, hcirc] at h3
      have h4 : Real.exp u' ^ 2 = 2 ^ 2 := by linarith
      have h5 : Real.exp u' = 2 :=
        (pow_left_inj₀ (Real.exp_pos u').le (by norm_num) two_ne_zero).mp h4
      rw [← h5, Real.log_exp]
    have hr2 := sheet_r2 S hδ hθ0 hD₀ hanch (ψ := ph + 2 * π) (by linarith [hphm.1])
      (by linarith)
    have hD : 0 ≤ D₀ + remC a * b * (Real.sqrt 3 * (2 * π)) := by
      have := mul_nonneg hcb (by positivity : (0 : ℝ) ≤ Real.sqrt 3 * (2 * π)); linarith
    have := htr _ hD (by rw [Int.cast_one, mul_one, hu']; exact hr2)
    rwa [hψeq] at this

/-- **The bound on the sheet**: `|λ| ≥ 2`, `ph z ≥ π`, `ℑ ln λ ≤ 2π − δ₁`. -/
theorem sheet_zone (S : RemSys a R B δ₁ b) (hδ : δ₁ ≤ π / 6) (hθ0 : 0 ≤ arg a) (hD₀ : 0 ≤ D₀)
    (hanch : ∀ u ψ₀ : ℝ, |ψ₀| ≤ π → |ψ₀ + 2 * π - arg a| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
      3 / 4 ≤ Real.cos ψ₀ → BdG a R D₀ u (ψ₀ + 2 * π))
    {u ψ : ℝ} (hx : 2 ≤ Real.exp u) (h1 : π ≤ ψ) (h2 : ψ - arg a ≤ 2 * π - δ₁) :
    BdG a R (D₀ + remC a * b * (Real.sqrt 3 * (2 * π)) + remC a * b * 2) u ψ := by
  rcases hx.eq_or_lt with h | h
  · have hu : u = Real.log 2 := by rw [h, Real.log_exp]
    rw [hu]
    refine (sheet_r2 S hδ hθ0 hD₀ hanch h1 h2).mono ?_
    have := mul_nonneg (mul_nonneg (remC_nonneg a) S.hb) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · rcases le_or_gt δ₁ (arg a) with hθ1 | hθ1
    · exact sheet_high S hδ hθ1 hD₀ hanch h h1 h2
    · exact sheet_high_near S hδ hθ0 hθ1 hD₀ hanch h h1 h2

end Routes

/-! ### The theorem -/

/-- The bound for `R_K + e^{2πia}`, `0 ≤ ph a ≤ π − δ`. -/
theorem remainder_sheet_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 6) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → 0 ≤ arg a → arg a ≤ π - δ →
      2 ≤ Real.exp w.re → π ≤ arg a + w.im → w.im ≤ 2 * π - δ →
      ‖etaRW a K w + cexp (2 * π * I * a)‖ ≤
        C * ‖a‖⁻¹ ^ K * ‖gaussEW a w‖ / ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ := by
  have hpi' := Real.pi_pos
  obtain ⟨C₀, R, N, hC₀0, hctx⟩ := exists_remCtx hδ (by linarith) (K + 1)
  obtain ⟨M₀, hM₀0, hM₀⟩ := etaCW_bound_strip K hδ
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  set J : ℝ := 4 + Real.sqrt 3 * (2 * π) + 2 with hJ
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  refine ⟨C₀ * J + M₀, max 1 R, by positivity, le_max_left _ _,
    fun a w hA hθ1 hθ2 hx hψ hv => ?_⟩
  have hA1 : 1 ≤ ‖a‖ := le_trans (le_max_left _ _) hA
  have hAR : R ≤ ‖a‖ := le_trans (le_max_right _ _) hA
  have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
  have hA0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h := hctx a (by rw [abs_of_nonneg (by linarith)]; exact hθ2) hA1 hAR
  have hcb : 0 ≤ remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) := mul_nonneg (remC_nonneg a) h.hb
  have hz := sheet_zone (h.remSys (cexp (2 * π * I * a))) hδ' hθ1
    (D₀ := remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * 4) (by positivity)
    (fun u ψ₀ h1 h2 h3 h4 => anchor_sheet h h1 h2 h3 h4)
    (u := w.re) (ψ := arg a + w.im) hx hψ (by linarith)
  have hwOf : wOf (arg a) w.re (arg a + w.im) = w := by
    apply Complex.ext <;> simp [wOf]
  unfold BdG at hz
  rw [hwOf, ← norm_gaussEW_wOf ha, hwOf] at hz
  set G := ‖gaussEW a w‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  set qn := ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ with hqn
  have hqn0 : 0 < qn := by
    rw [hqn]
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast hpi.ne')) (halfSqrt_ne_zero ha))
  set P := ‖a‖⁻¹ ^ K with hP
  have hP0 : 0 ≤ P := by positivity
  have hkey := remC_mul_inv ha
  rw [← hqn] at hkey
  have h1 : remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * 4 +
      remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * (Real.sqrt 3 * (2 * π)) +
      remC a * (C₀ * ‖a‖⁻¹ ^ (K + 1)) * 2 = C₀ * J * P / qn := by
    rw [pow_succ, ← hP, hJ]
    have : remC a * (C₀ * (P * ‖a‖⁻¹)) * 4 + remC a * (C₀ * (P * ‖a‖⁻¹)) *
        (Real.sqrt 3 * (2 * π)) + remC a * (C₀ * (P * ‖a‖⁻¹)) * 2 =
        C₀ * (4 + Real.sqrt 3 * (2 * π) + 2) * P * (remC a * ‖a‖⁻¹) := by ring
    rw [this, hkey]; ring
  have hstrip : |w.im| ≤ 2 * π - δ := by
    rw [abs_le]; constructor <;> linarith
  have h3 : ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K)‖ ≤
      M₀ * P * G / qn := by
    rw [norm_mul, norm_div, ← hqn, ← hG, norm_mul, norm_pow, norm_inv, ← hP]
    have := (hM₀ w hstrip).1
    calc G / qn * (‖etaCW K w‖ * P) ≤ G / qn * (M₀ * P) := by gcongr
      _ = _ := by ring
  have hsplit : etaRW a K w + cexp (2 * π * I * a) =
      (etaRW a (K + 1) w + cexp (2 * π * I * a)) +
      gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K) := by
    rw [etaRW, etaRW, Finset.sum_range_succ]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [h1] at hz
  calc ‖etaRW a (K + 1) w + cexp (2 * π * I * a)‖ +
        ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) * (etaCW K w * a⁻¹ ^ K)‖
      ≤ C₀ * J * P / qn * G + M₀ * P * G / qn := add_le_add hz h3
    _ = _ := by ring

/-- **DLMF 8.12.7 beyond the principal sheet**: for `|λ| ≥ 2`, `0 ≤ ph a ≤ π − δ`,
`ph z = ph a + ℑ ln λ ≥ π` and `ℑ ln λ ≤ 2π − δ`,
`S(a, η) = −e^{2πia} + e^{−aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) a^{−k} + O(a^{−K}))`;
for `−(π − δ) ≤ ph a ≤ 0`, `ph z ≤ −π`, `ℑ ln λ ≥ −(2π − δ)` the constant is `−e^{−2πia}`. -/
theorem dlmf_8_12_7_sheet {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 6) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ a w : ℂ, A₀ ≤ ‖a‖ → 2 ≤ Real.exp w.re →
      (0 ≤ arg a → arg a ≤ π - δ → π ≤ arg a + w.im → w.im ≤ 2 * π - δ →
        ‖etaSW a w + cexp (2 * π * I * a) -
            gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
              ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤
          C * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖) ∧
      (arg a ≤ 0 → -(π - δ) ≤ arg a → arg a + w.im ≤ -π → -(2 * π - δ) ≤ w.im →
        ‖etaSW a w + cexp (-(2 * π * I * a)) -
            gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
              ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤
          C * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C, A₀, hC0, hA₀, hmain⟩ := remainder_sheet_nonneg hδ hδ' K
  have hform : ∀ (a w c : ℂ), etaSW a w + c -
      gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
        ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k = etaRW a K w + c := fun a w c => by
    rw [etaRW]; ring
  refine ⟨C, A₀, hC0, hA₀, fun a w hA hx => ⟨fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 h4 => ?_⟩⟩
  · rw [hform, norm_div, ← mul_div_assoc]
    exact hmain a w hA h1 h2 hx h3 h4
  · have hA1 : 1 ≤ ‖a‖ := hA₀.trans hA
    have ha : a ≠ 0 := fun h => by rw [h] at hA1; simp at hA1; linarith
    have hπ : arg a ≠ π := fun h => by rw [h] at h1; linarith
    have hwΩ : w ∈ etaOm := Or.inl (by rw [abs_lt]; constructor <;> linarith)
    have hargc : arg (conj a) = -arg a := by simp [Complex.arg_conj, hπ]
    have := hmain (conj a) (conj w) (by rwa [Complex.norm_conj]) (by rw [hargc]; linarith)
      (by rw [hargc]; linarith) (by simpa using hx)
      (by rw [hargc, Complex.conj_im]; linarith) (by rw [Complex.conj_im]; linarith)
    have hc : cexp (2 * π * I * conj a) = conj (cexp (-(2 * π * I * a))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, conj_two]
      ring
    rw [hform, norm_div, ← mul_div_assoc]
    have hden : ‖2 * (Real.sqrt π : ℂ) * conj (halfSqrt a)‖ =
        ‖2 * (Real.sqrt π : ℂ) * halfSqrt a‖ := by
      simp only [norm_mul, Complex.norm_conj]
    rwa [etaRW_conj ha hπ K hwΩ, hc, ← map_add, gaussEW_conj, halfSqrt_conj ha hπ,
      Complex.norm_conj, Complex.norm_conj, Complex.norm_conj, hden] at this

/-- **Where 8.12.7 holds beyond the principal sheet**: in the region of `dlmf_8_12_7_sheet`
(`ph a ≥ 0`), the expansion of `S` holds with an error `M |a|^{−K}|e^{−aη²/2}/(2πa)^{1/2}|` if
and only if `e^{2πia}` is of that size (with `M` changed by the constant `C`). -/
theorem dlmf_8_12_7_sheet_valid {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 6) (K : ℕ) :
    ∃ C A₀ : ℝ, 0 ≤ C ∧ 1 ≤ A₀ ∧ ∀ (a w : ℂ) (M : ℝ), A₀ ≤ ‖a‖ → 2 ≤ Real.exp w.re →
      0 ≤ arg a → arg a ≤ π - δ → π ≤ arg a + w.im → w.im ≤ 2 * π - δ →
      (‖cexp (2 * π * I * a)‖ ≤
          M * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ →
        ‖etaSW a w - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
            ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤
          (C + M) * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖) ∧
      (‖etaSW a w - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
            ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤
          M * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖ →
        ‖cexp (2 * π * I * a)‖ ≤
          (C + M) * ‖a‖⁻¹ ^ K * ‖gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a)‖) := by
  obtain ⟨C, A₀, hC0, hA₀, hmain⟩ := dlmf_8_12_7_sheet hδ hδ' K
  refine ⟨C, A₀, hC0, hA₀, fun a w M hA hx h1 h2 h3 h4 => ?_⟩
  have h := (hmain a w hA hx).1 h1 h2 h3 h4
  set X := etaSW a w - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
    ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k with hX
  set c := cexp (2 * π * I * a) with hc
  have e : etaSW a w + c - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
      ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k = X + c := by rw [hX]; ring
  rw [e] at h
  constructor
  · intro hM
    have : ‖X‖ ≤ ‖X + c‖ + ‖c‖ := by
      have := norm_sub_le (X + c) c
      rwa [add_sub_cancel_right] at this
    nlinarith
  · intro hM
    have : ‖c‖ ≤ ‖X + c‖ + ‖X‖ := by
      have := norm_sub_le (X + c) X
      rwa [add_sub_cancel_left] at this
    nlinarith

end Azurite.DLMF
