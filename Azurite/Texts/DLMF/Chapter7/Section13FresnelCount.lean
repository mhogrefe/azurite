/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelEdge

@[expose] public section

/-!
# §7.13(iii): counting the zeros of the Fresnel integrals

`fresnel_count` is a generic counting lemma. Let `F` be entire, positive on `[0, X]`, with
`F(iū) = conj F(u)`, and equal to `fresH X y/z^m` on the right edge. If
`πX²/2 − (m + 1)π/4 = 2πN`, then `F` has `2N` zeros in the open square `(0, X)²`. The phases:
- **bottom:** `0`;
- **right:** `FresSide.right_phase`;
- **top and left:** the reflected phases.

The total change is `4πN`.

It applies to `C(z)/z` (`m = 1`, `X² = 4N + 1`) and to `S(z)/z³` (`m = 3`, `X² = 4N + 2`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

namespace FresSide

variable {X : ℝ} (hS : FresSide X)

/-- The square `[0, X]²`. -/
noncomputable def rect : Rect := ⟨0, X, 0, X, hS.pos, hS.pos⟩

theorem pt0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toComplexPath hS.rect.path t = ((t * X : ℝ) : ℂ) := by
  rw [hS.rect.toComplexPath_eq_seg (k := 0) (by norm_num) (by simpa using ht), Rect.seg0]
  apply Complex.ext <;> simp [rect]

theorem pt1 {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    toComplexPath hS.rect.path t = (X : ℂ) + (((t - 1) * X : ℝ) : ℂ) * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 1) (by norm_num) (by norm_num; exact ht), Rect.seg1]
  apply Complex.ext <;> simp [rect]

theorem pt2 {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    toComplexPath hS.rect.path t = (((X - (t - 2) * X) : ℝ) : ℂ) + X * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 2) (by norm_num) (by norm_num; exact ht), Rect.seg2]
  apply Complex.ext <;> simp [rect]; ring

theorem pt3 {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    toComplexPath hS.rect.path t = (((X - (t - 3) * X) : ℝ) : ℂ) * I := by
  rw [hS.rect.toComplexPath_eq_seg (k := 3) (by norm_num) (by norm_num; exact ht), Rect.seg3]
  apply Complex.ext <;> simp [rect]; ring

end FresSide

/-- **Generic count**: under the hypotheses above, `F` has `2N` zeros (with multiplicity) in the
open square `(0, X)²`. -/
theorem fresnel_count {X : ℝ} (hS : FresSide X) {F : ℂ → ℂ} {m N : ℕ} (hFd : Differentiable ℂ F)
    (hrefl : ∀ u, F (I * conj u) = conj (F u))
    (hbot : ∀ r ∈ Icc 0 X, 0 < (F r).re ∧ (F r).im = 0)
    (hright : ∀ y ∈ Icc 0 X, F ((X : ℂ) + y * I) = fresH X y / ((X : ℂ) + y * I) ^ m)
    (hmN : π * X ^ 2 / 2 - (m + 1) * (π / 4) = 2 * π * N) :
    ∃ Z : Finset ℂ, (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 X ∧ u.im ∈ Ioo 0 X) ∧ F u = 0) ∧
      (∀ u ∈ Z, analyticOrderAt F u ≠ ⊤) ∧
      ((∑ u ∈ Z, (analyticOrderAt F u).toNat : ℕ) : ℝ) = 2 * N := by
  have hX := hS.pos
  have hπ := Real.pi_pos
  obtain ⟨θR, cR, pR, hR0, hRX⟩ := hS.right_phase m
  have pb : ∀ r ∈ Icc 0 X, F r ≠ 0 ∧ HasPhase (F r) 0 := fun r hr => by
    have e : F r = (((F r).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [(hbot r hr).2])
    refine ⟨fun h => by have := (hbot r hr).1; rw [h, zero_re] at this; exact lt_irrefl _ this, ?_⟩
    rw [e]; exact hasPhase_ofReal_pos (hbot r hr).1
  have pr : ∀ y ∈ Icc 0 X, F ((X : ℂ) + y * I) ≠ 0 ∧ HasPhase (F ((X : ℂ) + y * I)) (θR y) :=
    fun y hy => by rw [hright y hy]; exact pR y hy
  have etop : ∀ y : ℝ, F ((y : ℂ) + X * I) = conj (F ((X : ℂ) + y * I)) := fun y => by
    rw [← hrefl]; congr 1; apply Complex.ext <;> simp
  have eleft : ∀ y : ℝ, F ((y : ℂ) * I) = conj (F (y : ℂ)) := fun y => by
    rw [← hrefl]; congr 1; apply Complex.ext <;> simp
  set K : ℤ := 2 * (N : ℤ)
  set θ₀ : ℝ → ℝ := fun _ => 0
  set θ₁ : ℝ → ℝ := fun t => θR ((t - 1) * X)
  set θ₂ : ℝ → ℝ := fun t => -θR (X - (t - 2) * X) + 2 * π * (K : ℝ)
  set θ₃ : ℝ → ℝ := fun _ => -0 + 2 * π * (K : ℝ)
  have mt0 : ∀ t ∈ Icc (0 : ℝ) 1, t * X ∈ Icc 0 X := fun t ht =>
    ⟨mul_nonneg ht.1 hX.le, by nlinarith [ht.2]⟩
  have mt1 : MapsTo (fun t : ℝ => (t - 1) * X) (Icc 1 2) (Icc 0 X) := fun t ht =>
    ⟨mul_nonneg (by linarith [ht.1]) hX.le, by nlinarith [ht.2]⟩
  have mt2 : MapsTo (fun t : ℝ => X - (t - 2) * X) (Icc 2 3) (Icc 0 X) := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have mt3 : ∀ t ∈ Icc (3 : ℝ) 4, X - (t - 3) * X ∈ Icc 0 X := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have c₀ : ContinuousOn θ₀ (Icc 0 1) := continuousOn_const
  have c₁ : ContinuousOn θ₁ (Icc 1 2) := cR.comp (by fun_prop) mt1
  have c₂ : ContinuousOn θ₂ (Icc 2 3) := (cR.comp (by fun_prop) mt2).neg.add continuousOn_const
  have c₃ : ContinuousOn θ₃ (Icc 3 4) := continuousOn_const
  have p₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasPhase (F (toComplexPath hS.rect.path t)) (θ₀ t) := by
    intro t ht; rw [hS.pt0 ht]; exact (pb _ (mt0 t ht)).2
  have p₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasPhase (F (toComplexPath hS.rect.path t)) (θ₁ t) := by
    intro t ht; rw [hS.pt1 ht]; exact (pr _ (mt1 ht)).2
  have p₂ : ∀ t ∈ Icc (2 : ℝ) 3, HasPhase (F (toComplexPath hS.rect.path t)) (θ₂ t) := by
    intro t ht; rw [hS.pt2 ht, etop]; exact (pr _ (mt2 ht)).2.conj.add_int K
  have p₃ : ∀ t ∈ Icc (3 : ℝ) 4, HasPhase (F (toComplexPath hS.rect.path t)) (θ₃ t) := by
    intro t ht; rw [hS.pt3 ht, eleft]; exact (pb _ (mt3 t ht)).2.conj.add_int K
  have hF0 : ∀ t ∈ Icc (0 : ℝ) 4, F (toComplexPath hS.rect.path t) ≠ 0 := by
    intro t ht
    by_cases h1 : t ≤ 1
    · rw [hS.pt0 ⟨ht.1, h1⟩]; exact (pb _ (mt0 t ⟨ht.1, h1⟩)).1
    by_cases h2 : t ≤ 2
    · rw [hS.pt1 ⟨by linarith, h2⟩]; exact (pr _ (mt1 ⟨by linarith, h2⟩)).1
    by_cases h3 : t ≤ 3
    · rw [hS.pt2 ⟨by linarith, h3⟩, etop, map_ne_zero]
      exact (pr _ (mt2 ⟨by linarith, h3⟩)).1
    · rw [hS.pt3 ⟨by linarith, ht.2⟩, eleft, map_ne_zero]
      exact (pb _ (mt3 t ⟨by linarith, ht.2⟩)).1
  have m₁ : θ₀ 1 = θ₁ 1 := by simp only [θ₀, θ₁, sub_self, zero_mul, hR0]
  have m₂ : θ₁ 2 = θ₂ 2 := by
    have h1 := p₁ 2 ⟨by norm_num, le_rfl⟩
    have h2 := p₂ 2 ⟨le_rfl, by norm_num⟩
    have hne := hF0 2 ⟨by norm_num, by norm_num⟩
    refine h1.eq h2 hne ?_
    have hK : (K : ℝ) = 2 * N := by simp [K]
    simp only [θ₁, θ₂, hK]
    norm_num
    rw [abs_le] at hRX
    rw [abs_lt]
    constructor <;> nlinarith
  have m₃ : θ₂ 3 = θ₃ 3 := by
    simp only [θ₂, θ₃]; norm_num [hR0]
  obtain ⟨Z, hZ, hZt, hsum⟩ := rect_phase_principle_glue hS.rect hFd hF0 θ₀ θ₁ θ₂ θ₃ c₀ c₁ c₂ c₃
    p₀ p₁ p₂ p₃ m₁ m₂ m₃
  refine ⟨Z, fun u => (hZ u).trans (by simp [FresSide.rect]), hZt, ?_⟩
  rw [hsum]
  simp only [θ₀, θ₃, K]
  push_cast
  field_simp
  ring

/-! ### The entire functions `C(z)/z` and `S(z)/z³` -/

/-- `C(z)/z`, extended by `1` at `0`. -/
noncomputable def fresCDiv : ℂ → ℂ := dslope fresnelC 0

theorem fresCDiv_of_ne {z : ℂ} (hz : z ≠ 0) : fresCDiv z = fresnelC z / z := by
  rw [fresCDiv, dslope_of_ne _ hz, slope_def_field, dlmf_7_13_iii_C_zero.1]
  simp

theorem fresCDiv_zero : fresCDiv 0 = 1 := by
  rw [fresCDiv, dslope_same, dlmf_7_13_iii_C_zero.2]

theorem differentiable_fresCDiv : Differentiable ℂ fresCDiv := by
  have := (Complex.differentiableOn_dslope (f := fresnelC) (s := univ) (c := 0)
    Filter.univ_mem).2 differentiable_fresnelC.differentiableOn
  exact fun z => (this z (mem_univ z)).differentiableAt Filter.univ_mem

theorem fresCDiv_reflect (u : ℂ) : fresCDiv (I * conj u) = conj (fresCDiv u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [fresCDiv_zero]
  have hv : I * conj u ≠ 0 := mul_ne_zero I_ne_zero ((map_ne_zero _).2 hu)
  rw [fresCDiv_of_ne hv, fresCDiv_of_ne hu, dlmf_7_4_6_C, fresnelC_conj, map_div₀]
  field_simp

theorem fresnelS_bound : ∃ M : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ‖fresnelS z / z ^ 3‖ ≤ M := by
  have hπ := Real.pi_pos
  set σ : ℂ → ℂ := dslope Complex.sin 0
  have hσ : Continuous σ := by
    have := (Complex.differentiableOn_dslope (f := Complex.sin) (s := univ) (c := 0)
      Filter.univ_mem).2 Complex.differentiable_sin.differentiableOn
    have hσd : Differentiable ℂ σ := fun z =>
      (this z (mem_univ z)).differentiableAt Filter.univ_mem
    exact hσd.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (π / 2)).exists_bound_of_continuousOn
    hσ.continuousOn
  have hsin : ∀ w : ℂ, Complex.sin w = w * σ w := fun w => by
    have := sub_smul_dslope Complex.sin 0 w
    simp only [sub_zero, Complex.sin_zero, smul_eq_mul] at this
    exact this.symm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; positivity))
  refine ⟨M * (π / 2), fun z hz hz1 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb : ‖fresnelS z‖ ≤ M * (π / 2) * ‖z‖ ^ 3 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M * (π / 2) * ‖z‖ ^ 3)
      (f := fun s : ℝ => Complex.sin (π / 2 * (z * s) ^ 2) * z) (fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
        have hw : ‖(π : ℂ) / 2 * (z * s) ^ 2‖ = π / 2 * (‖z‖ ^ 2 * s ^ 2) := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ, norm_pow,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1, RCLike.norm_ofNat]
          ring
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
        have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
        have hwb : ‖z‖ ^ 2 * s ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg ‖z‖]
        rw [norm_mul, hsin, norm_mul, hw]
        have hσb := hM ((π : ℂ) / 2 * (z * s) ^ 2) (by
          rw [Metric.mem_closedBall, dist_zero_right, hw]
          have : ‖z‖ ^ 2 * s ^ 2 ≤ 1 := by nlinarith
          nlinarith)
        calc π / 2 * (‖z‖ ^ 2 * s ^ 2) * ‖σ ((π : ℂ) / 2 * (z * s) ^ 2)‖ * ‖z‖ ≤
            π / 2 * ‖z‖ ^ 2 * M * ‖z‖ := by gcongr
          _ = M * (π / 2) * ‖z‖ ^ 3 := by ring)
    simpa [fresnelS] using this
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
  exact hb

/-- `S(z)/z³`, extended at `0` by its limit (which is `π/6`). -/
noncomputable def fresSDiv : ℂ → ℂ :=
  Function.update (fun z => fresnelS z / z ^ 3) 0 (limUnder (𝓝[≠] 0) fun z => fresnelS z / z ^ 3)

theorem fresSDiv_of_ne {z : ℂ} (hz : z ≠ 0) : fresSDiv z = fresnelS z / z ^ 3 := by
  rw [fresSDiv, Function.update_of_ne hz]

theorem differentiable_fresSDiv : Differentiable ℂ fresSDiv := by
  obtain ⟨M, hM⟩ := fresnelS_bound
  have hd : DifferentiableOn ℂ (fun z => fresnelS z / z ^ 3) (Metric.ball (0 : ℂ) 1 \ {0}) :=
    differentiable_fresnelS.differentiableOn.div (by fun_prop) fun z hz =>
      pow_ne_zero 3 (by simpa using hz.2)
  have hball : DifferentiableOn ℂ fresSDiv (Metric.ball (0 : ℂ) 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 one_pos) hd
      ⟨M, by
        rintro _ ⟨z, hz, rfl⟩
        exact hM z (by simpa using hz.2) (by simpa using hz.1)⟩
  intro z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · exact hball.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  · have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    have e : fresSDiv =ᶠ[𝓝 z] fun z => fresnelS z / z ^ 3 :=
      (eventually_ne_nhds hz0).mono fun w hw => fresSDiv_of_ne hw
    exact (differentiable_fresnelS.differentiableAt.div (differentiableAt_id.pow 3)
      (pow_ne_zero 3 hz0)).congr_of_eventuallyEq e

/-- A closure argument: a value at `0` that is a limit of real values `≥ c`. -/
theorem re_im_zero_of_lim {F : ℂ → ℂ} (hc : ContinuousAt F 0) {c : ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → (F r).im = 0 ∧ c ≤ (F r).re) : (F 0).im = 0 ∧ c ≤ (F 0).re := by
  have ht : Tendsto (fun r : ℝ => F r) (𝓝[>] 0) (𝓝 (F 0)) :=
    hc.tendsto.comp ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
  have hK : IsClosed {w : ℂ | w.im = 0 ∧ c ≤ w.re} :=
    (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)
  exact hK.mem_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos)
    fun r hr => h r hr.1 hr.2)

theorem fresnelSR_ge {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : r ^ 3 / 3 ≤ fresnelSR r := by
  have hπ := Real.pi_pos
  have h := intervalIntegral.integral_mono_on hr (μ := MeasureTheory.volume)
    (f := fun t : ℝ => t ^ 2)
    (g := fun t => Real.sin (π / 2 * t ^ 2)) ((continuous_pow 2).intervalIntegrable 0 r)
    ((by fun_prop : Continuous fun t : ℝ => Real.sin (π / 2 * t ^ 2)).intervalIntegrable 0 r)
    fun t ht => by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have := Real.mul_le_sin (x := π / 2 * t ^ 2) (by have := sq_nonneg t; positivity)
        (by nlinarith)
      have e : 2 / π * (π / 2 * t ^ 2) = t ^ 2 := by field_simp
      linarith
  simp only [integral_pow] at h
  unfold fresnelSR
  linarith

theorem fresSDiv_real {r : ℝ} (hr : 0 < r) :
    fresSDiv r = ((fresnelSR r / r ^ 3 : ℝ) : ℂ) := by
  rw [fresSDiv_of_ne (ofReal_ne_zero.2 hr.ne'), fresnelS_ofReal']; push_cast; rfl

theorem fresCDiv_real {r : ℝ} (hr : 0 < r) :
    fresCDiv r = ((fresnelCR r / r : ℝ) : ℂ) := by
  rw [fresCDiv_of_ne (ofReal_ne_zero.2 hr.ne'), fresnelC_ofReal']; push_cast; rfl

theorem fresSDiv_zero : (fresSDiv 0).im = 0 ∧ 1 / 3 ≤ (fresSDiv 0).re :=
  re_im_zero_of_lim differentiable_fresSDiv.continuous.continuousAt fun r hr hr1 => by
    rw [fresSDiv_real hr, ofReal_im, ofReal_re, le_div_iff₀ (by positivity)]
    exact ⟨rfl, by linarith [fresnelSR_ge hr.le hr1.le]⟩

theorem fresSDiv_reflect (u : ℂ) : fresSDiv (I * conj u) = conj (fresSDiv u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [map_zero, mul_zero]
    exact (Complex.conj_eq_iff_im.2 fresSDiv_zero.1).symm
  have hv : I * conj u ≠ 0 := mul_ne_zero I_ne_zero ((map_ne_zero _).2 hu)
  have hu' : conj u ≠ 0 := (map_ne_zero _).2 hu
  rw [fresSDiv_of_ne hv, fresSDiv_of_ne hu, dlmf_7_4_6_S, fresnelS_conj, map_div₀, map_pow]
  field_simp
  linear_combination (-(starRingEnd ℂ) (fresnelS u)) * I_sq

theorem fresCDiv_bot {r : ℝ} (hr : 0 ≤ r) : 0 < (fresCDiv r).re ∧ (fresCDiv r).im = 0 := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h; simp [fresCDiv_zero]
  · rw [fresCDiv_real h, ofReal_re, ofReal_im]
    exact ⟨div_pos (fresnelR_pos h).1 h, rfl⟩

theorem fresSDiv_bot {r : ℝ} (hr : 0 ≤ r) : 0 < (fresSDiv r).re ∧ (fresSDiv r).im = 0 := by
  rcases eq_or_lt_of_le hr with h | h
  · subst h; rw [ofReal_zero]; exact ⟨by linarith [fresSDiv_zero.2], fresSDiv_zero.1⟩
  · rw [fresSDiv_real h, ofReal_re, ofReal_im]
    exact ⟨div_pos (fresnelR_pos h).2 (by positivity), rfl⟩

/-- Large enough sides satisfy `FresSide`. -/
theorem fresSide_eventually : ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ X, X₀ ≤ X → FresSide X := by
  obtain ⟨K, hK, hb⟩ := norm_eps_le
  refine ⟨max 200 (16 * K), by positivity, fun X hX => ⟨le_of_max_le_left hX, ?_⟩⟩
  intro z hz harg hXz
  have h1 : 1 ≤ ‖z‖ := by linarith [le_of_max_le_left hX]
  have h4 : 16 * K ≤ ‖z‖ ^ 4 := by
    have : ‖z‖ ≤ ‖z‖ ^ 4 := by
      calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
        _ ≤ ‖z‖ * ‖z‖ ^ 3 := by gcongr; exact one_le_pow₀ h1
        _ = ‖z‖ ^ 4 := by ring
    linarith [le_of_max_le_right hX]
  have hK' : K / ‖z‖ ^ 4 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨(hb z hz harg).1.trans hK', (hb z hz harg).2.trans hK'⟩

theorem exists_large_side (k : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, FresSide √(4 * N + k) := by
  obtain ⟨X₀, hX₀, h⟩ := fresSide_eventually
  refine ⟨⌈X₀ ^ 2⌉₊, fun N hN => h _ ?_⟩
  have hN' : X₀ ^ 2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have := Real.abs_le_sqrt (x := X₀) (y := 4 * N + k) (by
    have : (0 : ℝ) ≤ N := N.cast_nonneg; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  rwa [abs_of_nonneg hX₀] at this

/-- **Count for `C`**: for large `N`, `C(z)/z` has `2N` zeros (with multiplicity) in the open
square `(0, X)²`, `X² = 4N + 1`. -/
theorem fresnelC_count : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Z : Finset ℂ,
    (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 √(4 * N + 1) ∧ u.im ∈ Ioo 0 √(4 * N + 1)) ∧ fresCDiv u = 0) ∧
      (∀ u ∈ Z, analyticOrderAt fresCDiv u ≠ ⊤) ∧
      ((∑ u ∈ Z, (analyticOrderAt fresCDiv u).toNat : ℕ) : ℝ) = 2 * N := by
  obtain ⟨N₀, hN₀⟩ := exists_large_side 1
  refine ⟨N₀, fun N hN => ?_⟩
  have hS := hN₀ N hN
  push_cast at hS
  have hX2 : √(4 * N + 1) ^ 2 = 4 * N + 1 := Real.sq_sqrt (by positivity)
  refine fresnel_count hS (m := 1) differentiable_fresCDiv fresCDiv_reflect
    (fun r hr => fresCDiv_bot hr.1) (fun y hy => ?_) (by rw [hX2]; push_cast; ring)
  have hv : (√(4 * N + 1) : ℂ) + y * I ≠ 0 := right_mem_slitPlane hS.pos |> slitPlane_ne_zero
  rw [fresCDiv_of_ne hv, fresnelC_right (N := N) hX2, pow_one]
  rfl

/-- **Count for `S`**: for large `N`, `S(z)/z³` has `2N` zeros (with multiplicity) in the open
square `(0, X)²`, `X² = 4N + 2`. -/
theorem fresnelS_count : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ Z : Finset ℂ,
    (∀ u, u ∈ Z ↔ (u.re ∈ Ioo 0 √(4 * N + 2) ∧ u.im ∈ Ioo 0 √(4 * N + 2)) ∧ fresSDiv u = 0) ∧
      (∀ u ∈ Z, analyticOrderAt fresSDiv u ≠ ⊤) ∧
      ((∑ u ∈ Z, (analyticOrderAt fresSDiv u).toNat : ℕ) : ℝ) = 2 * N := by
  obtain ⟨N₀, hN₀⟩ := exists_large_side 2
  refine ⟨N₀, fun N hN => ?_⟩
  have hS := hN₀ N hN
  push_cast at hS
  have hX2 : √(4 * N + 2) ^ 2 = 4 * N + 2 := Real.sq_sqrt (by positivity)
  refine fresnel_count hS (m := 3) differentiable_fresSDiv fresSDiv_reflect
    (fun r hr => fresSDiv_bot hr.1) (fun y hy => ?_) (by rw [hX2]; push_cast; ring)
  have hv : (√(4 * N + 2) : ℂ) + y * I ≠ 0 := right_mem_slitPlane hS.pos |> slitPlane_ne_zero
  rw [fresSDiv_of_ne hv, fresnelS_right (N := N) hX2]
  rfl

end Azurite.DLMF
