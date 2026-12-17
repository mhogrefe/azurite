/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section3

@[expose] public section

/-!
# DLMF §9.9(i): where the complex zeros of `Bi` and `Bi′` lie

The non-real zeros of `Bi` and `Bi′` lie in the sectors `π/3 < |ph z| < π/2`.

Along a ray `z = re^{iα}` let `a(r) = f(re^{iα})`, `b(r) = f′(re^{iα})` for a solution of `f″ = zf`.
Then `(e^{iβ}e^{iα} b ā)′ = e^{i(3α+β)} r|a|² + e^{iβ}|b|²` and `(e^{iβ} a b̄)′ = e^{i(α+β)}|b|² +
e^{i(β−2α)} r|a|²`, so the imaginary parts are nondecreasing in `r ≥ 0` when the two sines are
nonnegative. A zero of `a` (resp. `b`) forces the imaginary part to vanish, which a positive value at
`r = 0` excludes; on the ray `ph z = π/2` the value at `0` vanishes and we use the strict increase near
`r = 0` instead.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Derivatives along a ray -/

theorem hasDerivAt_ray {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z) (c : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => F (r * c)) (c * F' (r * c)) r := by
  have h := (hF ((r : ℂ) * c)).comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).mul_const c)
  simpa [mul_comm] using h.comp_ofReal

theorem hasDerivAt_conj_ray {g : ℝ → ℂ} {g' : ℂ} {r : ℝ} (h : HasDerivAt g g' r) :
    HasDerivAt (fun r => conj (g r)) (conj g') r :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r h

theorem hasDerivAt_im {P : ℝ → ℂ} {P' : ℂ} {r : ℝ} (h : HasDerivAt P P' r) :
    HasDerivAt (fun r => (P r).im) P'.im r :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h

theorem im_cexp_mul_ofReal (θ x : ℝ) : (cexp (θ * I) * (x : ℂ)).im = Real.sin θ * x := by
  rw [mul_comm, im_ofReal_mul, exp_ofReal_mul_I_im]; ring

/-- `Im(e^{iβ} c b ā)` along the ray `z = rc`, `c = e^{iα}`, for `f″ = zf`. -/
theorem hasDerivAt_ray_wronski {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) (α β r : ℝ) :
    HasDerivAt (fun r : ℝ => (cexp ((α + β : ℝ) * I) * F' (r * cexp (α * I)) *
      conj (F (r * cexp (α * I)))).im)
      (Real.sin (3 * α + β) * r * Complex.normSq (F (r * cexp (α * I))) +
        Real.sin β * Complex.normSq (F' (r * cexp (α * I)))) r := by
  set c := cexp (α * I) with hc
  have ha := hasDerivAt_ray hF c r
  have hb := hasDerivAt_ray hF' c r
  have h := hasDerivAt_im (((hb.const_mul (cexp ((α + β : ℝ) * I))).mul
    (hasDerivAt_conj_ray ha)))
  convert h using 1
  have hcc : conj c * c = 1 := by
    rw [hc, ← exp_conj, ← exp_add]; simp [conj_ofReal]
  have e : cexp ((α + β : ℝ) * I) * (c * ((r : ℂ) * c * F (r * c))) * conj (F (r * c)) +
      cexp ((α + β : ℝ) * I) * F' (r * c) * conj (c * F' (r * c)) =
      cexp ((3 * α + β : ℝ) * I) * ((r * Complex.normSq (F (r * c)) : ℝ) : ℂ) +
        cexp (β * I) * ((Complex.normSq (F' (r * c)) : ℝ) : ℂ) := by
    rw [map_mul, ofReal_mul, ← mul_conj, ← mul_conj]
    have e1 : cexp ((3 * α + β : ℝ) * I) = cexp ((α + β : ℝ) * I) * c * c := by
      rw [hc, ← exp_add, ← exp_add]; push_cast; ring_nf
    have e2 : cexp (β * I) = cexp ((α + β : ℝ) * I) * conj c := by
      rw [hc, ← exp_conj, ← exp_add]; simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring_nf
    rw [e1, e2]; ring
  rw [e, add_im, im_cexp_mul_ofReal, im_cexp_mul_ofReal]; ring

/-- `Im(e^{iβ} a b̄)` along the ray `z = rc`, `c = e^{iα}`, for `f″ = zf`. -/
theorem hasDerivAt_ray_wronski' {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) (α β r : ℝ) :
    HasDerivAt (fun r : ℝ => (cexp (β * I) * F (r * cexp (α * I)) *
      conj (F' (r * cexp (α * I)))).im)
      (Real.sin (α + β) * Complex.normSq (F' (r * cexp (α * I))) +
        Real.sin (β - 2 * α) * r * Complex.normSq (F (r * cexp (α * I)))) r := by
  set c := cexp (α * I) with hc
  have ha := hasDerivAt_ray hF c r
  have hb := hasDerivAt_ray hF' c r
  have h := hasDerivAt_im (((ha.const_mul (cexp (β * I))).mul (hasDerivAt_conj_ray hb)))
  convert h using 1
  have e : cexp (β * I) * (c * F' (r * c)) * conj (F' (r * c)) +
      cexp (β * I) * F (r * c) * conj (c * ((r : ℂ) * c * F (r * c))) =
      cexp ((α + β : ℝ) * I) * ((Complex.normSq (F' (r * c)) : ℝ) : ℂ) +
        cexp ((β - 2 * α : ℝ) * I) * ((r * Complex.normSq (F (r * c)) : ℝ) : ℂ) := by
    rw [map_mul, map_mul, map_mul, conj_ofReal, ofReal_mul, ← mul_conj, ← mul_conj]
    have e1 : cexp ((α + β : ℝ) * I) = cexp (β * I) * c := by
      rw [hc, ← exp_add]; push_cast; ring_nf
    have e2 : cexp ((β - 2 * α : ℝ) * I) = cexp (β * I) * conj c * conj c := by
      rw [hc, ← exp_conj, ← exp_add, ← exp_add]
      simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring_nf
    rw [e1, e2]; ring
  rw [e, add_im, im_cexp_mul_ofReal, im_cexp_mul_ofReal]; ring

/-! ### Monotonicity -/

theorem monotoneOn_of_hasDerivAt_nonneg' {φ φ' : ℝ → ℝ} (h : ∀ r, HasDerivAt φ (φ' r) r)
    (h0 : ∀ r, 0 ≤ r → 0 ≤ φ' r) : MonotoneOn φ (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun r _ => (h r).continuousAt.continuousWithinAt)
    (fun r _ => (h r).differentiableAt.differentiableWithinAt)
    (fun r hr => by
      rw [interior_Ici] at hr
      rw [(h r).deriv]; exact h0 r (le_of_lt hr))

/-- Positive derivative at `0` and `φ(0) = 0`: `φ > 0` just to the right of `0`. -/
theorem exists_pos_of_hasDerivAt_pos {φ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt φ d 0) (hd : 0 < d)
    (h0 : φ 0 = 0) : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, 0 < φ s := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx))
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope φ 0 s := hs.eventually (lt_mem_nhds hd)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and self_mem_nhdsWithin)
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hsub hs
  rw [slope_def_field, h0, sub_zero, sub_zero] at h1
  exact (div_pos_iff_of_pos_right (show (0 : ℝ) < s from h2)).1 h1

/-! ### The ray criteria -/

/-- If `Im(e^{i(α+β)} F′(0) conj F(0)) > 0` with `sin(3α+β), sin β ≥ 0`, then `F ≠ 0` on the ray. -/
theorem ray_ne_zero {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) {α β : ℝ} (h3 : 0 ≤ Real.sin (3 * α + β))
    (hβ : 0 ≤ Real.sin β) (h0 : 0 < (cexp ((α + β : ℝ) * I) * F' 0 * conj (F 0)).im) {r : ℝ}
    (hr : 0 ≤ r) : F (r * cexp (α * I)) ≠ 0 := by
  intro hz
  have hm := monotoneOn_of_hasDerivAt_nonneg' (hasDerivAt_ray_wronski hF hF' α β)
    (fun r hr => add_nonneg (mul_nonneg (mul_nonneg h3 hr) (normSq_nonneg _))
      (mul_nonneg hβ (normSq_nonneg _))) (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show r ∈ Ici 0 from hr) hr
  simp only [ofReal_zero, zero_mul, hz, map_zero, mul_zero, zero_im] at hm
  linarith

/-- The same with `Im(e^{iβ} F(0) conj F′(0)) > 0` and `sin(α+β), sin(β−2α) ≥ 0`, for `F′`. -/
theorem ray_ne_zero' {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) {α β : ℝ} (h1 : 0 ≤ Real.sin (α + β))
    (h2 : 0 ≤ Real.sin (β - 2 * α)) (h0 : 0 < (cexp (β * I) * F 0 * conj (F' 0)).im) {r : ℝ}
    (hr : 0 ≤ r) : F' (r * cexp (α * I)) ≠ 0 := by
  intro hz
  have hm := monotoneOn_of_hasDerivAt_nonneg' (hasDerivAt_ray_wronski' hF hF' α β)
    (fun r hr => add_nonneg (mul_nonneg h1 (normSq_nonneg _))
      (mul_nonneg (mul_nonneg h2 hr) (normSq_nonneg _))) (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show r ∈ Ici 0 from hr) hr
  simp only [ofReal_zero, zero_mul, hz, map_zero, mul_zero, zero_im] at hm
  linarith

/-- Borderline version: value `0` at `r = 0`, strict growth from `sin β > 0`, `F′(0) ≠ 0`. -/
theorem ray_ne_zero_strict {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) {α β : ℝ} (h3 : 0 ≤ Real.sin (3 * α + β))
    (hβ : 0 < Real.sin β) (hF'0 : F' 0 ≠ 0)
    (h0 : (cexp ((α + β : ℝ) * I) * F' 0 * conj (F 0)).im = 0) {r : ℝ}
    (hr : 0 < r) : F (r * cexp (α * I)) ≠ 0 := by
  intro hz
  have hd := hasDerivAt_ray_wronski hF hF' α β
  have hm := monotoneOn_of_hasDerivAt_nonneg' hd
    (fun r hr => add_nonneg (mul_nonneg (mul_nonneg h3 hr) (normSq_nonneg _))
      (mul_nonneg hβ.le (normSq_nonneg _)))
  have hd0 := hd 0
  simp only [ofReal_zero, zero_mul, mul_zero, zero_add] at hd0
  obtain ⟨ε, hε, hpos⟩ := exists_pos_of_hasDerivAt_pos hd0
    (mul_pos hβ (Complex.normSq_pos.2 hF'0)) (by simpa using h0)
  set s := min (r / 2) (ε / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s ≤ r := (min_le_left _ _).trans (by linarith)
  have h1 := hpos s ⟨hs0, (min_le_right _ _).trans_lt (by linarith)⟩
  have h2 := hm (show s ∈ Ici 0 from hs0.le) (show r ∈ Ici 0 from hr.le) hsr
  simp only [hz, map_zero, mul_zero, zero_im] at h2
  linarith

/-- Borderline version for `F′`. -/
theorem ray_ne_zero_strict' {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z)
    (hF' : ∀ z, HasDerivAt F' (z * F z) z) {α β : ℝ} (h1 : 0 < Real.sin (α + β))
    (h2 : 0 ≤ Real.sin (β - 2 * α)) (hF'0 : F' 0 ≠ 0)
    (h0 : (cexp (β * I) * F 0 * conj (F' 0)).im = 0) {r : ℝ}
    (hr : 0 < r) : F' (r * cexp (α * I)) ≠ 0 := by
  intro hz
  have hd := hasDerivAt_ray_wronski' hF hF' α β
  have hm := monotoneOn_of_hasDerivAt_nonneg' hd
    (fun r hr => add_nonneg (mul_nonneg h1.le (normSq_nonneg _))
      (mul_nonneg (mul_nonneg h2 hr) (normSq_nonneg _)))
  have hd0 := hd 0
  simp only [ofReal_zero, zero_mul, mul_zero, add_zero] at hd0
  obtain ⟨ε, hε, hpos⟩ := exists_pos_of_hasDerivAt_pos hd0
    (mul_pos h1 (Complex.normSq_pos.2 hF'0)) (by simpa using h0)
  set s := min (r / 2) (ε / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s ≤ r := (min_le_left _ _).trans (by linarith)
  have h1 := hpos s ⟨hs0, (min_le_right _ _).trans_lt (by linarith)⟩
  have h2 := hm (show s ∈ Ici 0 from hs0.le) (show r ∈ Ici 0 from hr.le) hsr
  simp only [hz, map_zero, mul_zero, zero_im] at h2
  linarith

/-! ### `Bi` and `Bi′` -/

theorem airyBi_zero_eq : airyBi 0 = ((Real.sqrt 3 * Airy.c₁ : ℝ) : ℂ) := by
  simp [airyBi, airyF_zero, airyG_zero]

theorem airyBiD_zero_eq : airyBiD 0 = ((Real.sqrt 3 * Airy.c₂ : ℝ) : ℂ) := by
  simp [airyBiD, airyFD_zero, airyGD_zero]

theorem airy_bb_pos : 0 < (Real.sqrt 3 * Airy.c₂) * (Real.sqrt 3 * Airy.c₁) := by
  have := Airy.c₁_pos; have := Airy.c₂_pos
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  positivity

theorem im_init (θ a b : ℝ) : (cexp (θ * I) * (a : ℂ) * conj (b : ℂ)).im = Real.sin θ * (a * b) := by
  rw [conj_ofReal, mul_assoc, ← ofReal_mul, im_cexp_mul_ofReal]

theorem airyBiD_zero_ne : airyBiD 0 ≠ 0 := by
  rw [airyBiD_zero_eq, ofReal_ne_zero]
  exact (mul_pos (Real.sqrt_pos.2 (by norm_num)) Airy.c₂_pos).ne'

theorem sin_nonneg_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ Real.sin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi h0 h1

theorem sin_nonneg_of_mem' {x : ℝ} (h0 : 2 * π ≤ x) (h1 : x ≤ 3 * π) : 0 ≤ Real.sin x := by
  rw [← Real.sin_sub_two_pi]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

theorem sin_pos_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- `Bi(re^{iα}) ≠ 0` for `r ≥ 0` (`r > 0` when `α = π/2`) unless `π/3 < α < π/2`. -/
theorem airyBi_ray_ne_zero {α r : ℝ} (hα : 0 < α ∧ α ≤ π / 3 ∨ π / 2 ≤ α ∧ α < π) (hr : 0 < r) :
    airyBi (r * cexp (α * I)) ≠ 0 := by
  have hp := Real.pi_pos
  have hb := airy_bb_pos
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ray_ne_zero (β := 0) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ (by simp) ?_ hr.le
    · rw [add_zero]; exact sin_nonneg_of_mem (by linarith) (by linarith)
    · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init, add_zero]
      exact mul_pos (sin_pos_of_mem_Ioo h1 (by linarith)) hb
  rcases h1.lt_or_eq with h1 | h1
  · rcases le_or_gt α (2 * π / 3) with h3 | h3
    · refine ray_ne_zero (β := 2 * π - 3 * α) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_ ?_ hr.le
      · rw [show 3 * α + (2 * π - 3 * α) = 2 * π by ring, Real.sin_two_pi]
      · exact sin_nonneg_of_mem (by linarith) (by linarith)
      · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init]
        refine mul_pos ?_ hb
        rw [show α + (2 * π - 3 * α) = -(2 * α - π) + π by ring, Real.sin_add_pi, Real.sin_neg,
          neg_neg]
        exact sin_pos_of_mem_Ioo (by linarith) (by linarith)
    · refine ray_ne_zero (β := 0) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ (by simp) ?_ hr.le
      · rw [add_zero]; exact sin_nonneg_of_mem' (by linarith) (by linarith)
      · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init, add_zero]
        exact mul_pos (sin_pos_of_mem_Ioo (by linarith) h2) hb
  · subst h1
    refine ray_ne_zero_strict (β := π / 2) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_
      airyBiD_zero_ne ?_ hr
    · rw [show 3 * (π / 2) + π / 2 = 2 * π by ring, Real.sin_two_pi]
    · rw [Real.sin_pi_div_two]; norm_num
    · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init, show π / 2 + π / 2 = π by ring, Real.sin_pi,
        zero_mul]

/-- `Bi′(re^{iα}) ≠ 0` for `r > 0` unless `π/3 < α < π/2`. -/
theorem airyBiD_ray_ne_zero {α r : ℝ} (hα : 0 < α ∧ α ≤ π / 3 ∨ π / 2 ≤ α ∧ α < π) (hr : 0 < r) :
    airyBiD (r * cexp (α * I)) ≠ 0 := by
  have hp := Real.pi_pos
  have hb : 0 < (Real.sqrt 3 * Airy.c₁) * (Real.sqrt 3 * Airy.c₂) := by rw [mul_comm]; exact airy_bb_pos
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ray_ne_zero' (β := 2 * α) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_ ?_ hr.le
    · rw [show α + 2 * α = 3 * α by ring]; exact sin_nonneg_of_mem (by linarith) (by linarith)
    · rw [sub_self, Real.sin_zero]
    · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init]
      exact mul_pos (sin_pos_of_mem_Ioo (by linarith) (by linarith)) hb
  rcases h1.lt_or_eq with h1 | h1
  · rcases le_or_gt α (2 * π / 3) with h3 | h3
    · refine ray_ne_zero' (β := 2 * α - π) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_ ?_ hr.le
      · rw [show α + (2 * α - π) = -(2 * π - 3 * α) + π by ring, Real.sin_add_pi, Real.sin_neg,
          neg_neg]
        exact sin_nonneg_of_mem (by linarith) (by linarith)
      · rw [show 2 * α - π - 2 * α = -π by ring, Real.sin_neg, Real.sin_pi, neg_zero]
      · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init]
        exact mul_pos (sin_pos_of_mem_Ioo (by linarith) (by linarith)) hb
    · refine ray_ne_zero' (β := π - α) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_ ?_ hr.le
      · rw [show α + (π - α) = π by ring, Real.sin_pi]
      · rw [show π - α - 2 * α = π - 3 * α by ring, Real.sin_pi_sub]
        exact sin_nonneg_of_mem' (by linarith) (by linarith)
      · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init, Real.sin_pi_sub]
        exact mul_pos (sin_pos_of_mem_Ioo (by linarith) h2) hb
  · subst h1
    refine ray_ne_zero_strict' (β := 0) hasDerivAt_airyBi hasDerivAt_airyBiD ?_ ?_
      airyBiD_zero_ne ?_ hr
    · rw [add_zero, Real.sin_pi_div_two]; norm_num
    · rw [show (0 : ℝ) - 2 * (π / 2) = -π by ring, Real.sin_neg, Real.sin_pi, neg_zero]
    · rw [airyBi_zero_eq, airyBiD_zero_eq, im_init, Real.sin_zero, zero_mul]

theorem ray_form {z : ℂ} : z = (‖z‖ : ℂ) * cexp (arg z * I) := (norm_mul_exp_arg_mul_I z).symm

theorem arg_mem_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hz.le) fun h => ?_, lt_of_le_of_ne (arg_le_pi z)
    fun h => ?_⟩
  · have := (arg_eq_zero_iff.1 h.symm).2; linarith
  · have := (arg_eq_pi_iff.1 h).2; linarith

/-- **§9.9(i)**: a zero of `Bi` in the upper half-plane has `π/3 < ph z < π/2`. -/
theorem airyBi_zero_arg {z : ℂ} (hz : 0 < z.im) (h : airyBi z = 0) :
    π / 3 < arg z ∧ arg z < π / 2 := by
  have h0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  obtain ⟨ha1, ha2⟩ := arg_mem_of_im_pos hz
  by_contra hc
  have hα : 0 < arg z ∧ arg z ≤ π / 3 ∨ π / 2 ≤ arg z ∧ arg z < π := by
    rcases le_or_gt (arg z) (π / 3) with h1 | h1
    · exact Or.inl ⟨ha1, h1⟩
    · exact Or.inr ⟨by by_contra h2; push Not at h2; exact hc ⟨h1, h2⟩, ha2⟩
  exact airyBi_ray_ne_zero hα (norm_pos_iff.2 h0) (ray_form (z := z) ▸ h)

/-- **§9.9(i)**: a zero of `Bi′` in the upper half-plane has `π/3 < ph z < π/2`. -/
theorem airyBiD_zero_arg {z : ℂ} (hz : 0 < z.im) (h : airyBiD z = 0) :
    π / 3 < arg z ∧ arg z < π / 2 := by
  have h0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  obtain ⟨ha1, ha2⟩ := arg_mem_of_im_pos hz
  by_contra hc
  have hα : 0 < arg z ∧ arg z ≤ π / 3 ∨ π / 2 ≤ arg z ∧ arg z < π := by
    rcases le_or_gt (arg z) (π / 3) with h1 | h1
    · exact Or.inl ⟨ha1, h1⟩
    · exact Or.inr ⟨by by_contra h2; push Not at h2; exact hc ⟨h1, h2⟩, ha2⟩
  exact airyBiD_ray_ne_zero hα (norm_pos_iff.2 h0) (ray_form (z := z) ▸ h)

/-- **§9.9(i)**: every non-real zero of `Bi` lies in `π/3 < |ph z| < π/2`. -/
theorem airyBi_zero_abs_arg {z : ℂ} (hz : z.im ≠ 0) (h : airyBi z = 0) :
    π / 3 < |arg z| ∧ |arg z| < π / 2 := by
  rcases hz.lt_or_gt with hz | hz
  · have hc : 0 < (conj z).im := by simpa using hz
    have h' : airyBi (conj z) = 0 := by rw [airyBi_conj, h, map_zero]
    have := airyBi_zero_arg hc h'
    have hne : arg z ≠ π := fun h => by have := (arg_eq_pi_iff.1 h).2; linarith
    have harg : arg (conj z) = -arg z := by rw [arg_conj]; simp [hne]
    rw [harg] at this
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (arg_mem_of_im_pos hz).1]; exact airyBi_zero_arg hz h

/-- **§9.9(i)**: every non-real zero of `Bi′` lies in `π/3 < |ph z| < π/2`. -/
theorem airyBiD_zero_abs_arg {z : ℂ} (hz : z.im ≠ 0) (h : airyBiD z = 0) :
    π / 3 < |arg z| ∧ |arg z| < π / 2 := by
  rcases hz.lt_or_gt with hz | hz
  · have hc : 0 < (conj z).im := by simpa using hz
    have h' : airyBiD (conj z) = 0 := by rw [airyBiD_conj, h, map_zero]
    have := airyBiD_zero_arg hc h'
    have hne : arg z ≠ π := fun h => by have := (arg_eq_pi_iff.1 h).2; linarith
    have harg : arg (conj z) = -arg z := by rw [arg_conj]; simp [hne]
    rw [harg] at this
    rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (arg_mem_of_im_pos hz).1]; exact airyBiD_zero_arg hz h

end Azurite.DLMF
