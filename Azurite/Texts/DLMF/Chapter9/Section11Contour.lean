/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Cubic

@[expose] public section

/-!
# Contour deformation in the lower half-plane

`deform_lower`: for `h` holomorphic on the half-plane `ℜu + ℑu < ε` and real `a ≤ c < ε`,
`∫_0^∞ h(a + re^{−πi/3}) e^{−πi/3} dr = ∫_a^c h + (−i)∫_0^∞ h(c − iτ) dτ`, provided both ray
integrals converge and the horizontal connectors `ℑu = −H` tend to `0`. On each bounded piece the
contour lies in a ball inside the half-plane, where `h` has a primitive (Morera,
`DifferentiableOn.isExactOn_ball`).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace Azurite.DLMF

/-- Path integrals of a function with a primitive on a set containing the path. -/
theorem integral_path_eq_of_mem {h F : ℂ → ℂ} {S : Set ℂ} (hF : ∀ z ∈ S, HasDerivAt F (h z) z)
    (hh : ContinuousOn h S) {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : Continuous γ') {a b : ℝ} (hab : a ≤ b) (hS : ∀ t ∈ Icc a b, γ t ∈ S) :
    ∫ t in a..b, h (γ t) * γ' t = F (γ b) - F (γ a) := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (F ∘ γ) (h (γ t) * γ' t) t := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact (hF (γ t) (hS t ht)).comp t (hγ t)
  have hcont : ContinuousOn (fun t => h (γ t) * γ' t) (uIcc a b) := by
    refine ContinuousOn.mul ?_ hγ'.continuousOn
    rw [uIcc_of_le hab]
    exact hh.comp hc.continuousOn fun t ht => hS t ht
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

/-- The half-plane `ℜu + ℑu < ε`. -/
def lowerHalf (ε : ℝ) : Set ℂ := {u | u.re + u.im < ε}

theorem isOpen_lowerHalf (ε : ℝ) : IsOpen (lowerHalf ε) :=
  isOpen_lt (by fun_prop) continuous_const

/-- A ball inside `ℜu + ℑu < ε` containing every `u` with `ℜ(u − c) + ℑ(u − c) ≤ 0`,
`|u − c| ≤ L`. -/
theorem exists_ball_lowerHalf {c ε L : ℝ} (hc : c < ε) :
    ∃ z₀ ρ, ball z₀ ρ ⊆ lowerHalf ε ∧
      ∀ u : ℂ, (u - c).re + (u - c).im ≤ 0 → ‖u - c‖ ≤ L → u ∈ ball z₀ ρ := by
  set δ := ε - c
  have hδ : 0 < δ := by simp [δ]; linarith
  set D := L ^ 2 / (2 * δ) + 1
  have hD : 0 < D := by positivity
  have hLD : L ^ 2 < 2 * δ * D := by
    simp only [D]; field_simp; nlinarith [sq_nonneg L]
  refine ⟨c - D * (1 + I), (δ + 2 * D) / Real.sqrt 2, fun u hu => ?_, fun u hu1 hu2 => ?_⟩
  · -- `ℜw + ℑw ≤ √2‖w‖`
    have hw := mem_ball.1 hu
    rw [dist_eq_norm] at hw
    set w := u - (c - D * (1 + I))
    have h2 : w.re + w.im ≤ Real.sqrt 2 * ‖w‖ := by
      have := Complex.abs_re_le_norm w
      have h3 : (w.re + w.im) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg (w.re - w.im)]
      have h4 : |w.re + w.im| ≤ Real.sqrt 2 * ‖w‖ := by
        rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul (by norm_num)]
        exact Real.abs_le_sqrt h3
      exact (le_abs_self _).trans h4
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have h5 : Real.sqrt 2 * ‖w‖ < δ + 2 * D := by
      rw [lt_div_iff₀ hs2] at hw; linarith
    have hu' : u = w + (c - D * (1 + I)) := by simp [w]
    show u.re + u.im < ε
    rw [hu']
    simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      one_re, one_im]
    simp only [δ] at h5
    nlinarith
  · rw [mem_ball, dist_eq_norm]
    set w := u - c
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have e : u - (c - D * (1 + I)) = w + D * (1 + I) := by simp [w]; ring
    rw [e, lt_div_iff₀ hs2]
    have hsq : ‖w + D * (1 + I)‖ ^ 2 = ‖w‖ ^ 2 + 2 * D * (w.re + w.im) + 2 * D ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
      ring
    have h1 : ‖w + D * (1 + I)‖ ^ 2 < ((δ + 2 * D) / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), hsq]
      have := mul_nonpos_iff.2 (Or.inl ⟨hD.le, hu1⟩)
      nlinarith [norm_nonneg w, sq_nonneg (‖w‖), mul_le_mul hu2 hu2 (norm_nonneg w)
        ((norm_nonneg w).trans hu2)]
    have h2 := (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity)
      (by norm_num : (2 : ℕ) ≠ 0)).1 h1
    rw [lt_div_iff₀ hs2] at h2
    linarith [mul_comm (‖w + D * (1 + I)‖) (Real.sqrt 2)]

/-- `ω = e^{−πi/3} = 1/2 − (√3/2)i`. -/
noncomputable def lowerOmega : ℂ := 1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I

theorem lowerOmega_re : lowerOmega.re = 1 / 2 := by simp [lowerOmega]
theorem lowerOmega_im : lowerOmega.im = -(Real.sqrt 3 / 2) := by simp [lowerOmega]

theorem norm_lowerOmega : ‖lowerOmega‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, lowerOmega_re, lowerOmega_im]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [show 1 / 2 * (1 / 2) + -(√3 / 2) * -(√3 / 2) = (1 : ℝ) by nlinarith, Real.sqrt_one]

theorem lowerOmega_eq : lowerOmega = cexp (-(π * I / 3)) := by
  rw [show -(π * I / 3) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three, lowerOmega]
  push_cast
  ring

/-- **Deformation** of the ray `a + rω` to `[a, c]` followed by the vertical half-line `c − iτ`. -/
theorem deform_lower {h : ℂ → ℂ} {a c ε : ℝ} (hac : a ≤ c) (hc : c < ε)
    (hd : DifferentiableOn ℂ h (lowerHalf ε))
    (hray : IntegrableOn (fun r : ℝ => h (a + r * lowerOmega)) (Ioi 0))
    (hvert : IntegrableOn (fun τ : ℝ => h (c - τ * I)) (Ioi 0))
    (hconn : Tendsto (fun H : ℝ => ∫ σ in c..(a + H / Real.sqrt 3), h (σ - H * I)) atTop (𝓝 0)) :
    (∫ r in Ioi (0 : ℝ), h (a + r * lowerOmega)) * lowerOmega =
      (∫ s in a..c, h s) - I * ∫ τ in Ioi (0 : ℝ), h (c - τ * I) := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hs3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs31 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- the identity for each large `H`
  have key : ∀ H : ℝ, (c - a) * Real.sqrt 3 ≤ H →
      (∫ r in (0 : ℝ)..(2 * H / Real.sqrt 3), h (a + r * lowerOmega) * lowerOmega) =
        (∫ s in a..c, h s) + (∫ τ in (0 : ℝ)..H, h (c - τ * I) * (-I)) +
          ∫ σ in c..(a + H / Real.sqrt 3), h (σ - H * I) := by
    intro H hH
    have hH0 : 0 ≤ H := le_trans (mul_nonneg (by linarith) hs3.le) hH
    have hcH : c ≤ a + H / Real.sqrt 3 := by
      have : c - a ≤ H / Real.sqrt 3 := by rw [le_div_iff₀ hs3]; linarith
      linarith
    obtain ⟨z₀, ρ, hsub, hmem⟩ := exists_ball_lowerHalf (L := (c - a) + 4 * H) hc
    obtain ⟨F, hF⟩ := (hd.mono hsub).isExactOn_ball
    have hcont : ContinuousOn h (ball z₀ ρ) := (hd.mono hsub).continuousOn
    have hR : 2 * H / Real.sqrt 3 ≤ 2 * H := by
      rw [div_le_iff₀ hs3]; nlinarith
    -- the four paths lie in the ball
    have m1 : ∀ r ∈ Icc (0 : ℝ) (2 * H / Real.sqrt 3), (a : ℂ) + r * lowerOmega ∈ ball z₀ ρ := by
      intro r hr
      refine hmem _ ?_ ?_
      · simp [lowerOmega]; nlinarith [hr.1]
      · calc ‖(a : ℂ) + r * lowerOmega - c‖ ≤ ‖((a - c : ℝ) : ℂ)‖ + ‖(r : ℂ) * lowerOmega‖ := by
              rw [show (a : ℂ) + r * lowerOmega - c = ((a - c : ℝ) : ℂ) + r * lowerOmega by
                push_cast; ring]; exact norm_add_le _ _
          _ ≤ (c - a) + 2 * H := by
              rw [norm_mul, norm_lowerOmega, norm_real, norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_nonneg hr.1]
              linarith [hr.2]
          _ ≤ _ := by linarith
    have m2 : ∀ s ∈ Icc a c, ((s : ℝ) : ℂ) ∈ ball z₀ ρ := by
      intro s hs
      refine hmem _ ?_ ?_
      · simp; linarith [hs.2]
      · rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hs.2])]
        linarith [hs.1]
    have m3 : ∀ τ ∈ Icc (0 : ℝ) H, (c : ℂ) - τ * I ∈ ball z₀ ρ := by
      intro τ hτ
      refine hmem _ ?_ ?_
      · simp; linarith [hτ.1]
      · rw [show (c : ℂ) - τ * I - c = -(τ * I) by ring, norm_neg, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
        linarith [hτ.2]
    have m4 : ∀ σ ∈ Icc c (a + H / Real.sqrt 3), (σ : ℂ) - H * I ∈ ball z₀ ρ := by
      intro σ hσ
      have hHs : H / Real.sqrt 3 ≤ H := by rw [div_le_iff₀ hs3]; nlinarith
      refine hmem _ ?_ ?_
      · simp; linarith [hσ.2]
      · calc ‖(σ : ℂ) - H * I - c‖ ≤ ‖((σ - c : ℝ) : ℂ)‖ + ‖(H : ℂ) * I‖ := by
              rw [show (σ : ℂ) - H * I - c = ((σ - c : ℝ) : ℂ) - H * I by push_cast; ring]
              exact norm_sub_le _ _
          _ ≤ _ := by
              rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.1]), norm_mul,
                norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hH0]
              linarith [hσ.2]
    have hof : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
      (hasDerivAt_id t).ofReal_comp
    have p1 := integral_path_eq_of_mem hF hcont (γ := fun r : ℝ => (a : ℂ) + r * lowerOmega)
      (γ' := fun _ => lowerOmega) (fun r => by
        simpa using ((hof r).mul_const lowerOmega).const_add (a : ℂ))
      continuous_const (by positivity) m1
    have p2 := integral_path_eq_of_mem hF hcont (γ := fun s : ℝ => ((s : ℝ) : ℂ))
      (γ' := fun _ => 1) hof continuous_const hac m2
    have p3 := integral_path_eq_of_mem hF hcont (γ := fun τ : ℝ => (c : ℂ) - τ * I)
      (γ' := fun _ => -I) (fun τ => by
        simpa using (((hof τ).mul_const I).const_sub (c : ℂ)))
      continuous_const hH0 m3
    have p4 := integral_path_eq_of_mem hF hcont (γ := fun σ : ℝ => (σ : ℂ) - H * I)
      (γ' := fun _ => 1) (fun σ => by simpa using (hof σ).sub_const ((H : ℂ) * I))
      continuous_const hcH m4
    simp only [mul_one] at p2 p4
    rw [p1, p2, p3, p4]
    have e : (a : ℂ) + ((2 * H / Real.sqrt 3 : ℝ) : ℂ) * lowerOmega =
        ((a + H / Real.sqrt 3 : ℝ) : ℂ) - H * I := by
      apply Complex.ext <;> simp [lowerOmega] <;> field_simp
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero]
    rw [e]
    ring
  -- limits
  have tR : Tendsto (fun H : ℝ => 2 * H / Real.sqrt 3) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hs3
  have l1 := ((intervalIntegral_tendsto_integral_Ioi 0 hray tR).mul_const lowerOmega)
  have l2 := (intervalIntegral_tendsto_integral_Ioi 0 hvert tendsto_id).mul_const (-I)
  have l3 := ((tendsto_const_nhds (x := ∫ s in a..c, h s)).add l2).add hconn
  rw [add_zero] at l3
  have l1' : Tendsto (fun H : ℝ => ∫ r in (0 : ℝ)..(2 * H / Real.sqrt 3),
      h (a + r * lowerOmega) * lowerOmega) atTop
      (𝓝 ((∫ r in Ioi (0 : ℝ), h (a + r * lowerOmega)) * lowerOmega)) :=
    l1.congr fun H => (intervalIntegral.integral_mul_const _ _).symm
  have l3' : Tendsto (fun H : ℝ => (∫ s in a..c, h s) + (∫ τ in (0 : ℝ)..H, h (c - τ * I) * (-I)) +
      ∫ σ in c..(a + H / Real.sqrt 3), h (σ - H * I)) atTop
      (𝓝 ((∫ s in a..c, h s) + (∫ τ in Ioi (0 : ℝ), h (c - τ * I)) * (-I))) :=
    l3.congr fun H => by rw [intervalIntegral.integral_mul_const]; rfl
  have := tendsto_nhds_unique l1' (l3'.congr' (by
    filter_upwards [eventually_ge_atTop ((c - a) * Real.sqrt 3)] with H hH
    exact (key H hH).symm))
  rw [this]
  ring

end Azurite.DLMF
