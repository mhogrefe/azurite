/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.StripLines
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The ends of the strip and the Beta relation

`docs/schneider_beta_plan.md`, F3.  For `α + β < 0` the integrand decays exponentially at
`±i∞`, so the primitive has limits there.

* `norm_uF_vl_sub_le`, `norm_uF_hl_sub_le`: increments along vertical and horizontal lines.
* **`exists_end`**: `uF α β (t + iy) → L` as `y → +∞`, uniformly in `t`, exponentially fast.
* **`exists_strip_constants`**: with `a = (α+1)/2`, `b = (β+1)/2` there are `L ∈ ℂ` and reals
  `B > 0`, `B'` with `uF (π/2) = B`, `L − B = −e^{−iπb}B'` and

    `B'·sin π(a+b) = B·sin πa`.

  (`B = B(a, b)`, `B' = B(b, 1−a−b)`; the relation is the reflection formula, obtained here from
  the two gluing relations at `y → ∞` and the symmetry under conjugation — no Gamma function.)
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory Filter
open scoped Real Topology

section Ends

variable {α β : ℝ}

theorem norm_sF_vl_le (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 0) (t : ℝ) {y : ℝ}
    (hy : 1 ≤ y) : ‖sF α β (vl t y)‖ ≤ 32 * Real.exp ((α + β) * y) := by
  have := norm_sF_le_exp hα hβ hαβ (φ := vl t y) (by rw [vl_im]; exact hy.trans (le_abs_self y))
  rwa [vl_im, abs_of_nonneg (by linarith)] at this

/-- Increments along vertical lines. -/
theorem norm_uF_vl_sub_le (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαβ : α + β < 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (π / 2)) {y₁ y₂ : ℝ} (h1 : 1 ≤ y₁) (h12 : y₁ ≤ y₂) :
    ‖uF α β (vl t y₂) - uF α β (vl t y₁)‖ ≤ 32 / (-(α + β)) * Real.exp ((α + β) * y₁) := by
  have hδ : 0 < -(α + β) := by linarith
  have hd : ∀ y, 1 ≤ y → HasDerivAt (fun y : ℝ => uF α β (vl t y) - uF α β (vl t y₁))
      (I * sF α β (vl t y)) y := fun y hy =>
    (hasDerivAt_uF_vl α β (vl_mem_Sdom ht (by linarith))).sub_const _
  have hB : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => 32 / (-(α + β)) * (Real.exp ((α + β) * y₁) - Real.exp ((α + β) * y)))
      (32 * Real.exp ((α + β) * y)) y := by
    intro y
    have hne : α + β ≠ 0 := hαβ.ne
    have h0 : HasDerivAt (fun y : ℝ => (α + β) * y) (α + β) y := by
      simpa using (hasDerivAt_id y).const_mul (α + β)
    have h := (h0.exp.const_sub (Real.exp ((α + β) * y₁))).const_mul (32 / (-(α + β)))
    convert h using 1
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun y : ℝ => uF α β (vl t y) - uF α β (vl t y₁)) (a := y₁) (b := y₂)
    (fun y hy => (hd y (h1.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (h1.trans hy.1)).hasDerivWithinAt)
    (B := fun y : ℝ => 32 / (-(α + β)) * (Real.exp ((α + β) * y₁) - Real.exp ((α + β) * y)))
    (by simp) hB
    (fun y hy => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_sF_vl_le hα hβ hαβ.le t (h1.trans hy.1))
    (right_mem_Icc.mpr h12)
  refine key.trans ?_
  have h2 : 0 < 32 / (-(α + β)) := by positivity
  have h3 := Real.exp_pos ((α + β) * y₂)
  nlinarith

/-- Increments along horizontal lines. -/
theorem norm_uF_hl_sub_le (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) (π / 2)) (ht₂ : t₂ ∈ Icc (0 : ℝ) (π / 2)) {y : ℝ} (hy : 1 ≤ y) :
    ‖uF α β (vl t₂ y) - uF α β (vl t₁ y)‖ ≤ 32 * Real.exp ((α + β) * y) * |t₂ - t₁| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => uF α β (vl t y)) (f' := fun t : ℝ => sF α β (vl t y))
    (s := Icc (0 : ℝ) (π / 2)) (C := 32 * Real.exp ((α + β) * y))
    (fun t ht => (hasDerivAt_uF_hl α β (vl_mem_Sdom ht (by linarith))).hasDerivWithinAt)
    (fun t _ => norm_sF_vl_le hα hβ hαβ t hy) (convex_Icc _ _) ht₁ ht₂
  rwa [Real.norm_eq_abs] at this

/-- **The limit at the upper end of the strip.** -/
theorem exists_end (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαβ : α + β < 0) :
    ∃ L : ℂ, ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, 1 ≤ y →
      ‖uF α β (vl t y) - L‖ ≤ 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * y) := by
  have hπ := Real.pi_pos
  have hδ : 0 < -(α + β) := by linarith
  have hc : (π / 4 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, by linarith⟩
  -- the limit along the middle line
  have hcont : ∀ y : ℝ, 1 ≤ y → ContinuousAt (fun y : ℝ => I * sF α β (vl (π / 4) y)) y := by
    intro y hy
    have h1 : ContinuousAt (sF α β) (vl (π / 4) y) :=
      ((differentiableOn_sF α β).differentiableAt
        (isOpen_Sdom.mem_nhds (vl_mem_Sdom hc (by linarith)))).continuousAt
    have h2 : ContinuousAt (fun y : ℝ => vl (π / 4) y) y := by
      unfold vl
      fun_prop
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun y : ℝ => vl (π / 4) y) h1 h2)
  have hint : IntegrableOn (fun y : ℝ => I * sF α β (vl (π / 4) y)) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi hαβ 1).const_mul 32) ?_ ?_
    · refine (measurable_const.mul ((measurable_sF α β).comp ?_)).aestronglyMeasurable
      unfold vl
      fun_prop
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_sF_vl_le hα hβ hαβ.le _ (mem_Ioi.mp hy).le
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  have hFTC : ∀ y : ℝ, 1 ≤ y → ∫ x in (1 : ℝ)..y, I * sF α β (vl (π / 4) x)
      = uF α β (vl (π / 4) y) - uF α β (vl (π / 4) 1) := by
    intro y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => uF α β (vl (π / 4) y)) (fun x hx => ?_) ?_
    · rw [uIcc_of_le hy] at hx
      exact hasDerivAt_uF_vl α β (vl_mem_Sdom hc (by linarith [hx.1]))
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [uIcc_of_le hy] at hx
      exact (hcont x hx.1).continuousWithinAt
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun y : ℝ => uF α β (vl (π / 4) y)) atTop (𝓝 L) := by
    refine ⟨uF α β (vl (π / 4) 1) + ∫ x in Ioi (1 : ℝ), I * sF α β (vl (π / 4) x), ?_⟩
    have h1 := (hlim.const_add (uF α β (vl (π / 4) 1)))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    simp only [id_eq]
    rw [hFTC y hy]
    ring
  refine ⟨L, fun t ht y hy => ?_⟩
  have hmid : ‖uF α β (vl (π / 4) y) - L‖ ≤ 32 / (-(α + β)) * Real.exp ((α + β) * y) := by
    have h1 : Tendsto (fun y₂ : ℝ => ‖uF α β (vl (π / 4) y₂) - uF α β (vl (π / 4) y)‖) atTop
        (𝓝 ‖L - uF α β (vl (π / 4) y)‖) := (hL.sub_const _).norm
    have h2 : ‖L - uF α β (vl (π / 4) y)‖ ≤ 32 / (-(α + β)) * Real.exp ((α + β) * y) :=
      le_of_tendsto h1 (by
        filter_upwards [eventually_ge_atTop y] with y₂ hy₂
        exact norm_uF_vl_sub_le hα hβ hαβ hc hy hy₂)
    rwa [norm_sub_rev] at h2
  have hhor := norm_uF_hl_sub_le hα hβ hαβ.le hc ht hy
  have habs : |t - π / 4| ≤ π / 2 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hE := Real.exp_pos ((α + β) * y)
  calc ‖uF α β (vl t y) - L‖
      ≤ ‖uF α β (vl t y) - uF α β (vl (π / 4) y)‖ + ‖uF α β (vl (π / 4) y) - L‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 32 * Real.exp ((α + β) * y) * (π / 2) + 32 / (-(α + β)) * Real.exp ((α + β) * y) :=
        add_le_add (hhor.trans (mul_le_mul_of_nonneg_left habs (by positivity))) hmid
    _ = 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * y) := by ring

end Ends

theorem re_im_eq {x y x' y' : ℝ} (h : (x : ℂ) + (y : ℂ) * I = (x' : ℂ) + (y' : ℂ) * I) :
    x = x' ∧ y = y' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h2
  exact ⟨h1, h2⟩

theorem cexp_pi_I_mul (x : ℝ) :
    cexp (π * I * x) = (Real.cos (π * x) : ℂ) + (Real.sin (π * x) : ℂ) * I := by
  rw [show (π : ℂ) * I * x = ((π * x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

theorem cexp_neg_pi_I_mul (x : ℝ) :
    cexp (-(π * I * x)) = (Real.cos (π * x) : ℂ) - (Real.sin (π * x) : ℂ) * I := by
  rw [show -((π : ℂ) * I * x) = ((-(π * x) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem conj_cexp_pi_I_mul (x : ℝ) :
    (starRingEnd ℂ) (cexp (π * I * x)) = cexp (-(π * I * x)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- **The constants of a differential on the strip, and the reflection relation.** -/
theorem exists_strip_constants {α β κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α)
    (hβ : -κ ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hαβ : α + β < 0) :
    ∃ (L : ℂ) (B B' : ℝ), 0 < B ∧ uF α β (vl (π / 2) 0) = B ∧
      L - B = -(cexp (-(π * I * ((β + 1) / 2 : ℝ))) * B') ∧
      B' * Real.sin (π * ((α + 1) / 2 + (β + 1) / 2)) = B * Real.sin (π * ((α + 1) / 2)) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, 1 ≤ y → ‖uF α β (vl t y) - L‖
        ≤ 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * y)) ∧
      (∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, y ≤ -1 → ‖uF α β (vl t y) - (starRingEnd ℂ) L‖
        ≤ 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * |y|)) := by
  have hπ := Real.pi_pos
  have hα' : -1 ≤ α := by linarith
  have hβ' : -1 ≤ β := by linarith
  obtain ⟨L, hL⟩ := exists_end hα' hβ' hαβ
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hcu := continuousOn_uF hκ0 hκ1 hα hβ hα1 hβ1
  -- the lower end
  have hLneg : ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ y : ℝ, y ≤ -1 →
      ‖uF α β (vl t y) - (starRingEnd ℂ) L‖
        ≤ 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * |y|) := by
    intro t ht y hy
    have h1 : uF α β (vl t y) = (starRingEnd ℂ) (uF α β (vl t (-y))) := by
      rw [← uF_conj α β (vl_mem_cS ht _), conj_vl, neg_neg]
    rw [h1, ← map_sub, Complex.norm_conj, abs_of_nonpos (by linarith)]
    exact hL t ht (-y) (by linarith)
  -- convergence
  have htend : ∀ t ∈ Icc (0 : ℝ) (π / 2),
      Tendsto (fun y : ℝ => uF α β (vl t y)) atTop (𝓝 L) := by
    intro t ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun y : ℝ => 32 * (π / 2 + 1 / (-(α + β))) * Real.exp ((α + β) * y))
        atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hαβ)).const_mul
        (32 * (π / 2 + 1 / (-(α + β))))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact hL t ht y hy
  have htend' : ∀ t ∈ Icc (0 : ℝ) (π / 2),
      Tendsto (fun y : ℝ => uF α β (vl t (-y))) atTop (𝓝 ((starRingEnd ℂ) L)) := by
    intro t ht
    have h1 := (Complex.continuous_conj.tendsto L).comp (htend t ht)
    refine h1.congr fun y => ?_
    simp only [Function.comp_apply]
    rw [← uF_conj α β (vl_mem_cS ht _), conj_vl]
  -- the two relations at the end
  have hrelL : (starRingEnd ℂ) L = -cexp (-(π * I * α)) * L := by
    refine tendsto_nhds_unique (htend' 0 h0mem) ?_
    refine ((htend 0 h0mem).const_mul (-cexp (-(π * I * α)))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (uF_left_reflect hκ0 hκ1 hα hβ hα1 hβ1 hy).symm
  have hrelR : (starRingEnd ℂ) L - uF α β (vl (π / 2) 0)
      = -cexp (π * I * β) * (L - uF α β (vl (π / 2) 0)) := by
    refine tendsto_nhds_unique ((htend' _ hmem).sub_const _) ?_
    refine (((htend _ hmem).sub_const (uF α β (vl (π / 2) 0))).const_mul
      (-cexp (π * I * β))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (uF_right_reflect hκ0 hκ1 hα hβ hα1 hβ1 hy).symm
  -- `B` is real and positive
  obtain ⟨B, hB⟩ : ∃ B : ℝ, uF α β (vl (π / 2) 0) = B := by
    refine ⟨(uF α β (vl (π / 2) 0)).re, ?_⟩
    have h1 := uF_conj α β (vl_mem_cS hmem 0)
    rw [conj_vl, neg_zero] at h1
    exact (Complex.conj_eq_iff_re.mp h1.symm).symm
  have hBpos : 0 < B := by
    have hmono : StrictMonoOn (fun τ : ℝ => (uF α β (vl τ 0)).re) (Icc (0 : ℝ) (π / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun τ hτ => ?_
      · have hv : Continuous fun τ : ℝ => vl τ 0 := by
          unfold vl
          fun_prop
        exact Complex.continuous_re.comp_continuousOn
          (hcu.comp hv.continuousOn fun τ hτ => vl_mem_cS hτ 0)
      · rw [interior_Icc] at hτ
        have hS : vl τ 0 ∈ Sdom :=
          ⟨by rw [vl_re]; linarith [hτ.1], by rw [vl_re]; linarith [hτ.2],
            Or.inr ⟨by rw [vl_re]; exact hτ.1, by rw [vl_re]; exact hτ.2⟩⟩
        have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_uF_hl α β hS))
        have hval : sF α β (vl τ 0)
            = ((2 * Real.sin τ ^ α * Real.cos τ ^ β : ℝ) : ℂ) := by
          have hs : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2])
          have hc : 0 < Real.cos τ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1], hτ.2⟩
          have e : vl τ 0 = (τ : ℂ) := by simp [vl]
          rw [e, sF, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
            ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_cpow hc.le]
          push_cast
          ring
        have hd' : HasDerivAt (fun τ : ℝ => (uF α β (vl τ 0)).re)
            (2 * Real.sin τ ^ α * Real.cos τ ^ β) τ := by
          have := hd
          rw [hval] at this
          simpa [Function.comp_def] using this
        rw [hd'.deriv]
        have hs : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2])
        have hc : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1], hτ.2⟩
        have := Real.rpow_pos_of_pos hs α
        have := Real.rpow_pos_of_pos hc β
        positivity
    have h1 := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith : (0 : ℝ) < π / 2)
    have e0 : vl 0 0 = 0 := by simp [vl]
    simp only [e0, uF_zero, Complex.zero_re, hB, Complex.ofReal_re] at h1
    exact h1
  -- the real constants
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (α + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (β + 1) / 2 := ⟨_, rfl⟩
  have hm : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have e1 : cexp (-(π * I * a)) ^ 2 = -cexp (-(π * I * α)) := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (-(π * I * a)) = -(π * I * α) + -(π * I) by
      rw [ha]; push_cast; ring, Complex.exp_add, hm]
    ring
  have e2 : cexp (π * I * b) ^ 2 = -cexp (π * I * β) := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (π * I * b) = π * I * β + π * I by
      rw [hb]; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = cexp (π * I * a) := ⟨_, rfl⟩
  obtain ⟨pi', hpi⟩ : ∃ pi' : ℂ, pi' = cexp (-(π * I * a)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = cexp (π * I * b) := ⟨_, rfl⟩
  obtain ⟨qi, hqi⟩ : ∃ qi : ℂ, qi = cexp (-(π * I * b)) := ⟨_, rfl⟩
  have hppi : p * pi' = 1 := by rw [hp, hpi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hqqi : q * qi = 1 := by rw [hq, hqi, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcp : (starRingEnd ℂ) pi' = p := by
    rw [hpi, hp, ← conj_cexp_pi_I_mul, Complex.conj_conj]
  have hcq : (starRingEnd ℂ) q = qi := by rw [hq, hqi, conj_cexp_pi_I_mul]
  rw [← hpi] at e1
  rw [← hq] at e2
  rw [← e1] at hrelL
  rw [hB, ← e2] at hrelR
  -- `pi'·L` and `q·(L − B)` are real
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, pi' * L = A' := by
    refine ⟨(pi' * L).re, ?_⟩
    have h1 : (starRingEnd ℂ) (pi' * L) = pi' * L := by
      rw [map_mul, hcp, hrelL]
      linear_combination (pi' * L) * hppi
    exact (Complex.conj_eq_iff_re.mp h1).symm
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, q * (L - B) = Y := by
    refine ⟨(q * (L - B)).re, ?_⟩
    have h1 : (starRingEnd ℂ) (q * (L - B)) = q * (L - B) := by
      rw [map_mul, map_sub, Complex.conj_ofReal, hcq, hrelR]
      linear_combination (q * (L - B)) * hqqi
    exact (Complex.conj_eq_iff_re.mp h1).symm
  have hL1 : L = p * A' := by
    rw [← hA']
    linear_combination (-L) * hppi
  have hL2 : L - B = qi * Y := by
    rw [← hY]
    linear_combination (-(L - B)) * hqqi
  refine ⟨L, B, -Y, hBpos, hB, ?_, ?_, hL, hLneg⟩
  · rw [hL2, hqi, hb]
    push_cast
    ring
  · have hC : p * A' - B = qi * Y := by rw [← hL1, hL2]
    rw [hp, hqi, cexp_pi_I_mul, cexp_neg_pi_I_mul] at hC
    have hC' : ((Real.cos (π * a) * A' - B : ℝ) : ℂ) + ((Real.sin (π * a) * A' : ℝ) : ℂ) * I
        = ((Real.cos (π * b) * Y : ℝ) : ℂ) + ((-(Real.sin (π * b) * Y) : ℝ) : ℂ) * I := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination hC
    obtain ⟨hre, him⟩ := re_im_eq hC'
    rw [← ha, ← hb, mul_add, Real.sin_add]
    linear_combination Real.sin (π * a) * hre - Real.cos (π * a) * him

end Azurite.Fermat
