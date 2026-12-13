/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section14

@[expose] public section

/-!
# §7.14(i): DLMF 7.14.4 and 7.14.4_5

With `α = √a`, `β = √b`, `κ = √c` and `G(γ, κ)(t) = erfc(γ√t + κ/√t)` (`erfcG`), the integrand
`e^{(a−b)t} G(±α, κ)` has an explicit antiderivative for `a ≠ b`:
`(2β e^{(a−b)t} G(±α, κ) − e^{±2ακ}(c₊ e^{2βκ} G(β, κ) + c₋ e^{−2βκ} G(β, −κ)))/(2β(a − b))`.
Both formulas follow from its limits as `t → 0+` (where `c = 0` and `c ≠ 0` behave differently but
give the same value) and as `t → ∞`. For 7.14.4 the case `a = b` follows by continuity in `b`
(dominated convergence). This needs neither DLMF's Bessel functions (10.32.10, 10.39.2) nor any
other special function.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `√c` for `ℜc ≥ 0`: `|ℑ√c| ≤ ℜ√c`, and `ℜ√c > 0` if `c ≠ 0`. -/
theorem cpow_half_props' {c : ℂ} (hc : 0 ≤ c.re) :
    (c ^ (1 / 2 : ℂ)) ^ 2 = c ∧ |(c ^ (1 / 2 : ℂ)).im| ≤ (c ^ (1 / 2 : ℂ)).re ∧
      (c ≠ 0 → 0 < (c ^ (1 / 2 : ℂ)).re) := by
  refine ⟨sq_cpow_one_half c, ?_, fun h0 => ?_⟩
  · rw [one_div, abs_cpow_inv_two_im, cpow_inv_two_re]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [one_div, cpow_inv_two_re]
    exact Real.sqrt_pos.2 (by linarith [norm_pos_iff.2 h0])

theorem cpow_half_eq_zero_iff {c : ℂ} : c ^ (1 / 2 : ℂ) = 0 ↔ c = 0 := by
  rw [Complex.cpow_eq_zero_iff]; simp

/-- `(at)^{1/2} = √a √t` for `ℜa ≥ 0`, `t > 0`. -/
theorem cpow_half_mul_ofReal' {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 < t) :
    (a * t) ^ (1 / 2 : ℂ) = a ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨h1, -, h3⟩ := cpow_half_props' ha
  refine cpow_half_eq_of_sq ?_ ?_
  · rw [mul_pow, h1, ← ofReal_pow, Real.sq_sqrt ht.le]
  · rw [re_mul_ofReal]; exact mul_pos (h3 ha0) (Real.sqrt_pos.2 ht)

/-- `(c/t)^{1/2} = √c/√t` for `ℜc ≥ 0`, `t > 0`. -/
theorem cpow_half_div_ofReal {c : ℂ} (hc : 0 ≤ c.re) {t : ℝ} (ht : 0 < t) :
    (c / t) ^ (1 / 2 : ℂ) = c ^ (1 / 2 : ℂ) / ((√t : ℝ) : ℂ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  obtain ⟨h1, -, h3⟩ := cpow_half_props' hc
  refine cpow_half_eq_of_sq ?_ ?_
  · rw [div_pow, h1, ← ofReal_pow, Real.sq_sqrt ht.le]
  · rw [Complex.div_ofReal_re]; exact div_pos (h3 hc0) (Real.sqrt_pos.2 ht)

/-- `(ac)^{1/2} = √a √c` for `ℜa > 0` (or `a = 0`) and `ℜc ≥ 0`. -/
theorem cpow_half_mul_of {a c : ℂ} (ha : 0 < a.re ∨ a = 0) (hc : 0 ≤ c.re) :
    (a * c) ^ (1 / 2 : ℂ) = a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) := by
  rcases ha with ha | rfl
  swap; · simp
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  obtain ⟨h1, -, h3⟩ := cpow_half_props ha
  obtain ⟨k1, k2, k3⟩ := cpow_half_props' hc
  have k3 := k3 hc0
  refine cpow_half_eq_of_sq (by rw [mul_pow, h1, k1]) ?_
  rw [mul_re]
  have h4 : |(a ^ (1 / 2 : ℂ)).im * (c ^ (1 / 2 : ℂ)).im| <
      (a ^ (1 / 2 : ℂ)).re * (c ^ (1 / 2 : ℂ)).re := by
    rw [abs_mul]
    calc |(a ^ (1 / 2 : ℂ)).im| * |(c ^ (1 / 2 : ℂ)).im| ≤
        |(a ^ (1 / 2 : ℂ)).im| * (c ^ (1 / 2 : ℂ)).re := by gcongr
      _ < (a ^ (1 / 2 : ℂ)).re * (c ^ (1 / 2 : ℂ)).re := mul_lt_mul_of_pos_right h3 k3
  linarith [le_abs_self ((a ^ (1 / 2 : ℂ)).im * (c ^ (1 / 2 : ℂ)).im)]

theorem re_erfcG_arg_sq_eq (γ κ : ℂ) {t : ℝ} (ht : 0 < t) :
    ((γ * (√t : ℝ) + κ / (√t : ℝ)) ^ 2).re = (γ ^ 2).re * t + 2 * (γ * κ).re + (κ ^ 2).re / t := by
  rw [erfcG_arg_sq γ κ ht]
  have h : (2 * γ * κ).re = 2 * (γ * κ).re := by rw [mul_assoc]; simp
  simp only [add_re, re_mul_ofReal, Complex.div_ofReal_re, h]

theorem re_mul_ge_neg (γ κ : ℂ) : -(‖γ‖ * ‖κ‖) ≤ (γ * κ).re := by
  have := Complex.abs_re_le_norm (γ * κ)
  rw [norm_mul] at this
  linarith [abs_le.1 this]

/-- The bound `|e^{(a−b)t} G(γ, κ)(t)| ≤ e^{2|γ||κ|} e^{−(ℜb + ℜγ² − ℜa)t}` (`ℜγ, ℜκ, ℜκ² ≥ 0`). -/
theorem norm_exp_mul_erfcG_le {a b γ κ : ℂ} (hγ : 0 ≤ γ.re) (hκ : 0 ≤ κ.re)
    (hκ2 : 0 ≤ (κ ^ 2).re) {t : ℝ} (ht : 0 < t) :
    ‖cexp ((a - b) * t) * erfcG γ κ t‖ ≤
      Real.exp (2 * (‖γ‖ * ‖κ‖)) * Real.exp (-((γ ^ 2).re + b.re - a.re) * t) := by
  rw [norm_mul, Complex.norm_exp, ← Real.exp_add]
  have hre : ((a - b) * (t : ℂ)).re = (a.re - b.re) * t := by simp
  rw [hre]
  have h1 := norm_erfc_le_exp (z := γ * (√t : ℝ) + κ / (√t : ℝ)) (by
    rw [re_erfcG_arg]
    have : 0 ≤ κ.re / √t := div_nonneg hκ (Real.sqrt_nonneg _)
    have : 0 ≤ γ.re * √t := mul_nonneg hγ (Real.sqrt_nonneg _)
    linarith)
  rw [re_erfcG_arg_sq_eq γ κ ht] at h1
  have h2 := re_mul_ge_neg γ κ
  have h3 : 0 ≤ (κ ^ 2).re / t := div_nonneg hκ2 ht.le
  calc Real.exp ((a.re - b.re) * t) * ‖erfcG γ κ t‖ ≤
      Real.exp ((a.re - b.re) * t) *
        Real.exp (-((γ ^ 2).re * t + 2 * (γ * κ).re + (κ ^ 2).re / t)) := by
        gcongr; exact h1
    _ = Real.exp ((a.re - b.re) * t + -((γ ^ 2).re * t + 2 * (γ * κ).re + (κ ^ 2).re / t)) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (2 * (‖γ‖ * ‖κ‖) + -((γ ^ 2).re + b.re - a.re) * t) :=
        Real.exp_le_exp.2 (by nlinarith)

/-- Limits of `erfcG` at `0+`, by the sign of `ℜκ` (`κ = √c`, `ℜc ≥ 0`). -/
theorem tendsto_erfcG_zero_cases {γ κ : ℂ} (hγ2 : 0 ≤ (γ ^ 2).re) (hκ2 : 0 ≤ (κ ^ 2).re)
    (hκ : κ = 0 ∨ 0 < κ.re) :
    Tendsto (erfcG γ κ) (𝓝[>] 0) (𝓝 (if κ = 0 then 1 else 0)) ∧
      Tendsto (erfcG γ (-κ)) (𝓝[>] 0) (𝓝 (if κ = 0 then 1 else 2)) := by
  rcases hκ with rfl | hκ
  · simp only [neg_zero, ↓reduceIte]
    exact ⟨tendsto_erfcG_zero_zero γ, tendsto_erfcG_zero_zero γ⟩
  · have hκ0 : κ ≠ 0 := fun h => by rw [h, zero_re] at hκ; exact lt_irrefl _ hκ
    simp only [hκ0, ↓reduceIte]
    exact ⟨(tendsto_erfcG_zero hγ2 hκ2).1 hκ,
      (tendsto_erfcG_zero hγ2 (by rwa [neg_sq])).2 (by simp; linarith)⟩

/-- **Core of 7.14.4** for `a ≠ b`, in terms of `α = √a`, `β = √b`, `κ = √c`. -/
theorem laplace_erfcG_plus {a b c : ℂ} (ha : 0 < a.re ∨ a = 0) (hb : 0 < b.re) (hc : 0 ≤ c.re)
    (hab : a ≠ b) :
    ∫ t in Ioi (0 : ℝ), cexp ((a - b) * t) * erfcG (a ^ (1 / 2 : ℂ)) (c ^ (1 / 2 : ℂ)) t =
      cexp (-2 * (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ))) /
        (b ^ (1 / 2 : ℂ) * (a ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ))) := by
  have ha' : 0 ≤ a.re := by rcases ha with h | rfl; exact h.le; simp
  obtain ⟨hα2, hαs, -⟩ := cpow_half_props' ha'
  obtain ⟨hβ2, hβr, -⟩ := cpow_half_props hb
  obtain ⟨hκ2, hκs, hκ3⟩ := cpow_half_props' hc
  set α := a ^ (1 / 2 : ℂ)
  set β := b ^ (1 / 2 : ℂ)
  set κ := c ^ (1 / 2 : ℂ)
  have hαr : 0 ≤ α.re := (abs_nonneg _).trans hαs
  have hκr : 0 ≤ κ.re := (abs_nonneg _).trans hκs
  have hβ0 : β ≠ 0 := fun h => by rw [h, zero_re] at hβr; exact lt_irrefl _ hβr
  have hαβ : α - β ≠ 0 := fun h => hab (by rw [← hα2, ← hβ2, sub_eq_zero.1 h])
  have hαβ' : α + β ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hs := sqrt_pi_ne_zero
  have hα2r : 0 ≤ (α ^ 2).re := by rw [hα2]; exact ha'
  have hβ2r : 0 ≤ (β ^ 2).re := by rw [hβ2]; exact hb.le
  have hκ2r : 0 ≤ (κ ^ 2).re := by rw [hκ2]; exact hc
  have hκ' : κ = 0 ∨ 0 < κ.re := by
    rcases eq_or_ne c 0 with h | h
    · left; simp [κ, h]
    · right; exact hκ3 h
  set Φ : ℝ → ℂ := fun t => 2 * β * (cexp ((a - b) * t) * erfcG α κ t) -
    cexp (-2 * α * κ) * (cexp (2 * β * κ) * (α + β) * erfcG β κ t +
      cexp (-2 * β * κ) * (α - β) * erfcG β (-κ) t) with hΦ
  have hΦd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Φ
      (2 * β * (a - b) * (cexp ((a - b) * t) * erfcG α κ t)) t := by
    intro t ht
    have ht : 0 < t := ht
    have hE := (hasDerivAt_ofReal_mul (a - b) t).cexp
    have := (((hE.mul (hasDerivAt_erfcG α κ ht)).const_mul (2 * β)).sub
      ((((hasDerivAt_erfcG β κ ht).const_mul (cexp (2 * β * κ) * (α + β))).add
        ((hasDerivAt_erfcG β (-κ) ht).const_mul (cexp (-2 * β * κ) * (α - β)))).const_mul
          (cexp (-2 * α * κ))))
    refine this.congr_deriv ?_
    set E := cexp (-(b * t + 2 * α * κ + c / t))
    have e1 : cexp ((a - b) * t) * cexp (-(α * ((√t : ℝ) : ℂ) + κ / ((√t : ℝ) : ℂ)) ^ 2) = E := by
      rw [← Complex.exp_add, erfcG_arg_sq α κ ht, hα2, hκ2]; congr 1; ring
    have e2 : cexp (-2 * α * κ) * (cexp (2 * β * κ) *
        cexp (-(β * ((√t : ℝ) : ℂ) + κ / ((√t : ℝ) : ℂ)) ^ 2)) = E := by
      rw [← Complex.exp_add, ← Complex.exp_add, erfcG_arg_sq β κ ht, hβ2, hκ2]; congr 1; ring
    have e3 : cexp (-2 * α * κ) * (cexp (-2 * β * κ) *
        cexp (-(β * ((√t : ℝ) : ℂ) + -κ / ((√t : ℝ) : ℂ)) ^ 2)) = E := by
      rw [← Complex.exp_add, ← Complex.exp_add, erfcG_arg_sq β (-κ) ht, hβ2, neg_sq, hκ2]
      congr 1; ring
    set k := 2 / ((√π : ℝ) : ℂ)
    set s1 : ℂ := ((1 / (2 * √t) : ℝ) : ℂ)
    set s3 : ℂ := ((1 / (2 * t * √t) : ℝ) : ℂ)
    linear_combination (-k * (2 * β) * (α * s1 - κ * s3)) * e1 +
      (k * (α + β) * (β * s1 - κ * s3)) * e2 + (k * (α - β) * (β * s1 - -κ * s3)) * e3
  set X : ℝ → ℂ := fun t => cexp ((a - b) * t) * erfcG α κ t
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => 1 / (2 * β * (a - b)) * Φ t) (X t) t := by
    intro t ht
    refine ((hΦd t ht).const_mul (1 / (2 * β * (a - b)))).congr_deriv ?_
    simp only [X]
    field_simp
  have hbnd : ∀ t ∈ Ioi (0 : ℝ), ‖X t‖ ≤ Real.exp (2 * (‖α‖ * ‖κ‖)) * Real.exp (-b.re * t) := by
    intro t ht
    have := norm_exp_mul_erfcG_le (a := a) (b := b) hαr hκr hκ2r ht
    rwa [hα2, show a.re + b.re - a.re = b.re by ring] at this
  have hint : IntegrableOn X (Ioi 0) :=
    integrableOn_Ioi_of_le_exp hb ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_erfcG α κ)) hbnd
  -- limits at `∞`
  have hX : Tendsto X atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop hb).const_mul (Real.exp (2 * (‖α‖ * ‖κ‖)))
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => hbnd t ht) hlim
  have hP := (tendsto_erfcG_atTop (κ := κ) hβ2r hκ2r).1 hβr
  have hM := (tendsto_erfcG_atTop (κ := -κ) hβ2r (by rwa [neg_sq])).1 hβr
  have hinf : Tendsto (fun t => 1 / (2 * β * (a - b)) * Φ t) atTop (𝓝 0) := by
    have := ((hX.const_mul (2 * β)).sub (((hP.const_mul (cexp (2 * β * κ) * (α + β))).add
      (hM.const_mul (cexp (-2 * β * κ) * (α - β)))).const_mul (cexp (-2 * α * κ)))).const_mul
        (1 / (2 * β * (a - b)))
    simpa [hΦ] using this
  -- limits at `0+`
  obtain ⟨hz1, -⟩ := tendsto_erfcG_zero_cases hα2r hκ2r hκ'
  obtain ⟨hz2, hz3⟩ := tendsto_erfcG_zero_cases hβ2r hκ2r hκ'
  have hE0 : Tendsto (fun t : ℝ => cexp ((a - b) * t)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun t : ℝ => cexp ((a - b) * t)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h0 : Tendsto (fun t => 1 / (2 * β * (a - b)) * Φ t) (𝓝[>] 0)
      (𝓝 (1 / (2 * β * (a - b)) * (-2 * cexp (-2 * α * κ) * cexp (-2 * β * κ) * (α - β)))) := by
    have := (((hE0.mul hz1).const_mul (2 * β)).sub (((hz2.const_mul (cexp (2 * β * κ) *
      (α + β))).add (hz3.const_mul (cexp (-2 * β * κ) * (α - β)))).const_mul
        (cexp (-2 * α * κ)))).const_mul (1 / (2 * β * (a - b)))
    convert this using 2
    rcases hκ' with h | h
    · simp only [h, ↓reduceIte, mul_zero, Complex.exp_zero]; ring
    · have h0 : κ ≠ 0 := fun h' => by rw [h', zero_re] at h; exact lt_irrefl _ h
      simp only [h0, ↓reduceIte]; ring
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  have hexp : cexp (-2 * (α * κ + β * κ)) = cexp (-2 * α * κ) * cexp (-2 * β * κ) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hexp, ← hα2, ← hβ2, show α ^ 2 - β ^ 2 = (α - β) * (α + β) by ring]
  field_simp
  ring

/-- **Core of 7.14.4**, all `b` (the case `a = b` by continuity in `b`). -/
theorem laplace_erfcG_plus' {a b c : ℂ} (ha : 0 < a.re ∨ a = 0) (hb : 0 < b.re) (hc : 0 ≤ c.re) :
    ∫ t in Ioi (0 : ℝ), cexp ((a - b) * t) * erfcG (a ^ (1 / 2 : ℂ)) (c ^ (1 / 2 : ℂ)) t =
      cexp (-2 * (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ))) /
        (b ^ (1 / 2 : ℂ) * (a ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ))) := by
  rcases ne_or_eq a b with hab | hab
  · exact laplace_erfcG_plus ha hb hc hab
  subst hab
  have ha' : 0 < a.re := hb
  obtain ⟨hα2, hαr, -⟩ := cpow_half_props ha'
  obtain ⟨hκ2, hκs, -⟩ := cpow_half_props' hc
  set α := a ^ (1 / 2 : ℂ)
  set κ := c ^ (1 / 2 : ℂ)
  have hαr0 : 0 ≤ α.re := hαr.le
  have hκr : 0 ≤ κ.re := (abs_nonneg _).trans hκs
  have hκ2r : 0 ≤ (κ ^ 2).re := by rw [hκ2]; exact hc
  set I : ℂ → ℂ := fun b' => ∫ t in Ioi (0 : ℝ), cexp ((a - b') * t) * erfcG α κ t with hI
  set R : ℂ → ℂ := fun b' => cexp (-2 * (α * κ + b' ^ (1 / 2 : ℂ) * κ)) /
    (b' ^ (1 / 2 : ℂ) * (α + b' ^ (1 / 2 : ℂ))) with hR
  have hnear : ∀ᶠ b' in 𝓝 a, a.re / 2 < b'.re :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp; linarith)
  -- `I` is continuous at `a`
  have hIc : ContinuousAt I a := by
    refine continuousAt_of_dominated (bound := fun t => Real.exp (2 * (‖α‖ * ‖κ‖)) *
      Real.exp (-(a.re / 2) * t)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun b' => ((Continuous.continuousOn (by fun_prop)).mul
        (continuousOn_erfcG α κ)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hnear] with b' hb'
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have := norm_exp_mul_erfcG_le (a := a) (b := b') hαr0 hκr hκ2r ht
      rw [hα2, show a.re + b'.re - a.re = b'.re by ring] at this
      refine this.trans ?_
      gcongr
      have ht : 0 < t := ht
      nlinarith
    · exact (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
    · exact Eventually.of_forall fun t => by fun_prop
  -- `R` is continuous at `a`
  have hRc : ContinuousAt R a := by
    have hs : ContinuousAt (fun b' : ℂ => b' ^ (1 / 2 : ℂ)) a :=
      continuousAt_cpow_const (Or.inl ha')
    have hne : a ^ (1 / 2 : ℂ) * (α + a ^ (1 / 2 : ℂ)) ≠ 0 := by
      have h0 : α ≠ 0 := fun h => by rw [h, zero_re] at hαr; exact lt_irrefl _ hαr
      have h1 : α + α ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact mul_ne_zero h0 h1
    exact ((continuousAt_const.mul (continuousAt_const.add (hs.mul continuousAt_const))).cexp).div
      (hs.mul (continuousAt_const.add hs)) hne
  -- they agree near `a`
  have heq : ∀ᶠ b' in 𝓝[≠] a, I b' = R b' := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with b' hb' hne
    exact laplace_erfcG_plus (Or.inl ha') (by linarith) hc (Ne.symm hne)
  have h1 := hIc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have h2 := (hRc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))).congr' (heq.mono
    fun _ h => h.symm)
  exact tendsto_nhds_unique h1 h2

/-- **DLMF 7.14.4**:
`∫_0^∞ e^{(a−b)t} erfc(√(at) + √(c/t)) dt = e^{−2(√(ac) + √(bc))}/(√b(√a + √b))`,
`|ph a| < π/2`, `ℜb > 0`, `ℜc ≥ 0`. -/
theorem dlmf_7_14_4 {a b c : ℂ} (ha : |arg a| < π / 2) (hb : 0 < b.re) (hc : 0 ≤ c.re) :
    ∫ t in Ioi (0 : ℝ), cexp ((a - b) * t) * erfc ((a * t) ^ (1 / 2 : ℂ) + (c / t) ^ (1 / 2 : ℂ)) =
      cexp (-2 * ((a * c) ^ (1 / 2 : ℂ) + (b * c) ^ (1 / 2 : ℂ))) /
        (b ^ (1 / 2 : ℂ) * (a ^ (1 / 2 : ℂ) + b ^ (1 / 2 : ℂ))) := by
  have ha' := abs_arg_lt_pi_div_two_iff.1 ha
  have ha'' : 0 ≤ a.re := by rcases ha' with h | rfl; exact h.le; simp
  rw [cpow_half_mul_of ha' hc, cpow_half_mul_of (Or.inl hb) hc,
    ← laplace_erfcG_plus' ha' hb hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [erfcG, cpow_half_mul_ofReal' ha'' ht, cpow_half_div_ofReal hc ht]

/-- **Core of 7.14.4_5.** -/
theorem laplace_erfcG_minus {a b c : ℂ} (ha : 0 < a.re ∨ a = 0) (hba : 0 < (b - a).re)
    (hc : 0 ≤ c.re) :
    ∫ t in Ioi (0 : ℝ), cexp ((a - b) * t) * erfcG (-a ^ (1 / 2 : ℂ)) (c ^ (1 / 2 : ℂ)) t =
      cexp (2 * (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) - b ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ))) /
        (b ^ (1 / 2 : ℂ) * (b ^ (1 / 2 : ℂ) - a ^ (1 / 2 : ℂ))) := by
  have ha' : 0 ≤ a.re := by rcases ha with h | rfl; exact h.le; simp
  have hb : 0 < b.re := by have := hba; simp at this; linarith
  have hab : a ≠ b := fun h => by rw [h, sub_self, zero_re] at hba; exact lt_irrefl _ hba
  obtain ⟨hα2, hαs, -⟩ := cpow_half_props' ha'
  obtain ⟨hβ2, hβr, -⟩ := cpow_half_props hb
  obtain ⟨hκ2, hκs, hκ3⟩ := cpow_half_props' hc
  set α := a ^ (1 / 2 : ℂ)
  set β := b ^ (1 / 2 : ℂ)
  set κ := c ^ (1 / 2 : ℂ)
  have hαr : 0 ≤ α.re := (abs_nonneg _).trans hαs
  have hβ0 : β ≠ 0 := fun h => by rw [h, zero_re] at hβr; exact lt_irrefl _ hβr
  have hαβ : β - α ≠ 0 := fun h => hab (by rw [← hα2, ← hβ2, sub_eq_zero.1 h])
  have hαβ' : β + α ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hs := sqrt_pi_ne_zero
  have hα2r : 0 ≤ ((-α) ^ 2).re := by rw [neg_sq, hα2]; exact ha'
  have hβ2r : 0 ≤ (β ^ 2).re := by rw [hβ2]; exact hb.le
  have hκ2r : 0 ≤ (κ ^ 2).re := by rw [hκ2]; exact hc
  have hκ' : κ = 0 ∨ 0 < κ.re := by
    rcases eq_or_ne c 0 with h | h
    · left; simp [κ, h]
    · right; exact hκ3 h
  set Φ : ℝ → ℂ := fun t => 2 * β * (cexp ((a - b) * t) * erfcG (-α) κ t) -
    cexp (2 * α * κ) * (cexp (2 * β * κ) * (β - α) * erfcG β κ t -
      cexp (-2 * β * κ) * (α + β) * erfcG β (-κ) t) with hΦ
  have hΦd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Φ
      (2 * β * (a - b) * (cexp ((a - b) * t) * erfcG (-α) κ t)) t := by
    intro t ht
    have ht : 0 < t := ht
    have hE := (hasDerivAt_ofReal_mul (a - b) t).cexp
    have := (((hE.mul (hasDerivAt_erfcG (-α) κ ht)).const_mul (2 * β)).sub
      ((((hasDerivAt_erfcG β κ ht).const_mul (cexp (2 * β * κ) * (β - α))).sub
        ((hasDerivAt_erfcG β (-κ) ht).const_mul (cexp (-2 * β * κ) * (α + β)))).const_mul
          (cexp (2 * α * κ))))
    refine this.congr_deriv ?_
    set E := cexp (-(b * t - 2 * α * κ + c / t))
    have e1 : cexp ((a - b) * t) *
        cexp (-(-α * ((√t : ℝ) : ℂ) + κ / ((√t : ℝ) : ℂ)) ^ 2) = E := by
      rw [← Complex.exp_add, erfcG_arg_sq (-α) κ ht, neg_sq, hα2, hκ2]; congr 1; ring
    have e2 : cexp (2 * α * κ) * (cexp (2 * β * κ) *
        cexp (-(β * ((√t : ℝ) : ℂ) + κ / ((√t : ℝ) : ℂ)) ^ 2)) = E := by
      rw [← Complex.exp_add, ← Complex.exp_add, erfcG_arg_sq β κ ht, hβ2, hκ2]; congr 1; ring
    have e3 : cexp (2 * α * κ) * (cexp (-2 * β * κ) *
        cexp (-(β * ((√t : ℝ) : ℂ) + -κ / ((√t : ℝ) : ℂ)) ^ 2)) = E := by
      rw [← Complex.exp_add, ← Complex.exp_add, erfcG_arg_sq β (-κ) ht, hβ2, neg_sq, hκ2]
      congr 1; ring
    set k := 2 / ((√π : ℝ) : ℂ)
    set s1 : ℂ := ((1 / (2 * √t) : ℝ) : ℂ)
    set s3 : ℂ := ((1 / (2 * t * √t) : ℝ) : ℂ)
    linear_combination (-k * (2 * β) * (-α * s1 - κ * s3)) * e1 +
      (k * (β - α) * (β * s1 - κ * s3)) * e2 + (-k * (α + β) * (β * s1 - -κ * s3)) * e3
  set X : ℝ → ℂ := fun t => cexp ((a - b) * t) * erfcG (-α) κ t
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => 1 / (2 * β * (a - b)) * Φ t) (X t) t := by
    intro t ht
    refine ((hΦd t ht).const_mul (1 / (2 * β * (a - b)))).congr_deriv ?_
    simp only [X]
    field_simp
  have hbnd : ∀ t ∈ Ioi (0 : ℝ), ‖X t‖ ≤
      (2 + Real.exp (2 * (‖α‖ * ‖κ‖))) * Real.exp (-(b - a).re * t) := by
    intro t ht
    have ht : 0 < t := ht
    simp only [X]
    rw [norm_mul, Complex.norm_exp]
    have hre : ((a - b) * (t : ℂ)).re = -(b - a).re * t := by simp
    rw [hre, mul_comm]
    gcongr
    refine (norm_erfc_le_two_add _).trans ?_
    gcongr
    rw [re_erfcG_arg_sq_eq (-α) κ ht, neg_sq, hα2]
    have h2 := re_mul_ge_neg (-α) κ
    rw [norm_neg] at h2
    have : 0 ≤ (κ ^ 2).re / t := div_nonneg hκ2r ht.le
    have : 0 ≤ a.re * t := mul_nonneg ha' ht.le
    linarith
  have hint : IntegrableOn X (Ioi 0) :=
    integrableOn_Ioi_of_le_exp hba ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_erfcG (-α) κ)) hbnd
  have hX : Tendsto X atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop hba).const_mul (2 + Real.exp (2 * (‖α‖ * ‖κ‖)))
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => hbnd t ht) hlim
  have hP := (tendsto_erfcG_atTop (κ := κ) hβ2r hκ2r).1 hβr
  have hM := (tendsto_erfcG_atTop (κ := -κ) hβ2r (by rwa [neg_sq])).1 hβr
  have hinf : Tendsto (fun t => 1 / (2 * β * (a - b)) * Φ t) atTop (𝓝 0) := by
    have := ((hX.const_mul (2 * β)).sub (((hP.const_mul (cexp (2 * β * κ) * (β - α))).sub
      (hM.const_mul (cexp (-2 * β * κ) * (α + β)))).const_mul (cexp (2 * α * κ)))).const_mul
        (1 / (2 * β * (a - b)))
    simpa [hΦ] using this
  obtain ⟨hz1, -⟩ := tendsto_erfcG_zero_cases hα2r hκ2r hκ'
  obtain ⟨hz2, hz3⟩ := tendsto_erfcG_zero_cases hβ2r hκ2r hκ'
  have hE0 : Tendsto (fun t : ℝ => cexp ((a - b) * t)) (𝓝[>] 0) (𝓝 1) := by
    have := ((by fun_prop : Continuous fun t : ℝ => cexp ((a - b) * t)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h0 : Tendsto (fun t => 1 / (2 * β * (a - b)) * Φ t) (𝓝[>] 0)
      (𝓝 (1 / (2 * β * (a - b)) * (2 * cexp (2 * α * κ) * cexp (-2 * β * κ) * (α + β)))) := by
    have := (((hE0.mul hz1).const_mul (2 * β)).sub (((hz2.const_mul (cexp (2 * β * κ) *
      (β - α))).sub (hz3.const_mul (cexp (-2 * β * κ) * (α + β)))).const_mul
        (cexp (2 * α * κ)))).const_mul (1 / (2 * β * (a - b)))
    convert this using 2
    rcases hκ' with h | h
    · simp only [h, ↓reduceIte, mul_zero, Complex.exp_zero]; ring
    · have h0 : κ ≠ 0 := fun h' => by rw [h', zero_re] at h; exact lt_irrefl _ h
      simp only [h0, ↓reduceIte]; ring
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  have hexp : cexp (2 * (α * κ - β * κ)) = cexp (2 * α * κ) * cexp (-2 * β * κ) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hexp, ← hα2, ← hβ2, show α ^ 2 - β ^ 2 = -((β - α) * (β + α)) by ring]
  field_simp
  ring

/-- **DLMF 7.14.4_5**:
`∫_0^∞ e^{(a−b)t} erfc(−√(at) + √(c/t)) dt = e^{2(√(ac) − √(bc))}/(√b(√b − √a))`,
`|ph a| < π/2`, `ℜ(b − a) > 0`, `ℜc ≥ 0`. -/
theorem dlmf_7_14_4_5 {a b c : ℂ} (ha : |arg a| < π / 2) (hba : 0 < (b - a).re)
    (hc : 0 ≤ c.re) :
    ∫ t in Ioi (0 : ℝ), cexp ((a - b) * t) *
        erfc (-(a * t) ^ (1 / 2 : ℂ) + (c / t) ^ (1 / 2 : ℂ)) =
      cexp (2 * ((a * c) ^ (1 / 2 : ℂ) - (b * c) ^ (1 / 2 : ℂ))) /
        (b ^ (1 / 2 : ℂ) * (b ^ (1 / 2 : ℂ) - a ^ (1 / 2 : ℂ))) := by
  have ha' := abs_arg_lt_pi_div_two_iff.1 ha
  have ha'' : 0 ≤ a.re := by rcases ha' with h | rfl; exact h.le; simp
  have hb : 0 < b.re := by have := hba; simp at this; linarith
  rw [cpow_half_mul_of ha' hc, cpow_half_mul_of (Or.inl hb) hc,
    ← laplace_erfcG_minus ha' hba hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [erfcG, cpow_half_mul_ofReal' ha'' ht, cpow_half_div_ofReal hc ht, neg_mul]

end Azurite.DLMF
