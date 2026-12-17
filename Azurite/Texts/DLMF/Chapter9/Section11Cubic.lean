/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Laplace

@[expose] public section

/-!
# Improper integrals `∫_{−∞}^0 w₁w₂w₃` of products of three solutions

For solutions `w_i` of Airy's equation bounded on `(−∞, 0]`, the improper integral
`∫_{−∞}^0 w₁w₂w₃` converges (`exists_tendsto_integral_neg_triple`). With
`S = w₁w₂w₃′ + w₁w₂′w₃ + w₁′w₂w₃`, `U = w₁′w₂′w₃ + w₁′w₂w₃′ + w₁w₂′w₃′`, `T = w₁′w₂′w₃′` we have
`S′ = 2U + 3xW`, `T′ = xU`, so `W(−t) = Q′(t) + q(t)` with
`Q(t) = S(−t)/(3t) + (2/3)T(−t)/t²`, `q(t) = S(−t)/(3t²) + (4/3)T(−t)/t³`; the energy bound
`|w_i′(−t)| ≤ C√t` gives `Q → 0` and `|q| ≤ Kt^{−3/2}`.

An Abelian bridge (`tendsto_integral_symm_of_abel`) turns the limit of `∫_ℝ e^{εx}g(x) dx` as
`ε → 0⁺` into the improper integral `lim ∫_{−R}^R g`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

section Triple

variable {w₁ w₁' w₂ w₂' w₃ w₃' : ℝ → ℝ}
  (h₁ : ∀ x, HasDerivAt w₁ (w₁' x) x) (h₁' : ∀ x, HasDerivAt w₁' (x * w₁ x) x)
  (h₂ : ∀ x, HasDerivAt w₂ (w₂' x) x) (h₂' : ∀ x, HasDerivAt w₂' (x * w₂ x) x)
  (h₃ : ∀ x, HasDerivAt w₃ (w₃' x) x) (h₃' : ∀ x, HasDerivAt w₃' (x * w₃ x) x)

/-- `S = w₁w₂w₃′ + w₁w₂′w₃ + w₁′w₂w₃`. -/
def tripleS (w₁ w₁' w₂ w₂' w₃ w₃' : ℝ → ℝ) (x : ℝ) : ℝ :=
  w₁ x * w₂ x * w₃' x + w₁ x * w₂' x * w₃ x + w₁' x * w₂ x * w₃ x

/-- `T = w₁′w₂′w₃′`. -/
def tripleT (w₁' w₂' w₃' : ℝ → ℝ) (x : ℝ) : ℝ := w₁' x * w₂' x * w₃' x

/-- `Q(t) = S(−t)/(3t) + (2/3)T(−t)/t²`. -/
noncomputable def tripleQ (w₁ w₁' w₂ w₂' w₃ w₃' : ℝ → ℝ) (t : ℝ) : ℝ :=
  tripleS w₁ w₁' w₂ w₂' w₃ w₃' (-t) / (3 * t) + 2 / 3 * (tripleT w₁' w₂' w₃' (-t) / t ^ 2)

/-- `q(t) = S(−t)/(3t²) + (4/3)T(−t)/t³`. -/
noncomputable def tripleq (w₁ w₁' w₂ w₂' w₃ w₃' : ℝ → ℝ) (t : ℝ) : ℝ :=
  tripleS w₁ w₁' w₂ w₂' w₃ w₃' (-t) / (3 * t ^ 2) + 4 / 3 * (tripleT w₁' w₂' w₃' (-t) / t ^ 3)

include h₁ h₁' h₂ h₂' h₃ h₃' in
theorem hasDerivAt_tripleQ {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (tripleQ w₁ w₁' w₂ w₂' w₃ w₃')
      (w₁ (-t) * w₂ (-t) * w₃ (-t) - tripleq w₁ w₁' w₂ w₂' w₃ w₃' t) t := by
  have n := hasDerivAt_neg t
  have a1 := (h₁ (-t)).comp t n
  have a2 := (h₂ (-t)).comp t n
  have a3 := (h₃ (-t)).comp t n
  have b1 := (h₁' (-t)).comp t n
  have b2 := (h₂' (-t)).comp t n
  have b3 := (h₃' (-t)).comp t n
  have hS := ((((a1.mul a2).mul b3).add ((a1.mul b2).mul a3)).add ((b1.mul a2).mul a3)).div
    ((hasDerivAt_id t).const_mul 3) (by simpa using ht)
  have hT := (((b1.mul b2).mul b3).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht)).const_mul
    (2 / 3 : ℝ)
  refine (hS.add hT).congr_deriv ?_
  simp only [tripleq, tripleS, tripleT, id_eq, Function.comp_apply, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply]
  field_simp
  ring

/-- Bounds on `(−∞, 0]`. -/
structure TripleBound (w : ℝ → ℝ) (w' : ℝ → ℝ) (B C : ℝ) : Prop where
  bound : ∀ t : ℝ, 0 ≤ t → |w (-t)| ≤ B
  dbound : ∀ t : ℝ, 1 ≤ t → |w' (-t)| ≤ C * Real.sqrt t

theorem tripleBound_of {w w' : ℝ → ℝ} (hw : ∀ x, HasDerivAt w (w' x) x)
    (hw' : ∀ x, HasDerivAt w' (x * w x) x) {B : ℝ} (hB : ∀ x ≤ 0, |w x| ≤ B) :
    TripleBound w w' B (|w' 0| + B) :=
  ⟨fun t ht => hB (-t) (by linarith), fun t ht => abs_neg_deriv_le_sqrt hw hw' hB ht⟩

variable {B C : ℝ} (k₁ : TripleBound w₁ w₁' B C) (k₂ : TripleBound w₂ w₂' B C)
  (k₃ : TripleBound w₃ w₃' B C)

include k₁ k₂ k₃ in
theorem abs_tripleS_le {t : ℝ} (ht : 1 ≤ t) :
    |tripleS w₁ w₁' w₂ w₂' w₃ w₃' (-t)| ≤ 3 * (B ^ 2 * (C * Real.sqrt t)) := by
  have t0 : 0 ≤ t := by linarith
  have e1 := k₁.bound t t0; have e2 := k₂.bound t t0; have e3 := k₃.bound t t0
  have d1 := k₁.dbound t ht; have d2 := k₂.dbound t ht; have d3 := k₃.dbound t ht
  have hB : 0 ≤ B := (abs_nonneg _).trans e1
  have hC : 0 ≤ C * Real.sqrt t := (abs_nonneg _).trans d1
  unfold tripleS
  have p1 : |w₁ (-t) * w₂ (-t) * w₃' (-t)| ≤ B ^ 2 * (C * Real.sqrt t) := by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) hB) d3 (abs_nonneg _) (by positivity)
  have p2 : |w₁ (-t) * w₂' (-t) * w₃ (-t)| ≤ B ^ 2 * (C * Real.sqrt t) := by
    rw [abs_mul, abs_mul]
    calc |w₁ (-t)| * |w₂' (-t)| * |w₃ (-t)| ≤ B * (C * Real.sqrt t) * B :=
          mul_le_mul (mul_le_mul e1 d2 (abs_nonneg _) hB) e3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have p3 : |w₁' (-t) * w₂ (-t) * w₃ (-t)| ≤ B ^ 2 * (C * Real.sqrt t) := by
    rw [abs_mul, abs_mul]
    calc |w₁' (-t)| * |w₂ (-t)| * |w₃ (-t)| ≤ C * Real.sqrt t * B * B :=
          mul_le_mul (mul_le_mul d1 e2 (abs_nonneg _) hC) e3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ |w₁ (-t) * w₂ (-t) * w₃' (-t)| + |w₁ (-t) * w₂' (-t) * w₃ (-t)| +
        |w₁' (-t) * w₂ (-t) * w₃ (-t)| := abs_add_three _ _ _
    _ ≤ _ := by linarith

include k₁ k₂ k₃ in
theorem abs_tripleT_le {t : ℝ} (ht : 1 ≤ t) :
    |tripleT w₁' w₂' w₃' (-t)| ≤ (C * Real.sqrt t) ^ 3 := by
  have d1 := k₁.dbound t ht; have d2 := k₂.dbound t ht; have d3 := k₃.dbound t ht
  have hC : 0 ≤ C * Real.sqrt t := (abs_nonneg _).trans d1
  unfold tripleT
  rw [abs_mul, abs_mul, pow_three]
  calc |w₁' (-t)| * |w₂' (-t)| * |w₃' (-t)| ≤ C * Real.sqrt t * (C * Real.sqrt t) *
        (C * Real.sqrt t) := mul_le_mul (mul_le_mul d1 d2 (abs_nonneg _) hC) d3 (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

include k₁ k₂ k₃ in
theorem abs_tripleq_le {t : ℝ} (ht : 1 ≤ t) :
    |tripleq w₁ w₁' w₂ w₂' w₃ w₃' t| ≤ (B ^ 2 * C + 4 / 3 * C ^ 3) * t ^ (-(3 / 2) : ℝ) := by
  have t0 : 0 < t := by linarith
  have hS := abs_tripleS_le k₁ k₂ k₃ ht
  have hT := abs_tripleT_le k₁ k₂ k₃ ht
  have hr : t ^ (-(3 / 2) : ℝ) = 1 / (t * Real.sqrt t) := by
    rw [Real.rpow_neg t0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add t0,
      Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have u1 : |tripleS w₁ w₁' w₂ w₂' w₃ w₃' (-t) / (3 * t ^ 2)| ≤
      3 * (B ^ 2 * (C * Real.sqrt t)) / (3 * t ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * t ^ 2)]
    exact div_le_div_of_nonneg_right hS (by positivity)
  have u2 : |4 / 3 * (tripleT w₁' w₂' w₃' (-t) / t ^ 3)| ≤
      4 / 3 * ((C * Real.sqrt t) ^ 3 / t ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < t ^ 3)]
    gcongr
  unfold tripleq
  rw [hr]
  refine (abs_add_le _ _).trans ((add_le_add u1 u2).trans (le_of_eq ?_))
  set s := Real.sqrt t with hsd
  have hs : s ^ 2 = t := Real.sq_sqrt t0.le
  have hsp : 0 < s := Real.sqrt_pos.2 t0
  rw [← hs]
  field_simp

include k₁ k₂ k₃ in
theorem abs_tripleQ_le {t : ℝ} (ht : 1 ≤ t) :
    |tripleQ w₁ w₁' w₂ w₂' w₃ w₃' t| ≤ (B ^ 2 * C + 2 / 3 * C ^ 3) / Real.sqrt t := by
  have t0 : 0 < t := by linarith
  have hS := abs_tripleS_le k₁ k₂ k₃ ht
  have hT := abs_tripleT_le k₁ k₂ k₃ ht
  have u1 : |tripleS w₁ w₁' w₂ w₂' w₃ w₃' (-t) / (3 * t)| ≤
      3 * (B ^ 2 * (C * Real.sqrt t)) / (3 * t) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * t)]
    exact div_le_div_of_nonneg_right hS (by positivity)
  have u2 : |2 / 3 * (tripleT w₁' w₂' w₃' (-t) / t ^ 2)| ≤
      2 / 3 * ((C * Real.sqrt t) ^ 3 / t ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    gcongr
  unfold tripleQ
  refine (abs_add_le _ _).trans ((add_le_add u1 u2).trans (le_of_eq ?_))
  set s := Real.sqrt t with hsd
  have hs : s ^ 2 = t := Real.sq_sqrt t0.le
  have hsp : 0 < s := Real.sqrt_pos.2 t0
  rw [← hs]
  field_simp

include h₁ h₁' h₂ h₂' h₃ h₃' k₁ k₂ k₃ in
/-- **The improper integral `∫_0^∞ w₁w₂w₃(−t) dt` converges.** -/
theorem exists_tendsto_integral_neg_triple :
    ∃ L : ℝ, Tendsto (fun R => ∫ t in (0 : ℝ)..R, w₁ (-t) * w₂ (-t) * w₃ (-t)) atTop (𝓝 L) := by
  have c1 := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have c2 := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  have c3 := continuous_iff_continuousAt.2 fun x => (h₃ x).continuousAt
  have d1 := continuous_iff_continuousAt.2 fun x => (h₁' x).continuousAt
  have d2 := continuous_iff_continuousAt.2 fun x => (h₂' x).continuousAt
  have d3 := continuous_iff_continuousAt.2 fun x => (h₃' x).continuousAt
  set W : ℝ → ℝ := fun t => w₁ (-t) * w₂ (-t) * w₃ (-t)
  have hW : Continuous W := by
    simp only [W]
    exact ((c1.comp continuous_neg).mul (c2.comp continuous_neg)).mul (c3.comp continuous_neg)
  set q := tripleq w₁ w₁' w₂ w₂' w₃ w₃'
  set Q := tripleQ w₁ w₁' w₂ w₂' w₃ w₃'
  have hq : ContinuousOn q (Ioi 0) := by
    intro t ht
    have ht : t ≠ 0 := (ne_of_gt ht)
    refine ContinuousAt.continuousWithinAt ?_
    simp only [q]
    refine ContinuousAt.add (ContinuousAt.div ?_ (by fun_prop) (by positivity))
      (continuousAt_const.mul (ContinuousAt.div ?_ (by fun_prop) (by positivity)))
    · exact (((c1.comp continuous_neg).mul (c2.comp continuous_neg)).mul (d3.comp continuous_neg)
        |>.add (((c1.comp continuous_neg).mul (d2.comp continuous_neg)).mul
          (c3.comp continuous_neg)) |>.add (((d1.comp continuous_neg).mul
          (c2.comp continuous_neg)).mul (c3.comp continuous_neg))).continuousAt
    · exact (((d1.comp continuous_neg).mul (d2.comp continuous_neg)).mul
        (d3.comp continuous_neg)).continuousAt
  have hqint : IntegrableOn q (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos).const_mul
      (B ^ 2 * C + 4 / 3 * C ^ 3)).mono'
      ((hq.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 1 < t) => ?_)
    rw [Real.norm_eq_abs]
    exact abs_tripleq_le k₁ k₂ k₃ ht.le
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop)).const_mul
      (B ^ 2 * C + 2 / 3 * C ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs]
    refine (abs_tripleQ_le k₁ k₂ k₃ ht).trans (le_of_eq ?_)
    simp [div_eq_mul_inv]
  have hsplit : ∀ R, 1 ≤ R → ∫ t in (0 : ℝ)..R, W t =
      (∫ t in (0 : ℝ)..1, W t) + (Q R - Q 1) + ∫ t in (1 : ℝ)..R, q t := by
    intro R hR
    have hqi : IntervalIntegrable q volume 1 R :=
      (hq.mono fun t ht => by
        rw [uIcc_of_le hR] at ht; show (0 : ℝ) < t; linarith [ht.1]).intervalIntegrable
    have hWi : ∀ a b, IntervalIntegrable W volume a b := fun a b => hW.intervalIntegrable a b
    have hd : ∀ t ∈ uIcc (1 : ℝ) R, HasDerivAt Q (W t - q t) t := fun t ht => by
      rw [uIcc_of_le hR] at ht
      exact hasDerivAt_tripleQ h₁ h₁' h₂ h₂' h₃ h₃' (by linarith [ht.1])
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hWi 1 R).sub hqi)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hWi 0 1) (hWi 1 R)]
    rw [intervalIntegral.integral_sub (hWi 1 R) hqi] at hFTC
    linarith
  refine ⟨(∫ t in (0 : ℝ)..1, W t) + (0 - Q 1) + ∫ t in Ioi (1 : ℝ), q t, ?_⟩
  have hlim := ((tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, W t)).add
    (hQ.sub_const (Q 1))).add (intervalIntegral_tendsto_integral_Ioi 1 hqint tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact (hsplit R hR).symm

end Triple

/-! ### The Abelian bridge -/

/-- If `∫_0^R g(−t) dt → L`, `g` is integrable on `(0, ∞)` against `eˣ`, and
`∫_ℝ e^{εx} g(x) dx → V` as `ε → 0⁺`, then `∫_{−R}^R g → V`. -/
theorem tendsto_integral_symm_of_abel {g : ℝ → ℂ} {V L : ℂ} (hg : Continuous g)
    (hdom : IntegrableOn (fun x => Real.exp x * ‖g x‖) (Ioi 0))
    (hint : ∀ ε : ℝ, 0 < ε → Integrable fun x : ℝ => cexp (ε * x) * g x)
    (hL : Tendsto (fun R => ∫ t in (0 : ℝ)..R, g (-t)) atTop (𝓝 L))
    (hV : Tendsto (fun ε : ℝ => ∫ x : ℝ, cexp (ε * x) * g x) (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun R : ℝ => ∫ x in (-R)..R, g x) atTop (𝓝 V) := by
  have hgpos : IntegrableOn g (Ioi 0) := by
    refine hdom.mono' hg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun x (hx : 0 < x) => ?_))
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hx.le)
  -- the two halves
  have hsplit : ∀ ε : ℝ, 0 < ε → ∫ x : ℝ, cexp (ε * x) * g x =
      (∫ x in Ioi (0 : ℝ), cexp (ε * x) * g x) + ∫ t in Ioi (0 : ℝ), cexp (-(ε * t)) * g (-t) := by
    intro ε hε
    have h := setIntegral_union (Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi
      (hint ε hε).integrableOn (hint ε hε).integrableOn
    rw [Iic_union_Ioi, Measure.restrict_univ] at h
    rw [h, add_comm]
    congr 1
    have := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => cexp (ε * x) * g x)
    rw [neg_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; ring_nf
  have h1 : Tendsto (fun ε : ℝ => ∫ x in Ioi (0 : ℝ), cexp (ε * x) * g x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), g x)) := by
    have hlim : ∫ x in Ioi (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), cexp ((0 : ℝ) * x) * g x := by
      simp
    rw [hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp x * ‖g x‖)
      (Eventually.of_forall fun ε => (Continuous.aestronglyMeasurable (by fun_prop)))
      ?_ hdom ?_
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) => ?_)
      rw [norm_mul, show (ε : ℂ) * x = ((ε * x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hε.2, hε.1]))
        (norm_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have : Continuous fun ε : ℝ => cexp (ε * x) * g x := by fun_prop
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), cexp (-(ε * t)) * g (-t)) (𝓝[>] 0)
      (𝓝 L) := by
    refine tendsto_laplace_of_tendsto_integral ((hg.comp continuous_neg).continuousOn)
      ((hg.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun ε hε => ?_) hL
    refine (((hint ε hε).comp_neg).integrableOn).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only
    push_cast
    ring_nf
  have hVL : V = (∫ x in Ioi (0 : ℝ), g x) + L := by
    refine tendsto_nhds_unique hV ((h1.add h2).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hsplit ε hε).symm
  rw [hVL, add_comm]
  have hneg : Tendsto (fun R : ℝ => ∫ x in (-R)..0, g x) atTop (𝓝 L) := by
    refine hL.congr fun R => ?_
    rw [intervalIntegral.integral_comp_neg (fun t => g t)]
    simp
  refine (hneg.add (intervalIntegral_tendsto_integral_Ioi 0 hgpos tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)

end Azurite.DLMF
