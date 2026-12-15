/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18Core
public import Azurite.Texts.DLMF.Chapter8.Section18GenExp

@[expose] public section

/-!
# DLMF 8.18.14 for `b ≤ a`

For `μ = b/a ≤ 1` the expansion 8.12.7 is not available (`b` may stay bounded). Instead, with
`E = (x/x₀)^a((1 − x)/(1 − x₀))^b`, `W = b^b e^{−b}/Γ(b)` and
`R = I_x(a, b) − Q(b, aζ) + (W/b) E h₀`:
`dR/dx = E/(x(1 − x)) (τ̂ + WΘ/a)` with a constant `τ̂` and the `Θ` of `Section18Core`. By
`smCore`, `|Θ − Θ*| ≤ M|q|`, so `V = R − (τ′/K)I` (`τ′ = τ̂ + WΘ*/a`) has `|V′| ≤ (MW/a²)|E′|`;
the limits at `x = 0, 1` give `|τ′|/K ≤ 2MW/a²`, and the Chernoff bounds `I ≤ E` (`x ≤ x₀`),
`1 − I ≤ E` (`x ≥ x₀`) give `|R| ≤ 3MWE/a²`. No Stirling formula and no largeness of `a` is needed.

* **`dlmf_8_18_14_small`**: for all `0 < b ≤ a` and `x ∈ (0, 1)`,
  `|I_x(a, b) − Q(b, aζ) + (2πb)^{−1/2}/Γ*(b) E h₀| ≤ C (2πb)^{−1/2}/Γ*(b) E (b/a)/a`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Chernoff bounds for the incomplete beta function -/

theorem hasDerivAt_regIncBeta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (regIncBeta a b)
      (symK a b * symE (a + b) (symX0 a b) x / (x * (1 - x))) x := by
  have h := (hasDerivAt_incBeta ha hb hx).div_const (betaR a b)
  refine h.congr_deriv ?_
  rw [beta_integrand_eq ha hb hx, symK]
  have := (betaR_pos ha hb).ne'
  have := hx.1.ne'
  have : 1 - x ≠ 0 := by linarith [hx.2]
  field_simp

theorem continuousAt_regIncBeta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (regIncBeta a b) x := (hasDerivAt_regIncBeta ha hb hx).continuousAt

theorem regIncBeta_deriv_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ symK a b * symE (a + b) (symX0 a b) x / (x * (1 - x)) :=
  div_nonneg (mul_nonneg (symK_pos ha hb).le (symE_pos _ _ _).le)
    (mul_nonneg hx.1.le (by linarith [hx.2]))

theorem regIncBeta_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ regIncBeta a b x ∧ regIncBeta a b x ≤ 1 := by
  constructor
  · exact le_of_deriv_nonneg_Ioc (p := x) (F := regIncBeta a b)
      (fun y hy => (continuousAt_regIncBeta ha hb ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩).continuousWithinAt)
      (fun y hy => hasDerivAt_regIncBeta ha hb ⟨hy.1, lt_trans hy.2 hx.2⟩)
      (fun y hy => regIncBeta_deriv_nonneg ha hb ⟨hy.1, lt_trans hy.2 hx.2⟩)
      (tendsto_regIncBeta_zero ha hb) x ⟨hx.1, le_rfl⟩
  · have := le_of_deriv_nonpos_Ico (p := x) (F := fun y => 1 - regIncBeta a b y) (L := 1 - 1)
      (fun y hy => (continuousAt_const.sub (continuousAt_regIncBeta ha hb
        ⟨lt_of_lt_of_le hx.1 hy.1, hy.2⟩)).continuousWithinAt)
      (fun y hy => (hasDerivAt_regIncBeta ha hb ⟨lt_trans hx.1 hy.1, hy.2⟩).const_sub 1)
      (fun y hy => neg_nonpos.2 (regIncBeta_deriv_nonneg ha hb ⟨lt_trans hx.1 hy.1, hy.2⟩))
      ((tendsto_regIncBeta_one ha hb).const_sub 1) x ⟨le_rfl, hx.2⟩
    linarith

theorem symE_deriv_eq {N p x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    symE N p x * (N * (p / x - (1 - p) / (1 - x))) = symE N p x * (N * (p - x)) / (x * (1 - x)) := by
  have := hx.1.ne'
  have : 1 - x ≠ 0 := by linarith [hx.2]
  field_simp
  ring

/-- `I_x(a, b) ≤ (x/x₀)^a((1 − x)/(1 − x₀))^b` for `x ≤ x₀`. -/
theorem regIncBeta_le_symE {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≤ symX0 a b) : regIncBeta a b x ≤ symE (a + b) (symX0 a b) x := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b
  set N := a + b
  set g : ℝ → ℝ := fun y => symE N p y - regIncBeta a b y
  have hg : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      (symE N p y * (N * (p - y) - symK a b) / (y * (1 - y))) y := by
    intro y hy
    have h := (hasDerivAt_symE N hpI hy).sub (hasDerivAt_regIncBeta ha hb hy)
    refine h.congr_deriv ?_
    rw [symE_deriv_eq hy]; ring
  have hfac : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < symE N p y / (y * (1 - y)) := fun y hy =>
    div_pos (symE_pos _ _ _) (mul_pos hy.1 (by linarith [hy.2]))
  have hval : ∀ y, symE N p y * (N * (p - y) - symK a b) / (y * (1 - y)) =
      symE N p y / (y * (1 - y)) * (N * (p - y) - symK a b) := fun y => by ring
  have hgoal : 0 ≤ g x → regIncBeta a b x ≤ symE N p x := fun h => by
    simp only [g] at h; linarith
  apply hgoal
  rcases le_or_gt 0 (N * (p - x) - symK a b) with hD | hD
  · have := le_of_deriv_nonneg_Ioc (p := x) (F := g) (L := 0 - 0)
      (fun y hy => (hg y ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hg y ⟨hy.1, lt_trans hy.2 hx.2⟩)
      (fun y hy => by
        have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_trans hy.2 hx.2⟩
        rw [hval]
        refine mul_nonneg (hfac y hyI).le ?_
        nlinarith [hy.2])
      ((tendsto_symE_zero hN hpI).sub (tendsto_regIncBeta_zero ha hb)) x ⟨hx.1, le_rfl⟩
    linarith
  · have hanti : AntitoneOn g (Icc x p) := by
      have hI : ∀ y ∈ Icc x p, y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
        ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hpI.2⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc x p)
        (fun y hy => (hg y (hI y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hg y (hI y (interior_subset hy))).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hg y (hI y hy')).deriv, hval]
      refine mul_nonpos_of_nonneg_of_nonpos (hfac y (hI y hy')).le ?_
      nlinarith [hy'.1]
    have h1 := hanti ⟨le_rfl, hxp⟩ ⟨hxp, le_rfl⟩ hxp
    have h2 : 0 ≤ g p := by
      simp only [g]; rw [symE_self N hpI]; linarith [(regIncBeta_mem ha hb hpI).2]
    linarith

/-- `1 − I_x(a, b) ≤ (x/x₀)^a((1 − x)/(1 − x₀))^b` for `x ≥ x₀`. -/
theorem one_sub_regIncBeta_le_symE {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : symX0 a b ≤ x) :
    1 - regIncBeta a b x ≤ symE (a + b) (symX0 a b) x := by
  have hN : 0 < a + b := by linarith
  have hpI := symX0_mem ha hb
  set p := symX0 a b
  set N := a + b
  set g : ℝ → ℝ := fun y => symE N p y - (1 - regIncBeta a b y)
  have hg : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      (symE N p y * (N * (p - y) + symK a b) / (y * (1 - y))) y := by
    intro y hy
    have h := (hasDerivAt_symE N hpI hy).sub ((hasDerivAt_regIncBeta ha hb hy).const_sub 1)
    refine h.congr_deriv ?_
    rw [symE_deriv_eq hy]; ring
  have hfac : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < symE N p y / (y * (1 - y)) := fun y hy =>
    div_pos (symE_pos _ _ _) (mul_pos hy.1 (by linarith [hy.2]))
  have hval : ∀ y, symE N p y * (N * (p - y) + symK a b) / (y * (1 - y)) =
      symE N p y / (y * (1 - y)) * (N * (p - y) + symK a b) := fun y => by ring
  have hgoal : 0 ≤ g x → 1 - regIncBeta a b x ≤ symE N p x := fun h => by
    simp only [g] at h; linarith
  apply hgoal
  rcases le_or_gt (N * (p - x) + symK a b) 0 with hD | hD
  · have := le_of_deriv_nonpos_Ico (p := x) (F := g) (L := 0 - (1 - 1))
      (fun y hy => (hg y ⟨lt_of_lt_of_le hx.1 hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hg y ⟨lt_trans hx.1 hy.1, hy.2⟩)
      (fun y hy => by
        have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hx.1 hy.1, hy.2⟩
        rw [hval]
        refine mul_nonpos_of_nonneg_of_nonpos (hfac y hyI).le ?_
        nlinarith [hy.1])
      ((tendsto_symE_one hN hpI).sub ((tendsto_regIncBeta_one ha hb).const_sub 1)) x
      ⟨le_rfl, hx.2⟩
    linarith
  · have hmono : MonotoneOn g (Icc p x) := by
      have hI : ∀ y ∈ Icc p x, y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
        ⟨lt_of_lt_of_le hpI.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc p x)
        (fun y hy => (hg y (hI y hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hg y (hI y (interior_subset hy))).differentiableAt.differentiableWithinAt)
        fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hg y (hI y hy')).deriv, hval]
      refine mul_nonneg (hfac y (hI y hy')).le ?_
      nlinarith [hy'.2]
    have h1 := hmono ⟨le_rfl, hxp⟩ ⟨hxp, le_rfl⟩ hxp
    have h2 : 0 ≤ g p := by
      simp only [g]; rw [symE_self N hpI]; linarith [(regIncBeta_mem ha hb hpI).1]
    linarith

/-! ### `ζ` as a function of `x` -/

/-- Equation 8.18.15 in the variables `q = 1 − (1 + μ)x`, `w = ζ − μ`. -/
theorem smRel {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    -μ < 1 - (1 + μ) * x ∧ 1 - (1 + μ) * x < 1 ∧ -μ < genZeta μ x - μ ∧
      smL μ (1 - (1 + μ) * x) = smU μ (genZeta μ x - μ) ∧
      (x ≠ genX0 μ → 0 < (1 - (1 + μ) * x) * (genZeta μ x - μ)) := by
  obtain ⟨hz0, hzc, hsg⟩ := genZeta_spec hμ hx
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  refine ⟨by nlinarith, by nlinarith [hx.1], by linarith, ?_, fun hne => ?_⟩
  · have e1 : 1 - (1 - (1 + μ) * x) = (1 + μ) * x := by ring
    have e2 : 1 + (1 - (1 + μ) * x) / μ = (1 + μ) * (1 - x) / μ := by field_simp; ring
    have e3 : 1 + (genZeta μ x - μ) / μ = genZeta μ x / μ := by field_simp; ring
    unfold genPhi genR at hzc
    rw [smL, smU, e1, e2, e3, Real.log_mul h1.ne' hx.1.ne',
      Real.log_div (mul_pos h1 hx1).ne' hμ.ne', Real.log_mul h1.ne' hx1.ne',
      Real.log_div hz0.ne' hμ.ne']
    linear_combination hzc
  · have h := hsg hne
    have hd : genX0 μ - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have e : (1 - (1 + μ) * x) * (genZeta μ x - μ) =
        (1 + μ) * ((genZeta μ x - μ) / (genX0 μ - x) * (genX0 μ - x) ^ 2) := by
      have : 1 - (1 + μ) * x = (1 + μ) * (genX0 μ - x) := by
        unfold genX0; field_simp
      rw [this]; field_simp
    rw [e]
    have : 0 < (genX0 μ - x) ^ 2 := by positivity
    positivity

theorem hasDerivAt_genR {μ x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (genR μ) (1 / x - μ / (1 - x)) x := by
  have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h := (((Real.hasDerivAt_log hx.1.ne').add ((h1.log hx1).const_mul μ)).add_const
    ((1 + μ) * Real.log (1 + μ))).sub_const μ
  have h' : HasDerivAt (genR μ) (x⁻¹ + μ * (-1 / (1 - x))) x := h
  refine h'.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_genZeta {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ genX0 μ) :
    HasDerivAt (genZeta μ) ((μ / genZeta μ x - 1)⁻¹ * (1 / x - μ / (1 - x))) x := by
  obtain ⟨hz0, hzc, hsg⟩ := genZeta_spec hμ hx
  have hne := genZeta_ne hμ hx hxp
  have hf' : μ / genZeta μ x - 1 ≠ 0 := by
    intro h
    apply hne
    have : μ / genZeta μ x = 1 := by linarith
    rw [div_eq_one_iff_eq hz0.ne'] at this
    linarith
  have hf : HasStrictDerivAt (genPhi μ) (μ / genZeta μ x - 1) (genZeta μ x) := by
    have h := ((Real.hasStrictDerivAt_log hz0.ne').const_mul μ).sub
      (hasStrictDerivAt_id (genZeta μ x))
    have h' : HasStrictDerivAt (genPhi μ) (μ * (genZeta μ x)⁻¹ - 1) (genZeta μ x) := h
    rwa [← div_eq_mul_inv] at h'
  have hG := (hf.to_localInverse hf').hasDerivAt
  have hGa := (hf.eventually_left_inverse hf').self_of_nhds
  have hGr := hf.eventually_right_inverse hf'
  generalize hf.localInverse (genPhi μ) (μ / genZeta μ x - 1) (genZeta μ x) hf' = G at *
  rw [hzc] at hG hGa hGr
  have hR := hasDerivAt_genR (μ := μ) hx
  have hcomp : HasDerivAt (fun y => G (genR μ y))
      ((μ / genZeta μ x - 1)⁻¹ * (1 / x - μ / (1 - x))) x := hG.comp x hR
  refine hcomp.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun y => G (genR μ y)) x := hcomp.continuousAt
  have hev1 : ∀ᶠ y in 𝓝 x, genPhi μ (G (genR μ y)) = genR μ y := hR.continuousAt.eventually hGr
  have h0 : (0 : ℝ) < G (genR μ x) := by rw [hGa]; exact hz0
  have hev2 : ∀ᶠ y in 𝓝 x, 0 < G (genR μ y) := hcont.eventually (lt_mem_nhds h0)
  have hev3 : ∀ᶠ y in 𝓝 x, y ≠ genX0 μ → 0 < (G (genR μ y) - μ) / (genX0 μ - y) := by
    have hs := hsg hxp
    rcases lt_or_gt_of_ne hxp with h | h
    · have hζ : μ < G (genR μ x) := by
        rw [hGa]; have := (div_pos_iff_of_pos_right (sub_pos.2 h)).1 hs; linarith
      filter_upwards [hcont.eventually (lt_mem_nhds hζ), Iio_mem_nhds h] with y h1 h2 _
      exact div_pos (by linarith) (by linarith [show y < genX0 μ from h2])
    · have hζ : G (genR μ x) < μ := by
        rw [hGa]
        rw [div_pos_iff] at hs
        rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      filter_upwards [hcont.eventually (gt_mem_nhds hζ), Ioi_mem_nhds h] with y h1 h2 _
      exact div_pos_of_neg_of_neg (by linarith) (by linarith [show genX0 μ < y from h2])
  filter_upwards [hev1, hev2, hev3, isOpen_Ioo.mem_nhds hx] with y h1 h2 h3 hy
  exact (dlmf_8_18_15 hμ hy).unique (genZeta_spec hμ hy) ⟨h2, h1, h3⟩

/-- `smCore` in terms of `μ`. -/
theorem smCore_mu {μ q w : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hqμ : -μ < q) (hq1 : q < 1)
    (hwμ : -μ < w) (hqw : 0 < q * w) (heq : smL μ q = smU μ w) :
    |1 / w - 1 / (Real.sqrt (1 + μ) * q)| ≤ 45 ∧
      |q * (μ + w) / w ^ 3 - (1 - q) * (μ + q) / (Real.sqrt (1 + μ) ^ 3 * q ^ 2) -
        μ / (12 * Real.sqrt (1 + μ) ^ 3)| ≤ 141163 * |q| := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hs2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt h1.le
  have hσ : 1 < Real.sqrt (1 + μ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hμe : Real.sqrt (1 + μ) ^ 2 - 1 = μ := by rw [hs2]; ring
  have := smCore (σ := Real.sqrt (1 + μ)) (q := q) (w := w) hσ (by rw [hs2]; linarith)
    (by rw [hμe]; exact hqμ) hq1 (by rw [hμe]; exact hwμ) hqw (by rw [hμe]; exact heq)
  rwa [hμe] at this

theorem genZeta_sub_le {μ x : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hq : |1 - (1 + μ) * x| ≤ 1 / 180) : |genZeta μ x - μ| ≤ 4 * |1 - (1 + μ) * x| := by
  by_cases hxp : x = genX0 μ
  · rw [hxp, genZeta_self hμ, sub_self, abs_zero]; positivity
  · obtain ⟨a1, a2, a3, a4, a5⟩ := smRel hμ hx
    have hqw := a5 hxp
    obtain ⟨hc, -⟩ := smCore_mu hμ hμ1 a1 a2 a3 hqw a4
    have h1 : (0 : ℝ) < 1 + μ := by linarith
    have hs0 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 h1
    have hs2 : Real.sqrt (1 + μ) ≤ 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    generalize Real.sqrt (1 + μ) = σ at *
    generalize 1 - (1 + μ) * x = q at *
    generalize genZeta μ x - μ = w at *
    have hq0 : q ≠ 0 := by intro h; rw [h, zero_mul] at hqw; exact lt_irrefl _ hqw
    have hw0 : w ≠ 0 := by intro h; rw [h, mul_zero] at hqw; exact lt_irrefl _ hqw
    have hid : w * (1 + σ * q * (1 / w - 1 / (σ * q))) = σ * q := by field_simp; ring
    have hsm : |σ * q * (1 / w - 1 / (σ * q))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hs0]
      calc σ * |q| * |1 / w - 1 / (σ * q)| ≤ 2 * (1 / 180) * 45 := by gcongr
        _ = 1 / 2 := by norm_num
    have hlow : 1 / 2 ≤ |1 + σ * q * (1 / w - 1 / (σ * q))| := by
      have := abs_le.1 hsm
      rw [abs_of_nonneg (by linarith)]; linarith
    have hab : |w| * |1 + σ * q * (1 / w - 1 / (σ * q))| = σ * |q| := by
      rw [← abs_mul, hid, abs_mul, abs_of_pos hs0]
    have : |w| * (1 / 2) ≤ σ * |q| := by
      rw [← hab]; exact mul_le_mul_of_nonneg_left hlow (abs_nonneg _)
    nlinarith [abs_nonneg q, abs_nonneg w]

theorem continuousAt_genZeta {μ x : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (genZeta μ) x := by
  by_cases hxp : x = genX0 μ
  · have hpI := genX0_mem hμ
    have h1 : (0 : ℝ) < 1 + μ := by linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    refine continuousAt_of_locally_lipschitz (r := min r (1 / 360)) (lt_min hr (by norm_num))
      (4 * (1 + μ)) fun y hy => ?_
    have hyI : y ∈ Ioo (0 : ℝ) 1 := hball (lt_of_lt_of_le hy (min_le_left _ _))
    have hy2 : dist y x < 1 / 360 := lt_of_lt_of_le hy (min_le_right _ _)
    rw [Real.dist_eq] at hy2 ⊢
    rw [Real.dist_eq, hxp, genZeta_self hμ]
    have hq : 1 - (1 + μ) * y = -((1 + μ) * (y - genX0 μ)) := by
      unfold genX0; field_simp; ring
    have hqa : |1 - (1 + μ) * y| = (1 + μ) * |y - genX0 μ| := by
      rw [hq, abs_neg, abs_mul, abs_of_pos h1]
    have := genZeta_sub_le hμ hμ1 hyI (by rw [hqa, ← hxp]; nlinarith [abs_nonneg (y - x)])
    rw [hqa] at this
    linarith
  · exact (hasDerivAt_genZeta hμ hx hxp).continuousAt

/-! ### Limits at the endpoints -/

theorem tendsto_genZeta_zero {μ : ℝ} (hμ : 0 < μ) : Tendsto (genZeta μ) (𝓝[>] 0) atTop := by
  have hpI := genX0_mem hμ
  have hlim : Tendsto (fun x : ℝ => (μ * Real.log μ - ((1 + μ) * Real.log (1 + μ) - μ)) +
      -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hpI.1] with x hx
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hpI.2⟩
  obtain ⟨hz0, hzc, hsg⟩ := genZeta_spec hμ hxI
  have hζ : μ ≤ genZeta μ x := by
    have := (div_pos_iff_of_pos_right (sub_pos.2 hx.2)).1 (hsg hx.2.ne)
    linarith
  have h1 : Real.log μ ≤ Real.log (genZeta μ x) := Real.log_le_log hμ hζ
  have h2 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith [hxI.2]) (by linarith [hx.1])
  unfold genPhi genR at hzc
  nlinarith

theorem tendsto_genZeta_one {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (genZeta μ) (𝓝[<] 1) (𝓝[>] 0) := by
  have hpI := genX0_mem hμ
  set K := Real.exp (1 + ((1 + μ) * Real.log (1 + μ) - μ) / μ) with hK
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < genZeta μ x ∧ genZeta μ x ≤ K * (1 - x) := by
    filter_upwards [Ioo_mem_nhdsLT hpI.2] with x hx
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hpI.1 hx.1, hx.2⟩
    obtain ⟨hz0, hzc, hsg⟩ := genZeta_spec hμ hxI
    refine ⟨hz0, ?_⟩
    have hζ : genZeta μ x ≤ μ := by
      have h := hsg hx.1.ne'
      rw [div_pos_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith [hx.1]
      · linarith
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : Real.log x ≤ 0 := Real.log_nonpos hxI.1.le hxI.2.le
    have hlog : Real.log (genZeta μ x) ≤
        1 + ((1 + μ) * Real.log (1 + μ) - μ) / μ + Real.log (1 - x) := by
      unfold genPhi genR at hzc
      have h3 : μ * Real.log (genZeta μ x) ≤
          μ * (1 + ((1 + μ) * Real.log (1 + μ) - μ) / μ + Real.log (1 - x)) := by
        have e : μ * (1 + ((1 + μ) * Real.log (1 + μ) - μ) / μ + Real.log (1 - x)) =
            μ + ((1 + μ) * Real.log (1 + μ) - μ) + μ * Real.log (1 - x) := by field_simp
        rw [e]; linarith
      exact le_of_mul_le_mul_left h3 hμ
    have := (Real.log_le_iff_le_exp hz0).1 hlog
    rwa [Real.exp_add, Real.exp_log hx1] at this
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun x hx => hx.1⟩
  have hup : Tendsto (fun x : ℝ => K * (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => K * (1 - x)) (𝓝 1) (𝓝 (K * (1 - 1))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hev.mono fun x hx => hx.1.le) (hev.mono fun x hx => hx.2)

/-- `Q(b, aζ)` as a function of `x`. -/
noncomputable def smQ (a b x : ℝ) : ℝ :=
  incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b

theorem tendsto_smQ_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (smQ a b) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_incGammaUpperR_atTop b).comp
    ((tendsto_genZeta_zero (div_pos hb ha)).const_mul_atTop ha)).div_const (Real.Gamma b)
  rwa [zero_div] at h

theorem tendsto_smQ_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (smQ a b) (𝓝[<] 1) (𝓝 1) := by
  have hμ : 0 < b / a := div_pos hb ha
  have hz := tendsto_genZeta_one hμ
  have hz' : Tendsto (fun x => a * genZeta (b / a) x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff] at hz ⊢
    refine ⟨?_, hz.2.mono fun x hx => mul_pos ha hx⟩
    have := hz.1.const_mul a
    rwa [mul_zero] at this
  have hlow := (tendsto_incGammaLowerR_zero hb).comp hz'
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have h := (hlow.const_sub (Real.Gamma b)).div_const (Real.Gamma b)
  rw [sub_zero, div_self hG] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hz0 := (genZeta_spec hμ hx).1
  have := incGammaLowerR_add_upperR hb (mul_pos ha hz0)
  simp only [Function.comp, smQ]
  rw [← this]; ring

/-! ### The remainder and its derivative -/

/-- The algebra behind `dR/dx`. -/
theorem smRem_alg {a σ x ζ E W K : ℝ} (ha : a ≠ 0) (hσ : σ ≠ 0) (hμ : σ ^ 2 - 1 ≠ 0)
    (hx : x ≠ 0) (hx1 : 1 - x ≠ 0) (hζ : ζ ≠ 0) (hw : ζ - (σ ^ 2 - 1) ≠ 0)
    (hq : 1 - σ ^ 2 * x ≠ 0) :
    K * E / (x * (1 - x)) -
        -(W * E / ζ * (((σ ^ 2 - 1) / ζ - 1)⁻¹ * (1 / x - (σ ^ 2 - 1) / (1 - x)))) +
      W / ((σ ^ 2 - 1) * a) *
        (E * (a * σ ^ 2 * (1 / σ ^ 2 / x - (1 - 1 / σ ^ 2) / (1 - x))) *
            ((σ ^ 2 - 1) * (1 / (ζ - (σ ^ 2 - 1)) - 1 / σ ^ 3 / (1 / σ ^ 2 - x))) +
          E * ((σ ^ 2 - 1) *
            (-(((σ ^ 2 - 1) / ζ - 1)⁻¹ * (1 / x - (σ ^ 2 - 1) / (1 - x))) /
                (ζ - (σ ^ 2 - 1)) ^ 2 - 1 / σ ^ 3 / (1 / σ ^ 2 - x) ^ 2))) =
      E / (x * (1 - x)) * (K - W / σ + W / a *
        ((1 - σ ^ 2 * x) * (σ ^ 2 - 1 + (ζ - (σ ^ 2 - 1))) / (ζ - (σ ^ 2 - 1)) ^ 3 -
          (1 - (1 - σ ^ 2 * x)) * (σ ^ 2 - 1 + (1 - σ ^ 2 * x)) /
            (σ ^ 3 * (1 - σ ^ 2 * x) ^ 2))) := by
  obtain ⟨w, rfl⟩ : ∃ w, ζ = w + (σ ^ 2 - 1) := ⟨ζ - (σ ^ 2 - 1), by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, x = (1 - q) / σ ^ 2 := ⟨1 - σ ^ 2 * x, by field_simp; ring⟩
  have hw' : w ≠ 0 := by simpa using hw
  have hq' : q ≠ 0 := by
    intro h; apply hq; rw [h]; field_simp; ring
  have hq1 : 1 - q ≠ 0 := by
    intro h; apply hx; rw [h, zero_div]
  have hq2 : σ ^ 2 - 1 + q ≠ 0 := by
    intro h; apply hx1; field_simp; linarith
  have e1 : (σ ^ 2 - 1) / (w + (σ ^ 2 - 1)) - 1 = -w / (w + (σ ^ 2 - 1)) := by
    field_simp; ring
  have e2 : 1 / σ ^ 2 - (1 - q) / σ ^ 2 = q / σ ^ 2 := by ring
  have e3 : 1 - σ ^ 2 * ((1 - q) / σ ^ 2) = q := by field_simp; ring
  have e4 : 1 - (1 - q) / σ ^ 2 = (σ ^ 2 - 1 + q) / σ ^ 2 := by field_simp; ring
  have e5 : w + (σ ^ 2 - 1) - (σ ^ 2 - 1) = w := by ring
  rw [e1, e2, e3, e4, e5, inv_div]
  field_simp
  ring

/-- `W = b^b e^{−b}/Γ(b)`; `W/b = (2πb)^{−1/2}/Γ*(b)`. -/
noncomputable def smW (b : ℝ) : ℝ := b ^ b * Real.exp (-b) / Real.Gamma b

theorem smW_pos {b : ℝ} (hb : 0 < b) : 0 < smW b :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hb b) (Real.exp_pos _)) (Real.Gamma_pos_of_pos hb)

/-- `Θ = x(1 − x) dh̃/dx` in terms of `x`. -/
noncomputable def smTheta (μ x : ℝ) : ℝ :=
  (1 - (1 + μ) * x) * (μ + (genZeta μ x - μ)) / (genZeta μ x - μ) ^ 3 -
    (1 - (1 - (1 + μ) * x)) * (μ + (1 - (1 + μ) * x)) /
      (Real.sqrt (1 + μ) ^ 3 * (1 - (1 + μ) * x) ^ 2)

/-- The remainder `R = I_x(a, b) − Q(b, aζ) + (W/b) E h₀`. -/
noncomputable def smRem (a b x : ℝ) : ℝ :=
  regIncBeta a b x - smQ a b x + smW b / b * symE (a + b) (symX0 a b) x * genH0f (b / a) x

/-- `(aζ)^{b−1} e^{−aζ} a = W Γ(b) E/ζ`. -/
theorem smW_key {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (a * genZeta (b / a) x) ^ (b - 1) * Real.exp (-(a * genZeta (b / a) x)) * a =
      smW b * Real.Gamma b * symE (a + b) (symX0 a b) x / genZeta (b / a) x := by
  have hμ : 0 < b / a := div_pos hb ha
  have hpe := genX0_eq_symX0 ha hb
  obtain ⟨hz0, hzc, -⟩ := genZeta_spec hμ hx
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have hE : symE (a + b) (symX0 a b) x = Real.exp (b * Real.log (genZeta (b / a) x) -
      a * genZeta (b / a) x - b * Real.log (b / a) + b) := by
    have h1 := genR_sub_eq_symPsi hμ hx
    rw [hpe] at h1
    have h2 : (a + b) * symPsi (symX0 a b) x = a * ((1 + b / a) * symPsi (symX0 a b) x) := by
      field_simp
    rw [symE, h2, ← h1, ← hzc]
    congr 1
    unfold genPhi
    field_simp
    ring
  generalize genZeta (b / a) x = ζ at *
  have hpos : 0 < a * ζ := mul_pos ha hz0
  rw [Real.rpow_sub_one hpos.ne', Real.rpow_def_of_pos hpos, Real.log_mul ha.ne' hz0.ne', smW,
    div_mul_cancel₀ _ hG, Real.rpow_def_of_pos hb, hE]
  have key : Real.exp ((Real.log a + Real.log ζ) * b) * Real.exp (-(a * ζ)) =
      Real.exp (Real.log b * b) * Real.exp (-b) *
        Real.exp (b * Real.log ζ - a * ζ - b * Real.log (b / a) + b) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.log_div hb.ne' ha.ne']
    ring
  calc Real.exp ((Real.log a + Real.log ζ) * b) / (a * ζ) * Real.exp (-(a * ζ)) * a
      = Real.exp ((Real.log a + Real.log ζ) * b) * Real.exp (-(a * ζ)) / ζ := by field_simp
    _ = _ := by rw [key]

theorem hasDerivAt_smQ {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) :
    HasDerivAt (smQ a b)
      (-(smW b * symE (a + b) (symX0 a b) x / genZeta (b / a) x *
        ((b / a / genZeta (b / a) x - 1)⁻¹ * (1 / x - b / a / (1 - x))))) x := by
  have hμ : 0 < b / a := div_pos hb ha
  have hpe := genX0_eq_symX0 ha hb
  have hz0 := (genZeta_spec hμ hx).1
  have hz := hasDerivAt_genZeta hμ hx (by rw [hpe]; exact hxp)
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have h := ((hasDerivAt_incGammaUpperR b (mul_pos ha hz0)).comp x (hz.const_mul a)).div_const
    (Real.Gamma b)
  have h' : HasDerivAt (smQ a b) (-((a * genZeta (b / a) x) ^ (b - 1) *
      Real.exp (-(a * genZeta (b / a) x))) * (a * ((b / a / genZeta (b / a) x - 1)⁻¹ *
        (1 / x - b / a / (1 - x)))) / Real.Gamma b) x := h
  refine h'.congr_deriv ?_
  have key := smW_key ha hb hx
  generalize (b / a / genZeta (b / a) x - 1)⁻¹ * (1 / x - b / a / (1 - x)) = Z at *
  have e : -((a * genZeta (b / a) x) ^ (b - 1) * Real.exp (-(a * genZeta (b / a) x))) *
      (a * Z) / Real.Gamma b = -((a * genZeta (b / a) x) ^ (b - 1) *
        Real.exp (-(a * genZeta (b / a) x)) * a) * Z / Real.Gamma b := by ring
  rw [e, key]
  field_simp

theorem hasDerivAt_genH0f {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ genX0 μ) :
    HasDerivAt (genH0f μ)
      (μ * (-((μ / genZeta μ x - 1)⁻¹ * (1 / x - μ / (1 - x))) / (genZeta μ x - μ) ^ 2 -
        (1 + μ) ^ (-(3 / 2 : ℝ)) / (genX0 μ - x) ^ 2)) x := by
  have hz := hasDerivAt_genZeta hμ hx hxp
  have hne := genZeta_ne hμ hx hxp
  have hd : genX0 μ - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxp)
  have hA := (hz.sub_const μ).inv hne
  have hB : HasDerivAt (fun y => (1 + μ) ^ (-(3 / 2 : ℝ)) / (genX0 μ - y))
      ((1 + μ) ^ (-(3 / 2 : ℝ)) / (genX0 μ - x) ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ => genX0 μ - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (genX0 μ)
    have h := (hasDerivAt_const x ((1 + μ) ^ (-(3 / 2 : ℝ)))).div h1 hd
    refine h.congr_deriv ?_
    ring
  have h := (hA.sub hB).const_mul μ
  have h' : HasDerivAt (genH0 μ) (μ * (-((μ / genZeta μ x - 1)⁻¹ * (1 / x - μ / (1 - x))) /
      (genZeta μ x - μ) ^ 2 - (1 + μ) ^ (-(3 / 2 : ℝ)) / (genX0 μ - x) ^ 2)) x := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [genH0, one_div, Pi.sub_apply, Pi.inv_apply]
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hxp] with y hy
  simp [genH0f, hy]

theorem hasDerivAt_smRem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) :
    HasDerivAt (smRem a b)
      (symE (a + b) (symX0 a b) x / (x * (1 - x)) *
        (symK a b - smW b / Real.sqrt (1 + b / a) + smW b / a * smTheta (b / a) x)) x := by
  have hμ : 0 < b / a := div_pos hb ha
  have hpe := genX0_eq_symX0 ha hb
  have hpI := symX0_mem ha hb
  have hxp' : x ≠ genX0 (b / a) := by rw [hpe]; exact hxp
  have hI := hasDerivAt_regIncBeta ha hb hx
  have hQ := hasDerivAt_smQ ha hb hx hxp
  have hE := hasDerivAt_symE (a + b) hpI hx
  have hH := hasDerivAt_genH0f hμ hx hxp'
  have h := (hI.sub hQ).add ((hE.const_mul (smW b / b)).mul hH)
  refine h.congr_deriv ?_
  have hz0 := (genZeta_spec hμ hx).1
  have hne := genZeta_ne hμ hx hxp'
  have h1 : (0 : ℝ) < 1 + b / a := by linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt (1 + b / a) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.2 h1
  have hσ2 : σ ^ 2 = 1 + b / a := by rw [hσdef]; exact Real.sq_sqrt h1.le
  have hH0 : genH0f (b / a) x = b / a * (1 / (genZeta (b / a) x - b / a) -
      (1 + b / a) ^ (-(3 / 2 : ℝ)) / (genX0 (b / a) - x)) := by
    simp [genH0f, hxp', genH0]
  have hc : (1 + b / a) ^ (-(3 / 2 : ℝ)) = 1 / σ ^ 3 := by
    rw [Real.rpow_neg h1.le, show (3 / 2 : ℝ) = 1 / 2 * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast h1.le, ← Real.sqrt_eq_rpow, one_div, hσdef]
  have hp : genX0 (b / a) = 1 / σ ^ 2 := by rw [genX0, hσ2]
  have hp' : symX0 a b = 1 / σ ^ 2 := by rw [← hpe, hp]
  have hμ' : b / a = σ ^ 2 - 1 := by linarith
  have hN : a + b = a * σ ^ 2 := by rw [hσ2]; field_simp
  have hb' : b = (σ ^ 2 - 1) * a := by rw [← hμ']; field_simp
  have hq : 1 - σ ^ 2 * x ≠ 0 := by
    intro h0; apply hxp; rw [hp']; field_simp; linarith
  have hμ0 : σ ^ 2 - 1 ≠ 0 := by rw [← hμ']; exact hμ.ne'
  rw [smTheta, ← hσdef, hH0, hc, hp, hp']
  rw [hp'] at hE
  generalize smW b = W
  generalize symK a b = K
  generalize symE (a + b) (1 / σ ^ 2) x = E
  rw [hμ'] at hne hz0
  rw [hN, hμ']
  generalize genZeta (σ ^ 2 - 1) x = ζ at *
  have key := smRem_alg (a := a) (σ := σ) (x := x) (ζ := ζ) (E := E) (W := W) (K := K) ha.ne'
    hσ0.ne' hμ0 hx.1.ne' (by linarith [hx.2]) hz0.ne' hne hq
  have hb'' : W / b = W / ((σ ^ 2 - 1) * a) := by rw [← hb']
  rw [hb'']
  linear_combination key

/-! ### Continuity and limits of the remainder -/

/-- `h̃ = h₀/μ` and `Θ` through `smCore`. -/
theorem smCore_x {μ x : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ genX0 μ) :
    |genH0 μ x| ≤ 45 * μ ∧
      |smTheta μ x - μ / (12 * Real.sqrt (1 + μ) ^ 3)| ≤ 141163 * |1 - (1 + μ) * x| := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := smRel hμ hx
  obtain ⟨c1, c2⟩ := smCore_mu hμ hμ1 a1 a2 a3 (a5 hxp) a4
  refine ⟨?_, c2⟩
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hs0 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 h1
  have hs2 : Real.sqrt (1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt h1.le
  have hpow : (1 + μ) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt (1 + μ) ^ 3 := by
    rw [Real.rpow_neg h1.le, show (3 / 2 : ℝ) = 1 / 2 * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast h1.le, ← Real.sqrt_eq_rpow, one_div]
  have hq0 : 1 - (1 + μ) * x ≠ 0 := by
    intro h; apply hxp; unfold genX0; field_simp; linarith
  have e : genH0 μ x = μ * (1 / (genZeta μ x - μ) -
      1 / (Real.sqrt (1 + μ) * (1 - (1 + μ) * x))) := by
    rw [genH0, hpow]
    congr 2
    have hd : genX0 μ - x = (1 - (1 + μ) * x) / Real.sqrt (1 + μ) ^ 2 := by
      rw [hs2, genX0]; field_simp
    rw [hd]
    field_simp
  rw [e, abs_mul, abs_of_pos hμ, mul_comm]
  exact mul_le_mul_of_nonneg_right c1 hμ.le

theorem genH0f_abs_le {μ x : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |genH0f μ x| ≤ 45 * μ := by
  have hpI := genX0_mem hμ
  by_cases hxp : x = genX0 μ
  · have hv : genH0f μ x = 1 / 3 * ((1 - μ) / Real.sqrt (1 + μ) - 1) := by simp [genH0f, hxp]
    rw [hv]
    refine le_of_tendsto (dlmf_8_18_17 hμ).abs ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hpI),
      self_mem_nhdsWithin] with y hy hne
    exact (smCore_x hμ hμ1 hy hne).1
  · simp only [genH0f, hxp, ↓reduceIte]
    exact (smCore_x hμ hμ1 hx hxp).1

theorem continuousAt_genH0f {μ x : ℝ} (hμ : 0 < μ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (genH0f μ) x := by
  by_cases hxp : x = genX0 μ
  · rw [hxp, continuousAt_iff_punctured_nhds]
    have hv : genH0f μ (genX0 μ) = 1 / 3 * ((1 - μ) / Real.sqrt (1 + μ) - 1) := by
      simp [genH0f]
    rw [hv]
    refine (dlmf_8_18_17 hμ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [genH0f, show y ≠ genX0 μ from hy]
  · exact (hasDerivAt_genH0f hμ hx hxp).continuousAt

theorem continuousAt_smQ {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ Ioo (0 : ℝ) 1) : ContinuousAt (smQ a b) x := by
  have hμ : 0 < b / a := div_pos hb ha
  have hμ1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hz0 := (genZeta_spec hμ hx).1
  have h1 : ContinuousAt (fun y => a * genZeta (b / a) y) x :=
    continuousAt_const.mul (continuousAt_genZeta hμ hμ1 hx)
  have h2 := (hasDerivAt_incGammaUpperR b (mul_pos ha hz0)).continuousAt
  exact (ContinuousAt.comp (g := incGammaUpperR b) (f := fun y => a * genZeta (b / a) y) h2 h1).div_const _

theorem continuousAt_smRem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ Ioo (0 : ℝ) 1) : ContinuousAt (smRem a b) x := by
  have hμ : 0 < b / a := div_pos hb ha
  have hpI := symX0_mem ha hb
  exact ((continuousAt_regIncBeta ha hb hx).sub (continuousAt_smQ ha hb hba hx)).add
    ((continuousAt_const.mul (hasDerivAt_symE (a + b) hpI hx).continuousAt).mul
      (continuousAt_genH0f hμ hx))

theorem tendsto_smRem_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Tendsto (smRem a b) (𝓝[>] 0) (𝓝 0) := by
  have hμ : 0 < b / a := div_pos hb ha
  have hμ1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hpI := symX0_mem ha hb
  have hN : 0 < a + b := by linarith
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (norm ∘ genH0f (b / a)) := by
    refine isBoundedUnder_of_eventually_le (a := 45 * (b / a)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [Function.comp, Real.norm_eq_abs]
    exact genH0f_abs_le hμ hμ1 hx
  have h3' : Tendsto (fun x => smW b / b * symE (a + b) (symX0 a b) x * genH0f (b / a) x)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((tendsto_symE_zero hN hpI).const_mul (smW b / b))
    rw [mul_zero] at h0
    exact h0.zero_mul_isBoundedUnder_le hbd
  have := ((tendsto_regIncBeta_zero ha hb).sub (tendsto_smQ_zero ha hb)).add h3'
  rwa [sub_zero, add_zero] at this

theorem tendsto_smRem_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Tendsto (smRem a b) (𝓝[<] 1) (𝓝 0) := by
  have hμ : 0 < b / a := div_pos hb ha
  have hμ1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hpI := symX0_mem ha hb
  have hN : 0 < a + b := by linarith
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝[<] 1) (norm ∘ genH0f (b / a)) := by
    refine isBoundedUnder_of_eventually_le (a := 45 * (b / a)) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [Function.comp, Real.norm_eq_abs]
    exact genH0f_abs_le hμ hμ1 hx
  have h3' : Tendsto (fun x => smW b / b * symE (a + b) (symX0 a b) x * genH0f (b / a) x)
      (𝓝[<] 1) (𝓝 0) := by
    have h0 := ((tendsto_symE_one hN hpI).const_mul (smW b / b))
    rw [mul_zero] at h0
    exact h0.zero_mul_isBoundedUnder_le hbd
  have := ((tendsto_regIncBeta_one ha hb).sub (tendsto_smQ_one ha hb)).add h3'
  rwa [sub_self, add_zero] at this

/-! ### The comparison argument -/

/-- `Θ* = μ/(12σ³)`. -/
noncomputable def smThetaS (μ : ℝ) : ℝ := μ / (12 * Real.sqrt (1 + μ) ^ 3)

/-- `κ = τ′/K`. -/
noncomputable def smKappa (a b : ℝ) : ℝ :=
  (symK a b - smW b / Real.sqrt (1 + b / a) + smW b / a * smThetaS (b / a)) / symK a b

/-- `V = R − κ I`. -/
noncomputable def smV (a b x : ℝ) : ℝ := smRem a b x - smKappa a b * regIncBeta a b x

theorem hasDerivAt_smV {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxp : x ≠ symX0 a b) :
    HasDerivAt (smV a b) (symE (a + b) (symX0 a b) x / (x * (1 - x)) *
      (smW b / a * (smTheta (b / a) x - smThetaS (b / a)))) x := by
  have h := (hasDerivAt_smRem ha hb hx hxp).sub
    ((hasDerivAt_regIncBeta ha hb hx).const_mul (smKappa a b))
  refine h.congr_deriv ?_
  have hK := (symK_pos ha hb).ne'
  have := hx.1.ne'
  have : 1 - x ≠ 0 := by linarith [hx.2]
  unfold smKappa
  field_simp
  ring

theorem smV_deriv_bound {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxp : x ≠ symX0 a b) :
    |symE (a + b) (symX0 a b) x / (x * (1 - x)) *
      (smW b / a * (smTheta (b / a) x - smThetaS (b / a)))| ≤
      141163 * smW b / a ^ 2 *
        (symE (a + b) (symX0 a b) x * (a * |1 - (1 + b / a) * x|) / (x * (1 - x))) := by
  have hμ : 0 < b / a := div_pos hb ha
  have hμ1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hpe := genX0_eq_symX0 ha hb
  have hc := (smCore_x hμ hμ1 hx (by rw [hpe]; exact hxp)).2
  have hE := symE_pos (a + b) (symX0 a b) x
  have hW := smW_pos hb
  have hxx : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  rw [abs_mul, abs_mul, abs_of_pos (div_pos hE hxx), abs_of_pos (div_pos hW ha)]
  unfold smThetaS
  calc symE (a + b) (symX0 a b) x / (x * (1 - x)) * (smW b / a *
        |smTheta (b / a) x - b / a / (12 * Real.sqrt (1 + b / a) ^ 3)|)
      ≤ symE (a + b) (symX0 a b) x / (x * (1 - x)) * (smW b / a *
        (141163 * |1 - (1 + b / a) * x|)) := by gcongr
    _ = _ := by field_simp

theorem hasDerivAt_const_mul_symE {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    HasDerivAt (fun y => c * symE (a + b) (symX0 a b) y)
      (c * (symE (a + b) (symX0 a b) x * (a * (1 - (1 + b / a) * x)) / (x * (1 - x)))) x := by
  have h := (hasDerivAt_symE (a + b) (symX0_mem ha hb) hx).const_mul c
  refine h.congr_deriv ?_
  rw [symE_deriv_eq hx]
  have e : (a + b) * (symX0 a b - x) = a * (1 - (1 + b / a) * x) := by
    unfold symX0; field_simp
  rw [e]

theorem continuousAt_smV {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ Ioo (0 : ℝ) 1) : ContinuousAt (smV a b) x :=
  (continuousAt_smRem ha hb hba hx).sub (continuousAt_const.mul (continuousAt_regIncBeta ha hb hx))

theorem sm_q_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x < symX0 a b) :
    0 < 1 - (1 + b / a) * x := by
  have h : (1 + b / a) * symX0 a b = 1 := by unfold symX0; field_simp
  have : (0 : ℝ) < 1 + b / a := by positivity
  nlinarith

theorem sm_q_neg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : symX0 a b < x) :
    1 - (1 + b / a) * x < 0 := by
  have h : (1 + b / a) * symX0 a b = 1 := by unfold symX0; field_simp
  have : (0 : ℝ) < 1 + b / a := by positivity
  nlinarith

theorem tendsto_smV_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Tendsto (smV a b) (𝓝[>] 0) (𝓝 0) := by
  have := (tendsto_smRem_zero ha hb hba).sub ((tendsto_regIncBeta_zero ha hb).const_mul
    (smKappa a b))
  rwa [mul_zero, sub_zero] at this

theorem tendsto_smV_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Tendsto (smV a b) (𝓝[<] 1) (𝓝 (-smKappa a b)) := by
  have := (tendsto_smRem_one ha hb hba).sub ((tendsto_regIncBeta_one ha hb).const_mul
    (smKappa a b))
  rwa [mul_one, zero_sub] at this

/-- On the left of `x₀`: `|V| ≤ cE`. -/
theorem smV_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) {s : ℝ} (hs : |s| = 1)
    {x : ℝ} (hx0 : 0 < x) (hxp : x ≤ symX0 a b) :
    0 ≤ 141163 * smW b / a ^ 2 * symE (a + b) (symX0 a b) x - s * smV a b x := by
  have hpI := symX0_mem ha hb
  have hN : 0 < a + b := by linarith
  have hI : ∀ y ∈ Ioo 0 (symX0 a b), y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨hy.1, lt_trans hy.2 hpI.2⟩
  have h := le_of_deriv_nonneg_Ioc (p := symX0 a b)
    (F := fun y => 141163 * smW b / a ^ 2 * symE (a + b) (symX0 a b) y - s * smV a b y)
    (L := 141163 * smW b / a ^ 2 * 0 - s * 0)
    (fun y hy => by
      have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_lt hy.2 hpI.2⟩
      exact ((hasDerivAt_const_mul_symE ha hb hyI _).continuousAt.sub
        (continuousAt_const.mul (continuousAt_smV ha hb hba hyI))).continuousWithinAt)
    (fun y hy => (hasDerivAt_const_mul_symE ha hb (hI y hy) _).sub
      ((hasDerivAt_smV ha hb (hI y hy) hy.2.ne).const_mul s))
    (fun y hy => by
      have hb' := smV_deriv_bound ha hb hba (hI y hy) hy.2.ne
      rw [abs_of_pos (sm_q_pos ha hb hy.2)] at hb'
      have h2 : |s * (symE (a + b) (symX0 a b) y / (y * (1 - y)) *
          (smW b / a * (smTheta (b / a) y - smThetaS (b / a))))| ≤
          141163 * smW b / a ^ 2 * (symE (a + b) (symX0 a b) y *
            (a * (1 - (1 + b / a) * y)) / (y * (1 - y))) := by
        rw [abs_mul, hs, one_mul]; exact hb'
      linarith [(abs_le.1 h2).2])
    ((((tendsto_symE_zero hN hpI).const_mul _).sub ((tendsto_smV_zero ha hb hba).const_mul s)))
    x ⟨hx0, hxp⟩
  simpa using h

/-- On the right of `x₀`: `|V + κ| ≤ cE`. -/
theorem smV_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) {s : ℝ} (hs : |s| = 1)
    {x : ℝ} (hxp : symX0 a b ≤ x) (hx1 : x < 1) :
    0 ≤ 141163 * smW b / a ^ 2 * symE (a + b) (symX0 a b) x -
      s * (smV a b x + smKappa a b) := by
  have hpI := symX0_mem ha hb
  have hN : 0 < a + b := by linarith
  have hI : ∀ y ∈ Ioo (symX0 a b) 1, y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨lt_trans hpI.1 hy.1, hy.2⟩
  have h := le_of_deriv_nonpos_Ico (p := symX0 a b)
    (F := fun y => 141163 * smW b / a ^ 2 * symE (a + b) (symX0 a b) y -
      s * (smV a b y + smKappa a b))
    (L := 141163 * smW b / a ^ 2 * 0 - s * (-smKappa a b + smKappa a b))
    (fun y hy => by
      have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hpI.1 hy.1, hy.2⟩
      exact ((hasDerivAt_const_mul_symE ha hb hyI _).continuousAt.sub
        (continuousAt_const.mul ((continuousAt_smV ha hb hba hyI).add
          continuousAt_const))).continuousWithinAt)
    (fun y hy => (hasDerivAt_const_mul_symE ha hb (hI y hy) _).sub
      (((hasDerivAt_smV ha hb (hI y hy) hy.1.ne').add_const _).const_mul s))
    (fun y hy => by
      have hb' := smV_deriv_bound ha hb hba (hI y hy) hy.1.ne'
      rw [abs_of_neg (sm_q_neg ha hb hy.1)] at hb'
      have h2 : |s * (symE (a + b) (symX0 a b) y / (y * (1 - y)) *
          (smW b / a * (smTheta (b / a) y - smThetaS (b / a))))| ≤
          141163 * smW b / a ^ 2 * (symE (a + b) (symX0 a b) y *
            (a * -(1 - (1 + b / a) * y)) / (y * (1 - y))) := by
        rw [abs_mul, hs, one_mul]; exact hb'
      have e : 141163 * smW b / a ^ 2 * (symE (a + b) (symX0 a b) y *
          (a * -(1 - (1 + b / a) * y)) / (y * (1 - y))) =
          -(141163 * smW b / a ^ 2 * (symE (a + b) (symX0 a b) y *
            (a * (1 - (1 + b / a) * y)) / (y * (1 - y)))) := by ring
      rw [e] at h2
      linarith [(abs_le.1 h2).1])
    ((((tendsto_symE_one hN hpI).const_mul _).sub
      (((tendsto_smV_one ha hb hba).add_const _).const_mul s)))
    x ⟨hxp, hx1⟩
  simpa using h

/-- **The remainder bound**: `|R| ≤ 3cE`, `c = 141163 W/a²`, for all `0 < b ≤ a`, `x ∈ (0, 1)`. -/
theorem smRem_bound {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |smRem a b x| ≤ 3 * (141163 * smW b / a ^ 2) * symE (a + b) (symX0 a b) x := by
  have hpI := symX0_mem ha hb
  have hE := symE_pos (a + b) (symX0 a b) x
  have hc : 0 ≤ 141163 * smW b / a ^ 2 := by have := smW_pos hb; positivity
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  -- at `x₀`
  have l1 := smV_left ha hb hba h1 hpI.1 le_rfl
  have l2 := smV_left ha hb hba hm1 hpI.1 le_rfl
  have r1 := smV_right ha hb hba h1 le_rfl hpI.2
  have r2 := smV_right ha hb hba hm1 le_rfl hpI.2
  rw [symE_self _ hpI] at l1 l2 r1 r2
  have hκ : |smKappa a b| ≤ 2 * (141163 * smW b / a ^ 2) := by
    rw [abs_le]; constructor <;> linarith
  have hκ' := abs_le.1 hκ
  obtain ⟨hI0, hI1⟩ := regIncBeta_mem ha hb hx
  have hR : smRem a b x = smV a b x + smKappa a b * regIncBeta a b x := by
    unfold smV; ring
  rw [hR]
  rcases le_total x (symX0 a b) with hxp | hxp
  · have a1 := smV_left ha hb hba h1 hx.1 hxp
    have a2 := smV_left ha hb hba hm1 hx.1 hxp
    have hch := regIncBeta_le_symE ha hb hx hxp
    have hprod : |smKappa a b * regIncBeta a b x| ≤
        2 * (141163 * smW b / a ^ 2) * symE (a + b) (symX0 a b) x := by
      rw [abs_mul, abs_of_nonneg hI0]
      exact mul_le_mul hκ hch hI0 (by positivity)
    have := abs_le.1 hprod
    rw [abs_le]; constructor <;> linarith
  · have a1 := smV_right ha hb hba h1 hxp hx.2
    have a2 := smV_right ha hb hba hm1 hxp hx.2
    have hch := one_sub_regIncBeta_le_symE ha hb hx hxp
    have hprod : |smKappa a b * (1 - regIncBeta a b x)| ≤
        2 * (141163 * smW b / a ^ 2) * symE (a + b) (symX0 a b) x := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - regIncBeta a b x)]
      exact mul_le_mul hκ hch (by linarith) (by positivity)
    have := abs_le.1 hprod
    rw [abs_le]; constructor <;> nlinarith

/-! ### DLMF 8.18.14 for `b ≤ a`, and for all `b` -/

/-- `W/b = (2πb)^{−1/2}/Γ*(b)`. -/
theorem smW_div {b : ℝ} (hb : 0 < b) :
    smW b / b = 1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ := by
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h2π : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  have hpow : b ^ (b - 1 / 2) = b ^ b / Real.sqrt b := by
    rw [Real.rpow_sub hb, Real.sqrt_eq_rpow]
  have hss : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  rw [smW, gammaStarR, hpow, Real.sqrt_mul (by positivity), inv_div]
  have e : 1 / (Real.sqrt (2 * π) * Real.sqrt b) *
      (Real.sqrt (2 * π) * Real.exp (-b) * (b ^ b / Real.sqrt b) / Real.Gamma b) =
      b ^ b * Real.exp (-b) / Real.Gamma b / (Real.sqrt b * Real.sqrt b) := by
    field_simp
  rw [e, hss]

/-- **DLMF 8.18.14** (`k = 0`) for `b ≤ a`: for all `0 < b ≤ a` and `x ∈ (0, 1)`,
`|I_x(a, b) − Q(b, aζ) + (2πb)^{−1/2}/Γ*(b) E h₀| ≤ 423489 (2πb)^{−1/2}/Γ*(b) E (b/a)/a`,
`E = (x/x₀)^a((1 − x)/(1 − x₀))^b`. In particular the expansion holds for bounded `b`. -/
theorem dlmf_8_18_14_small {a b x : ℝ} (hb : 0 < b) (hba : b ≤ a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |regIncBeta a b x - (incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b -
        1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ *
          ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) * genH0f (b / a) x)| ≤
      423489 * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹) *
        ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) * (b / a) / a := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have h := smRem_bound ha hb hba hx
  rw [← symE_eq_rpow ha hb hx, ← smW_div hb]
  have e : regIncBeta a b x - (incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b -
      smW b / b * symE (a + b) (symX0 a b) x * genH0f (b / a) x) = smRem a b x := by
    unfold smRem smQ; ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem sm_case_small {P E μ a : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : 0 < a) :
    423489 * P * E * μ / a ≤ 846978 * P * E * (μ / Real.sqrt (1 + μ)) / a := by
  have h1 : (0 : ℝ) < 1 + μ := by linarith
  have hs0 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 h1
  have hs2 : Real.sqrt (1 + μ) ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hk : μ ≤ 2 * (μ / Real.sqrt (1 + μ)) := by
    rw [mul_div_assoc', le_div_iff₀ hs0]; nlinarith
  have hPE : 0 ≤ P * E := mul_nonneg hP hE
  have h3 : P * E * μ ≤ P * E * (2 * (μ / Real.sqrt (1 + μ))) :=
    mul_le_mul_of_nonneg_left hk hPE
  rw [div_le_div_iff_of_pos_right ha]
  linarith

theorem sm_case_large {gi μ a b : ℝ} (ha : 0 < a) (hμ : 1 ≤ μ) (hb : b = μ * a)
    (hgi : 1 / 2 ≤ gi) :
    1 / (a * Real.sqrt a) ≤
      16 * (1 / Real.sqrt (2 * π * b) * gi) * (μ / Real.sqrt (1 + μ)) / a := by
  have hμ0 : 0 < μ := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsm : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ0
  have hs1 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  have hsm2 : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ0.le
  have h1 : Real.sqrt (1 + μ) ≤ 3 / 2 * Real.sqrt μ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hμ0.le]; nlinarith
  have h2 : Real.sqrt (2 * π * b) ≤ 3 * (Real.sqrt μ * Real.sqrt a) := by
    rw [hb, show 2 * π * (μ * a) = 2 * π * μ * a by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    have := sqrt_two_pi_le_three
    have hk : 0 ≤ Real.sqrt μ * Real.sqrt a := by positivity
    nlinarith
  have hsb : 0 < Real.sqrt (2 * π * b) := Real.sqrt_pos.2 (by rw [hb]; positivity)
  have hden : Real.sqrt (2 * π * b) * Real.sqrt (1 + μ) ≤
      3 * (Real.sqrt μ * Real.sqrt a) * (3 / 2 * Real.sqrt μ) :=
    mul_le_mul h2 h1 hs1.le (by positivity)
  have e : 16 * (1 / Real.sqrt (2 * π * b) * gi) * (μ / Real.sqrt (1 + μ)) / a =
      16 * gi * μ / (Real.sqrt (2 * π * b) * Real.sqrt (1 + μ)) / a := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) ha, one_mul, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc a * (Real.sqrt (2 * π * b) * Real.sqrt (1 + μ))
      ≤ a * (3 * (Real.sqrt μ * Real.sqrt a) * (3 / 2 * Real.sqrt μ)) :=
        mul_le_mul_of_nonneg_left hden ha.le
    _ = 9 / 2 * μ * (a * Real.sqrt a) := by
        have : a * (3 * (Real.sqrt μ * Real.sqrt a) * (3 / 2 * Real.sqrt μ)) =
            9 / 2 * (Real.sqrt μ * Real.sqrt μ) * (a * Real.sqrt a) := by ring
        rw [this, hsm2]
    _ ≤ 16 * gi * μ * (a * Real.sqrt a) := by
        have : 0 ≤ μ * (a * Real.sqrt a) := by positivity
        nlinarith

/-- **DLMF 8.18.14** (`k = 0`), uniformly in `b ∈ (0, ∞)` and `x ∈ (0, 1)`: as `a → ∞`,
`I_x(a, b) = Q(b, aζ) − (2πb)^{−1/2}/Γ*(b) E (h₀(ζ, μ) + O((μ/√(1 + μ))/a))`, `μ = b/a`,
`E = (x/x₀)^a((1 − x)/(1 − x₀))^b`. (The size of `h₀` is `μ/√(1 + μ)`: `h₀ = O(μ)` as `μ → 0`,
`h₀ ≍ √μ` as `μ → ∞`.) -/
theorem dlmf_8_18_14_uniform :
    ∃ C A₀ : ℝ, 0 < A₀ ∧ ∀ a b : ℝ, A₀ ≤ a → 0 < b → ∀ x ∈ Ioo (0 : ℝ) 1,
      |regIncBeta a b x - (incGammaUpperR b (a * genZeta (b / a) x) / Real.Gamma b -
          1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ *
            ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) * genH0f (b / a) x)| ≤
        C * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹) *
          ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
          (b / a / Real.sqrt (1 + b / a)) / a := by
  obtain ⟨C1, A1, hA1, h14⟩ := dlmf_8_18_14 (δ := 1) one_pos
  obtain ⟨Cg, Rg, hRg, hg⟩ := inv_gammaStarR_expansion 1
  refine ⟨846978 + 16 * |C1|, max A1 (max Rg (2 * |Cg| + 1)), lt_max_of_lt_left hA1, ?_⟩
  intro a b ha hb x hx
  have ha0 : 0 < a := lt_of_lt_of_le hA1 ((le_max_left _ _).trans ha)
  have hμ : 0 < b / a := div_pos hb ha0
  have hE := (symE_pos (a + b) (symX0 a b) x).le
  rw [symE_eq_rpow ha0 hb hx] at hE
  have hgs := gammaStarR_pos hb
  have hP : 0 ≤ 1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ := by positivity
  have hs1 : 0 < Real.sqrt (1 + b / a) := Real.sqrt_pos.2 (by linarith)
  have hX : 0 ≤ 1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ *
      ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
      (b / a / Real.sqrt (1 + b / a)) / a := by positivity
  rcases le_total b a with hba | hab
  · refine (dlmf_8_18_14_small hb hba hx).trans ?_
    refine (sm_case_small hP hE hμ ((div_le_one ha0).2 hba) ha0).trans ?_
    have : 846978 * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹) *
        ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
        (b / a / Real.sqrt (1 + b / a)) / a = 846978 * (1 / Real.sqrt (2 * π * b) *
        (gammaStarR b)⁻¹ * ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
        (b / a / Real.sqrt (1 + b / a)) / a) := by ring
    rw [this]
    have h2 : (846978 + 16 * |C1|) * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹) *
        ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
        (b / a / Real.sqrt (1 + b / a)) / a = (846978 + 16 * |C1|) *
        (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ *
        ((x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b) *
        (b / a / Real.sqrt (1 + b / a)) / a) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C1]) hX
  · have hμ1 : 1 ≤ b / a := (one_le_div ha0).2 hab
    have h := h14 a b ((le_max_left _ _).trans ha) hμ1 x hx
    refine h.trans ?_
    have hbR : Rg ≤ b := ((le_max_left _ _).trans ((le_max_right _ _).trans ha)).trans hab
    have hbC : 2 * |Cg| + 1 ≤ b :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ha)).trans hab
    have hgi := gen_gi hb (hg b hbR)
    have hgi' : 1 / 2 ≤ (gammaStarR b)⁻¹ := by
      have : |Cg| / b ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
      linarith [(abs_le.1 (hgi.trans this)).1]
    have hcl := sm_case_large (gi := (gammaStarR b)⁻¹) ha0 hμ1 (by field_simp) hgi'
    rw [rpow_neg_three_halves ha0]
    set E := (x / symX0 a b) ^ a * ((1 - x) / (1 - symX0 a b)) ^ b
    calc C1 * E * (1 / (a * Real.sqrt a)) ≤ |C1| * E * (1 / (a * Real.sqrt a)) := by
          gcongr; exact le_abs_self _
      _ ≤ |C1| * E * (16 * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹) *
          (b / a / Real.sqrt (1 + b / a)) / a) :=
          mul_le_mul_of_nonneg_left hcl (by positivity)
      _ = 16 * |C1| * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ * E *
          (b / a / Real.sqrt (1 + b / a)) / a) := by ring
      _ ≤ (846978 + 16 * |C1|) * (1 / Real.sqrt (2 * π * b) * (gammaStarR b)⁻¹ * E *
          (b / a / Real.sqrt (1 + b / a)) / a) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring

end Azurite.DLMF
