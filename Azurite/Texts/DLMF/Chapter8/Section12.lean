/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11SaddleExt
public import Azurite.Texts.DLMF.Chapter8.Section11Uniform

@[expose] public section

/-!
# DLMF §8.12: uniform asymptotic expansions for large parameter — the variable `η`

Formalization of <https://dlmf.nist.gov/8.12>, equations 8.12.1–8.12.4.

* 8.12.1: `λ = z/a` and `η = (2(λ − 1 − ln λ))^{1/2}`, the branch continuous at `λ = 1` with
  `η ∼ λ − 1`. We write `η = (λ − 1) (2φ(λ))^{1/2}` with
  `φ(λ) = (λ − 1 − ln λ)/(λ − 1)²` (`etaPhi`, holomorphic on the slit plane as an iterated
  `dslope`, `φ(1) = 1/2`), so `η` (`etaFun`) is holomorphic on the open set `etaDom` where
  `2φ(λ)` avoids `(−∞, 0]`; it contains `(0, ∞)`. `etaFun_sq`: `η² = 2(λ − 1 − ln λ)`;
  for real `λ > 0`, `η` is real with the sign of `λ − 1` (`dlmf_8_12_1`).
* 8.12.2: `dη/dλ = (λ − 1)/(λη)` (`dlmf_8_12_2`), and `dη/dλ = 1` at `λ = 1`.
* 8.12.3–8.12.4: `S(a, η)` (`etaS a λ`, as a function of `λ`) is defined by 8.12.4,
  `Q(a, z) = ½ erfc(η (a/2)^{1/2}) + S`; 8.12.3 `P(a, z) = ½ erfc(−η (a/2)^{1/2}) − S` follows
  from `P + Q = 1` and `erfc(−x) = 2 − erfc x`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### `φ` and `η` -/

/-- `λ − 1 − ln λ`. -/
noncomputable def etaP (l : ℂ) : ℂ := l - 1 - Complex.log l

/-- `φ(λ) = (λ − 1 − ln λ)/(λ − 1)²`, extended holomorphically to `λ = 1` (value `1/2`). -/
noncomputable def etaPhi (l : ℂ) : ℂ := dslope (dslope etaP 1) 1 l

/-- **DLMF 8.12.1**: `η = (λ − 1)(2φ(λ))^{1/2}`, the branch of `(2(λ − 1 − ln λ))^{1/2}` that
is continuous at `λ = 1` with `η ∼ λ − 1`. -/
noncomputable def etaFun (l : ℂ) : ℂ := (l - 1) * (2 * etaPhi l) ^ (1 / 2 : ℂ)

/-- The open set on which `η` is holomorphic: `λ` and `2φ(λ)` off `(−∞, 0]`. -/
def etaDom : Set ℂ := {l | l ∈ slitPlane ∧ 2 * etaPhi l ∈ slitPlane}

theorem etaP_one : etaP 1 = 0 := by simp [etaP]

theorem hasDerivAt_etaP {l : ℂ} (hl : l ∈ slitPlane) :
    HasDerivAt etaP (1 - l⁻¹) l := by
  have h := ((hasDerivAt_id' (x := l)).sub_const 1).sub (Complex.hasDerivAt_log hl)
  exact h

theorem differentiableOn_etaP : DifferentiableOn ℂ etaP slitPlane := fun _ hl =>
  (hasDerivAt_etaP hl).differentiableAt.differentiableWithinAt

theorem slitPlane_mem_nhds_one : slitPlane ∈ 𝓝 (1 : ℂ) :=
  isOpen_slitPlane.mem_nhds one_mem_slitPlane

theorem differentiableOn_etaPhi : DifferentiableOn ℂ etaPhi slitPlane := by
  unfold etaPhi
  rw [Complex.differentiableOn_dslope slitPlane_mem_nhds_one,
    Complex.differentiableOn_dslope slitPlane_mem_nhds_one]
  exact differentiableOn_etaP

theorem etaPhi_of_ne {l : ℂ} (hl : l ≠ 1) : etaPhi l = etaP l / (l - 1) ^ 2 := by
  have hd : deriv etaP 1 = 0 := by
    rw [(hasDerivAt_etaP one_mem_slitPlane).deriv]; simp
  rw [etaPhi, dslope_of_ne _ hl, slope_def_field, dslope_same, hd, dslope_of_ne _ hl,
    slope_def_field, etaP_one, sub_zero, sub_zero, div_div, sq]

/-- `φ` at a real point `t ≠ 1`. -/
theorem etaPhi_ofReal_of_ne {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    etaPhi t = (((t - 1 - Real.log t) / (t - 1) ^ 2 : ℝ) : ℂ) := by
  rw [etaPhi_of_ne (by exact_mod_cast h1), etaP, ← ofReal_log ht.le]
  push_cast; ring

/-- `(t − 1 − ln t)/(t − 1)² → 1/2` as `t → 1`. -/
theorem tendsto_etaPhi_real :
    Tendsto (fun t : ℝ => (t - 1 - Real.log t) / (t - 1) ^ 2) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  have key : ∀ t : ℝ, |t - 1| ≤ 1 / 2 → t ≠ 1 →
      |(t - 1 - Real.log t) / (t - 1) ^ 2 - 1 / 2| ≤ |t - 1| / 3 + 2 * (t - 1) ^ 2 := by
    intro t ht h1
    set v := t - 1 with hv
    have hv0 : v ≠ 0 := sub_ne_zero.mpr h1
    have h := abs_log_one_add_sub_le ht
    rw [show 1 + v = t by ring] at h
    have hv2 : 0 < v ^ 2 := by positivity
    have heq : (t - 1 - Real.log t) / (t - 1) ^ 2 - 1 / 2 =
        (-(Real.log t - v + v ^ 2 / 2 - v ^ 3 / 3) - v ^ 3 / 3) / v ^ 2 := by
      rw [← hv]; field_simp; ring
    rw [heq, abs_div, abs_of_pos hv2, div_le_iff₀ hv2]
    calc |-(Real.log t - v + v ^ 2 / 2 - v ^ 3 / 3) - v ^ 3 / 3|
        ≤ |Real.log t - v + v ^ 2 / 2 - v ^ 3 / 3| + |v ^ 3 / 3| := by
          refine (abs_sub _ _).trans ?_; rw [abs_neg]
      _ ≤ 2 * v ^ 4 + |v| ^ 3 / 3 := by
          gcongr; rw [abs_div, abs_pow]; norm_num
      _ = (|v| / 3 + 2 * v ^ 2) * v ^ 2 := by
          have : |v| ^ 3 = |v| * v ^ 2 := by rw [← sq_abs]; ring
          rw [this]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t => |t - 1| / 3 + 2 * (t - 1) ^ 2) ?_ ?_
  · have hn : ∀ᶠ t in 𝓝[≠] (1 : ℝ), |t - 1| ≤ 1 / 2 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Metric.closedBall (1 : ℝ) (1 / 2) :=
        Metric.closedBall_mem_nhds _ (by norm_num)
      filter_upwards [this] with t ht
      rwa [Metric.mem_closedBall, Real.dist_eq] at ht
    filter_upwards [hn, self_mem_nhdsWithin] with t ht h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact key t ht h1
  · have : Tendsto (fun t : ℝ => |t - 1| / 3 + 2 * (t - 1) ^ 2) (𝓝 1) (𝓝 (|1 - 1| / 3 + 2 * (1 - 1) ^ 2)) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const 3 |>.add
        ((continuous_id.sub continuous_const).pow 2 |>.const_mul 2)).tendsto 1
    simp only [sub_self, abs_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem etaPhi_one : etaPhi 1 = 1 / 2 := by
  have hc : ContinuousAt etaPhi 1 :=
    (differentiableOn_etaPhi.differentiableAt slitPlane_mem_nhds_one).continuousAt
  have h1 : Tendsto (fun t : ℝ => etaPhi t) (𝓝[≠] 1) (𝓝 (etaPhi 1)) := by
    have := hc.tendsto.comp (Complex.continuous_ofReal.tendsto (1 : ℝ))
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => etaPhi t) (𝓝[≠] 1) (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have hev : ∀ᶠ t in 𝓝[≠] (1 : ℝ),
        (((t - 1 - Real.log t) / (t - 1) ^ 2 : ℝ) : ℂ) = etaPhi t := by
      have hpos : ∀ᶠ t in 𝓝[≠] (1 : ℝ), 0 < t :=
        eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht h1
      exact (etaPhi_ofReal_of_ne ht h1).symm
    exact ((Complex.continuous_ofReal.tendsto _).comp tendsto_etaPhi_real).congr' hev
  have := tendsto_nhds_unique h1 h2
  rw [this]; push_cast; ring

/-- For real `t > 0`, `φ(t)` is a positive real number. -/
theorem etaPhi_ofReal_pos {t : ℝ} (ht : 0 < t) :
    ∃ p : ℝ, 0 < p ∧ etaPhi t = p := by
  by_cases h1 : t = 1
  · subst h1; exact ⟨1 / 2, by norm_num, by rw [ofReal_one, etaPhi_one]; push_cast; ring⟩
  · refine ⟨_, ?_, etaPhi_ofReal_of_ne ht h1⟩
    have hlog : Real.log t < t - 1 := Real.log_lt_sub_one_of_pos ht h1
    have hsq : 0 < (t - 1) ^ 2 := by
      have : t - 1 ≠ 0 := sub_ne_zero.mpr h1
      positivity
    exact div_pos (by linarith) hsq

theorem ofReal_mem_etaDom {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ etaDom := by
  obtain ⟨p, hp, hpt⟩ := etaPhi_ofReal_pos ht
  refine ⟨ofReal_mem_slitPlane.mpr ht, ?_⟩
  rw [hpt, show (2 : ℂ) * p = ((2 * p : ℝ) : ℂ) by push_cast; ring]
  exact ofReal_mem_slitPlane.mpr (by positivity)

theorem one_mem_etaDom : (1 : ℂ) ∈ etaDom := by
  simpa using ofReal_mem_etaDom one_pos

theorem isOpen_etaDom : IsOpen etaDom := by
  have := (continuousOn_const.mul differentiableOn_etaPhi.continuousOn :
    ContinuousOn (fun l => 2 * etaPhi l) slitPlane).isOpen_inter_preimage
    isOpen_slitPlane isOpen_slitPlane
  exact this

theorem etaDom_subset_slitPlane : etaDom ⊆ slitPlane := fun _ h => h.1

theorem etaDom_mem_nhds {l : ℂ} (hl : l ∈ etaDom) : etaDom ∈ 𝓝 l :=
  isOpen_etaDom.mem_nhds hl

/-- `(2φ)^{1/2}`, which is `η/(λ − 1)`. -/
noncomputable def etaH0 (l : ℂ) : ℂ := (2 * etaPhi l) ^ (1 / 2 : ℂ)

theorem etaFun_eq (l : ℂ) : etaFun l = (l - 1) * etaH0 l := rfl

theorem hasDerivAt_etaH0 {l : ℂ} (hl : l ∈ etaDom) :
    HasDerivAt etaH0 ((1 / 2 : ℂ) * (2 * etaPhi l) ^ ((1 / 2 : ℂ) - 1) *
      (2 * deriv etaPhi l)) l := by
  have hphi : HasDerivAt etaPhi (deriv etaPhi l) l :=
    (differentiableOn_etaPhi.differentiableAt
      (isOpen_slitPlane.mem_nhds hl.1)).hasDerivAt
  exact (hphi.const_mul 2).cpow_const hl.2

theorem differentiableOn_etaH0 : DifferentiableOn ℂ etaH0 etaDom := fun _ hl =>
  (hasDerivAt_etaH0 hl).differentiableAt.differentiableWithinAt

theorem differentiableOn_etaFun : DifferentiableOn ℂ etaFun etaDom := by
  intro l hl
  have := ((hasDerivAt_id l).sub_const 1).mul (hasDerivAt_etaH0 hl)
  exact this.differentiableAt.differentiableWithinAt

theorem etaH0_ne_zero {l : ℂ} (hl : l ∈ etaDom) : etaH0 l ≠ 0 := by
  rw [etaH0, Ne, Complex.cpow_eq_zero_iff]
  exact fun h => slitPlane_ne_zero hl.2 h.1

theorem etaH0_one : etaH0 1 = 1 := by
  rw [etaH0, etaPhi_one]; norm_num

theorem etaH0_sq (l : ℂ) : etaH0 l ^ 2 = 2 * etaPhi l := by
  have h := Complex.cpow_nat_inv_pow (2 * etaPhi l) (n := 2) (by norm_num)
  rw [etaH0, one_div]
  exact_mod_cast h

/-- **DLMF 8.12.1**: `η² = 2(λ − 1 − ln λ)`. -/
theorem etaFun_sq (l : ℂ) : etaFun l ^ 2 = 2 * etaP l := by
  rw [etaFun_eq, mul_pow, etaH0_sq]
  by_cases h1 : l = 1
  · subst h1; simp [etaP_one]
  · rw [etaPhi_of_ne h1]
    have : (l - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h1)
    field_simp

theorem etaFun_one : etaFun 1 = 0 := by simp [etaFun]

theorem etaFun_ne_zero {l : ℂ} (hl : l ∈ etaDom) (h1 : l ≠ 1) : etaFun l ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr h1) (etaH0_ne_zero hl)

/-- For real `t > 0`, `η(t)` is real: `η(t) = (t − 1) √(2φ(t))`. -/
theorem etaFun_ofReal {t : ℝ} (ht : 0 < t) :
    ∃ p : ℝ, 0 < p ∧ etaH0 t = p ∧ etaFun t = ((t - 1) * p : ℝ) := by
  obtain ⟨q, hq, hqt⟩ := etaPhi_ofReal_pos ht
  have hH : etaH0 t = (Real.sqrt (2 * q) : ℂ) := by
    rw [etaH0, hqt, show (2 : ℂ) * q = ((2 * q : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  refine ⟨Real.sqrt (2 * q), by positivity, hH, ?_⟩
  rw [etaFun_eq, hH]
  push_cast; ring

/-- **DLMF 8.12.1**: for real `λ > 0`, `η` is real, `η² = 2(λ − 1 − ln λ)`, and `η` has the sign
of `λ − 1`. -/
theorem dlmf_8_12_1 {t : ℝ} (ht : 0 < t) :
    ∃ e : ℝ, etaFun t = e ∧ e ^ 2 = 2 * (t - 1 - Real.log t) ∧ 0 ≤ e * (t - 1) := by
  obtain ⟨p, hp, -, he⟩ := etaFun_ofReal ht
  refine ⟨(t - 1) * p, he, ?_, by nlinarith [sq_nonneg (t - 1)]⟩
  have h := etaFun_sq t
  rw [he, etaP, ← ofReal_log ht.le] at h
  exact_mod_cast h

/-- **DLMF 8.12.1**: the branch is continuous at `λ = 1` with `η ∼ λ − 1`. -/
theorem dlmf_8_12_1_branch :
    Tendsto (fun l => etaFun l / (l - 1)) (𝓝[≠] 1) (𝓝 1) := by
  have hc : ContinuousAt etaH0 1 :=
    (differentiableOn_etaH0.differentiableAt (etaDom_mem_nhds one_mem_etaDom)).continuousAt
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  rw [etaH0_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  rw [etaFun_eq, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hl)]

theorem hasDerivAt_etaFun {l : ℂ} (hl : l ∈ etaDom) :
    HasDerivAt etaFun (deriv etaFun l) l :=
  (differentiableOn_etaFun.differentiableAt (etaDom_mem_nhds hl)).hasDerivAt

/-- **DLMF 8.12.2**: `dη/dλ = (λ − 1)/(λη)` (`λ ≠ 1`). -/
theorem dlmf_8_12_2 {l : ℂ} (hl : l ∈ etaDom) (h1 : l ≠ 1) :
    HasDerivAt etaFun ((l - 1) / (l * etaFun l)) l := by
  have hd := hasDerivAt_etaFun hl
  have hsq := hd.pow 2
  have hfun : (etaFun ^ 2) = fun w => 2 * etaP w :=
    funext fun w => by rw [Pi.pow_apply, etaFun_sq]
  rw [hfun] at hsq
  have heq := hsq.unique ((hasDerivAt_etaP hl.1).const_mul 2)
  simp only [Nat.cast_ofNat] at heq
  have hη := etaFun_ne_zero hl h1
  have hl0 : l ≠ 0 := slitPlane_ne_zero hl.1
  have h2 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
  have : deriv etaFun l = (l - 1) / (l * etaFun l) := by
    rw [eq_div_iff (mul_ne_zero hl0 hη)]
    linear_combination (l / 2) * heq - h2
  rwa [this] at hd

theorem deriv_etaFun_of_ne {l : ℂ} (hl : l ∈ etaDom) (h1 : l ≠ 1) :
    deriv etaFun l = (l - 1) / (l * etaFun l) := (dlmf_8_12_2 hl h1).deriv

/-- `dη/dλ = 1` at `λ = 1`. -/
theorem deriv_etaFun_one : deriv etaFun 1 = 1 := by
  have h := ((hasDerivAt_id' (x := (1 : ℂ))).sub_const 1).mul
    (hasDerivAt_etaH0 one_mem_etaDom)
  have h' : HasDerivAt etaFun _ 1 := h
  rw [h'.deriv, etaH0_one]; simp

/-- For real `t > 0`, `dη/dλ` is a positive real number. -/
theorem deriv_etaFun_ofReal {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ deriv etaFun t = d := by
  by_cases h1 : t = 1
  · subst h1; exact ⟨1, one_pos, by rw [ofReal_one, deriv_etaFun_one]⟩
  · obtain ⟨p, hp, -, he⟩ := etaFun_ofReal ht
    refine ⟨1 / (t * p), by positivity, ?_⟩
    rw [deriv_etaFun_of_ne (ofReal_mem_etaDom ht) (by exact_mod_cast h1), he]
    have : ((t : ℂ) - 1) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h1
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp

/-- The open set where `η` is holomorphic with `dη/dλ ≠ 0`; it contains `(0, ∞)`. -/
def etaDom' : Set ℂ := {l | l ∈ etaDom ∧ deriv etaFun l ≠ 0}

theorem isOpen_etaDom' : IsOpen etaDom' := by
  have hc : ContinuousOn (deriv etaFun) etaDom :=
    (differentiableOn_etaFun.deriv isOpen_etaDom).continuousOn
  exact hc.isOpen_inter_preimage isOpen_etaDom isOpen_compl_singleton

theorem ofReal_mem_etaDom' {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ etaDom' := by
  obtain ⟨d, hd, hdt⟩ := deriv_etaFun_ofReal ht
  exact ⟨ofReal_mem_etaDom ht, by rw [hdt]; exact_mod_cast hd.ne'⟩

theorem one_mem_etaDom' : (1 : ℂ) ∈ etaDom' := by
  simpa using ofReal_mem_etaDom' one_pos

theorem etaDom'_subset : etaDom' ⊆ etaDom := fun _ h => h.1

/-! ### `S(a, η)`: 8.12.3–8.12.4 -/

/-- **DLMF 8.12.4** (definition of `S(a, η)`, as a function of `λ = z/a`):
`S = Q(a, aλ) − ½ erfc(η (a/2)^{1/2})`. -/
noncomputable def etaS (a l : ℂ) : ℂ :=
  incGammaQ a (a * l) - erfc (etaFun l * (a / 2) ^ (1 / 2 : ℂ)) / 2

/-- **DLMF 8.12.4**: `Q(a, z) = ½ erfc(η (a/2)^{1/2}) + S(a, η)`, `λ = z/a`. -/
theorem dlmf_8_12_4 (a l : ℂ) :
    incGammaQ a (a * l) = erfc (etaFun l * (a / 2) ^ (1 / 2 : ℂ)) / 2 + etaS a l := by
  rw [etaS]; ring

/-- **DLMF 8.12.3**: `P(a, z) = ½ erfc(−η (a/2)^{1/2}) − S(a, η)` (`ℜa > 0`, `z ∉ (−∞, 0]`). -/
theorem dlmf_8_12_3 {a l : ℂ} (ha : 0 < a.re) (hz : a * l ∈ slitPlane) :
    incGammaP a (a * l) = erfc (-(etaFun l * (a / 2) ^ (1 / 2 : ℂ))) / 2 - etaS a l := by
  have h := dlmf_8_2_5 ha hz
  rw [erfc_neg, etaS]
  linear_combination h

end Azurite.DLMF
