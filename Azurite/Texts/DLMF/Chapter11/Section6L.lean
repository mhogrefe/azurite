/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section9
public import Azurite.Texts.DLMF.Chapter10.Section32
public import Azurite.Texts.DLMF.Chapter11.Section6Large

@[expose] public section

/-!
# DLMF §11.6(iii) Large `|ν|`, fixed `z/ν`: 11.6.9

`𝐋_ν(λν) ∼ I_ν(λν)`, `λ > 0`, `|ph ν| ≤ ½π − δ` (`dlmf_11_6_9`), that is, `𝐌_ν(λν)/I_ν(λν) → 0`. By 11.6.7 `𝐌_ν(λν)` is `O` of the prefactor
`P = (½λν)^{ν−1}/(√πΓ(ν+½))`; by 10.32.2 `I_ν(λν) = ½λνP·∫_{−1}^1 e^{νφ(t)}(1 − t²)^{−½}dt`, `φ(t) = λt + ln(1 − t²)`. The path passes the maximum
`t₀ = λ/(1 + (1 + λ²)^½)` of `φ`, so the integral is `e^{νφ(t₀)}(cν^{−½} + O(1/ν))`, `c > 0`.

**Laplace's method at an interior maximum, complex large parameter** (`laplace_side`): on one side, with `ψ = φ(t₀) − φ`,
`∫ e^{−νψ}κψ′/√ψ du = κ(π/ν)^½` exactly, and `|q − κψ′/√ψ| ≤ Cψ′` bounds the rest by `C/ℜν`. No inverse function is needed.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### One side of the maximum -/

/-- `ψ′ = uk(u)`: `ψ` is increasing, positive, and maps `(0, B)` onto `(0, ∞)`. -/
theorem side_props {B : ℝ} (hB : 0 < B) {ψ k : ℝ → ℝ} (hd : ∀ u ∈ Ico 0 B, HasDerivAt ψ (u * k u) u) (h0 : ψ 0 = 0) (hk : ∀ u ∈ Ico 0 B, 0 < k u)
    (ht : Tendsto ψ (𝓝[<] B) atTop) : StrictMonoOn ψ (Ico 0 B) ∧ (∀ u ∈ Ioo 0 B, 0 < ψ u) ∧ ψ '' Ioo 0 B = Ioi 0 := by
  have hc : ContinuousOn ψ (Ico 0 B) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hm : StrictMonoOn ψ (Ico 0 B) := strictMonoOn_of_deriv_pos (convex_Ico 0 B) hc fun u hu => by
    rw [interior_Ico] at hu
    rw [(hd u ⟨hu.1.le, hu.2⟩).deriv]; exact mul_pos hu.1 (hk u ⟨hu.1.le, hu.2⟩)
  have hp : ∀ u ∈ Ioo 0 B, 0 < ψ u := fun u hu => by
    rw [← h0]; exact hm (left_mem_Ico.2 hB) ⟨hu.1.le, hu.2⟩ hu.1
  refine ⟨hm, hp, Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hp u hu) fun v hv => ?_⟩
  have hv0 : 0 < v := hv
  obtain ⟨b, hb1, hb2⟩ := ((ht.eventually_gt_atTop v).and (Ioo_mem_nhdsLT hB)).exists
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hb2.1.le (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt hb2.2⟩) ⟨by rw [h0]; exact hv0.le, hb1.le⟩
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => ?_, hu.2.trans_lt hb2.2⟩, rfl⟩
  rw [← h, h0] at hv0; exact lt_irrefl _ hv0

/-- `|q − κψ′/√ψ| ≤ Cψ′`, `κ = q(0)/√(2k(0))`. -/
theorem side_bound {B : ℝ} (hB : 0 < B) {ψ k q : ℝ → ℝ} (hd : ∀ u ∈ Ico 0 B, HasDerivAt ψ (u * k u) u) (h0 : ψ 0 = 0) (hk : ∀ u ∈ Ico 0 B, 0 < k u)
    (ht : Tendsto ψ (𝓝[<] B) atTop) {Q : ℝ} (hq : ∀ u ∈ Ioo 0 B, 0 ≤ q u ∧ q u ≤ Q * k u) (hq0 : 0 ≤ q 0) (hkd : DifferentiableAt ℝ k 0)
    (hqd : DifferentiableAt ℝ q 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo 0 B, |q u - q 0 / √(2 * k 0) * (u * k u) / √(ψ u)| ≤ C * (u * k u) := by
  obtain ⟨hm, hp, -⟩ := side_props hB hd h0 hk ht
  set a := k 0 with ha
  have ha0 : 0 < a := hk 0 (left_mem_Ico.2 hB)
  set b := √(a / 2) with hb
  have hb0 : 0 < b := by positivity
  have hb2 : a = 2 * b ^ 2 := by rw [hb, Real.sq_sqrt (by positivity)]; ring
  have hs2 : √(2 * a) = 2 * b := by rw [hb2, show 2 * (2 * b ^ 2) = (2 * b) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set κ := q 0 / √(2 * a) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  -- Lipschitz bounds at `0`
  obtain ⟨L₁, hL₁⟩ := hkd.hasDerivAt.isBigO_sub.bound
  obtain ⟨L₂, hL₂⟩ := hqd.hasDerivAt.isBigO_sub.bound
  set L := max (max L₁ L₂) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hsmall : ∀ᶠ u : ℝ in 𝓝 0, L * |u| ≤ a / 2 := by
    have : Tendsto (fun u : ℝ => L * |u|) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun u : ℝ => L * |u| := by fun_prop
      simpa using h.tendsto 0
    exact this.eventually_le_const (by positivity)
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff.1 (hL₁.and (hL₂.and hsmall))
  set δ := min (δ₀ / 2) (B / 2)
  have hδ0 : 0 < δ := by positivity
  have hδB : δ < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hloc : ∀ u ∈ Icc 0 δ, |k u - a| ≤ L * u ∧ |q u - q 0| ≤ L * u ∧ a / 2 ≤ k u := fun u hu => by
    have h1 := hδ (y := u) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) (by linarith))
    obtain ⟨h1, h2, h3⟩ := h1
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1] at h1 h2
    rw [abs_of_nonneg hu.1] at h3
    have h4 : |k u - a| ≤ L * u := h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hu.1)
    refine ⟨h4, h2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hu.1), ?_⟩
    linarith [(abs_le.1 (h4.trans h3)).1]
  -- `|ψ − b²u²| ≤ Lu³`
  have hψ : ∀ u ∈ Icc 0 δ, |ψ u - b ^ 2 * u ^ 2| ≤ L * u ^ 3 := fun u hu => by
    have hmem : ∀ v ∈ Icc 0 u, v ∈ Ico 0 B := fun v hv => ⟨hv.1, (hv.2.trans hu.2).trans_lt hδB⟩
    have h1 : ∀ v ∈ Icc 0 u, HasDerivWithinAt (fun v => ψ v - b ^ 2 * v ^ 2) (v * k v - b ^ 2 * (2 * v)) (Icc 0 u) v := fun v hv => by
      have h2 := (hd v (hmem v hv)).sub ((hasDerivAt_pow 2 v).const_mul (b ^ 2))
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      push_cast; ring
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment' h1 (C := L * u ^ 2) (fun v hv => by
      obtain ⟨h4, -, -⟩ := hloc v ⟨hv.1, hv.2.le.trans hu.2⟩
      rw [show v * k v - b ^ 2 * (2 * v) = v * (k v - a) by rw [hb2]; ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv.1]
      calc v * |k v - a| ≤ u * (L * u) := mul_le_mul hv.2.le (h4.trans (mul_le_mul_of_nonneg_left hv.2.le hL0)) (abs_nonneg _) hu.1
        _ = _ := by ring) u (right_mem_Icc.2 hu.1)
    rw [h0, Real.norm_eq_abs] at h3
    simp only [sub_zero] at h3
    norm_num at h3
    calc _ ≤ L * u ^ 2 * u := h3
      _ = _ := by ring
  -- a smaller interval where `ψ ≥ ¼b²u²`
  have hψge : ∀ u ∈ Icc 0 δ, b ^ 2 / 4 * u ^ 2 ≤ ψ u := fun u hu => by
    have hu2 : u < δ₀ := lt_of_le_of_lt (hu.2.trans (min_le_left _ _)) (by linarith)
    have h1 := (hδ (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu2)).2.2
    rw [abs_of_nonneg hu.1] at h1
    have hmem : ∀ v ∈ Icc 0 u, v ∈ Ico 0 B := fun v hv => ⟨hv.1, (hv.2.trans hu.2).trans_lt hδB⟩
    -- `ψ′ ≥ ½av = b²v`
    have hmono : MonotoneOn (fun v => ψ v - b ^ 2 / 2 * v ^ 2) (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun v hv => ((hd v (hmem v hv)).continuousAt.sub (by fun_prop)).continuousWithinAt)
        (fun v hv => ?_) fun v hv => ?_
      · rw [interior_Icc] at hv
        exact ((hd v (hmem v ⟨hv.1.le, hv.2.le⟩)).differentiableAt.sub (by fun_prop)).differentiableWithinAt
      · rw [interior_Icc] at hv
        have h2 := (hd v (hmem v ⟨hv.1.le, hv.2.le⟩)).sub ((hasDerivAt_pow 2 v).const_mul (b ^ 2 / 2))
        have h3 : deriv (fun v => ψ v - b ^ 2 / 2 * v ^ 2) v = v * k v - b ^ 2 * v := (h2.congr_deriv (by push_cast; ring)).deriv
        rw [h3]
        have h4 := (hloc v ⟨hv.1.le, hv.2.le.trans hu.2⟩).2.2
        have : 0 ≤ v * (k v - b ^ 2) := mul_nonneg hv.1.le (by rw [hb2] at h4; linarith)
        linarith
    have h5 := hmono (left_mem_Icc.2 hu.1) (right_mem_Icc.2 hu.1) hu.1
    simp only [h0] at h5
    nlinarith [sq_nonneg (b * u)]
  set C₁ := (L + (q 0 * L / b + q 0 * L / (2 * b)) * (2 / b)) * (2 / a)
  set C₂ := |Q| / δ + κ / √(ψ δ)
  have hψδ : 0 < ψ δ := hp δ ⟨hδ0, hδB⟩
  refine ⟨max C₁ C₂, le_max_of_le_left (by positivity), fun u hu => ?_⟩
  have hku := hk u ⟨hu.1.le, hu.2⟩
  have hw : 0 < u * k u := mul_pos hu.1 hku
  rcases le_total u δ with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hw.le)
    have hu' : u ∈ Icc 0 δ := ⟨hu.1.le, h⟩
    obtain ⟨h1, h2, h3⟩ := hloc u hu'
    have h4 := hψ u hu'
    set r := √(ψ u) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (hp u hu)
    have hr2 : r ^ 2 = ψ u := Real.sq_sqrt (hp u hu).le
    have hrge : b / 2 * u ≤ r := Real.le_sqrt_of_sq_le (by have := hψge u hu'; nlinarith)
    -- `|r − bu| ≤ Lu²/b`
    have h5 : |r - b * u| ≤ L * u ^ 2 / b := by
      have h6 : |r - b * u| * (r + b * u) ≤ L * u ^ 3 := by
        rw [← abs_of_pos (show 0 < r + b * u by have := hu.1; positivity), ← abs_mul]
        calc _ = |ψ u - b ^ 2 * u ^ 2| := by congr 1; rw [← hr2]; ring
          _ ≤ _ := h4
      rw [le_div_iff₀ hb0]
      have h7 : |r - b * u| * (b * u) ≤ L * u ^ 3 := (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h6
      have h8 : (|r - b * u| * b) * u ≤ (L * u ^ 2) * u := by nlinarith
      exact le_of_mul_le_mul_right h8 hu.1
    have e : q u - κ * (u * k u) / r = (q u - q 0) + (q 0 * (r - b * u) - q 0 / (2 * b) * u * (k u - a)) / r := by
      rw [hκ, hs2, hb2]; field_simp; ring
    have h9 : |q 0 * (r - b * u) - q 0 / (2 * b) * u * (k u - a)| ≤ (q 0 * L / b + q 0 * L / (2 * b)) * u ^ 2 := by
      refine (abs_sub _ _).trans ?_
      have hu0 := hu.1.le
      rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (by positivity : 0 ≤ q 0 / (2 * b) * u)]
      calc _ ≤ q 0 * (L * u ^ 2 / b) + q 0 / (2 * b) * u * (L * u) := by gcongr
        _ = _ := by ring
    have h10 : |(q 0 * (r - b * u) - q 0 / (2 * b) * u * (k u - a)) / r| ≤ (q 0 * L / b + q 0 * L / (2 * b)) * (2 / b) * u := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
      have hu0 := hu.1
      calc _ ≤ (q 0 * L / b + q 0 * L / (2 * b)) * u ^ 2 := h9
        _ = (q 0 * L / b + q 0 * L / (2 * b)) * (2 / b) * u * (b / 2 * u) := by field_simp
        _ ≤ _ := by gcongr
    rw [e]
    have hu0 := hu.1
    calc _ ≤ L * u + (q 0 * L / b + q 0 * L / (2 * b)) * (2 / b) * u := (abs_add_le _ _).trans (add_le_add h2 h10)
      _ = C₁ * (u * (a / 2)) := by simp only [C₁]; field_simp
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hw.le)
    obtain ⟨h1, h2⟩ := hq u hu
    have h3 : ψ δ ≤ ψ u := hm.monotoneOn ⟨hδ0.le, hδB⟩ ⟨hu.1.le, hu.2⟩ h
    have h4 : κ * (u * k u) / √(ψ u) ≤ κ / √(ψ δ) * (u * k u) := by
      refine (div_le_div_of_nonneg_left (mul_nonneg hκ0 hw.le) (Real.sqrt_pos.2 hψδ) (Real.sqrt_le_sqrt h3)).trans (le_of_eq ?_)
      ring
    have h5 : q u ≤ |Q| / δ * (u * k u) := by
      calc q u ≤ |Q| * k u := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self Q) hku.le)
        _ = |Q| / δ * (δ * k u) := by field_simp
        _ ≤ _ := by gcongr
    have h6 : 0 ≤ κ * (u * k u) / √(ψ u) := by positivity
    rw [show C₂ * (u * k u) = |Q| / δ * (u * k u) + κ / √(ψ δ) * (u * k u) by simp only [C₂]; ring]
    have h7 : 0 ≤ |Q| / δ * (u * k u) := by positivity
    have h8 : 0 ≤ κ / √(ψ δ) * (u * k u) := by positivity
    rw [abs_le]; constructor <;> linarith

/-- **Laplace's method on one side of a maximum**, complex parameter: `∫₀^B e^{−νψ}q du = q(0)(π/(2k(0)ν))^½ + O(1/ℜν)`, `ψ′ = uk(u)`. -/
theorem laplace_side {B : ℝ} (hB : 0 < B) {ψ k q : ℝ → ℝ} (hd : ∀ u ∈ Ico 0 B, HasDerivAt ψ (u * k u) u) (h0 : ψ 0 = 0) (hk : ∀ u ∈ Ico 0 B, 0 < k u)
    (ht : Tendsto ψ (𝓝[<] B) atTop) {Q : ℝ} (hq : ∀ u ∈ Ioo 0 B, 0 ≤ q u ∧ q u ≤ Q * k u) (hq0 : 0 ≤ q 0) (hkd : DifferentiableAt ℝ k 0)
    (hqd : DifferentiableAt ℝ q 0) (hqc : ContinuousOn q (Ioo 0 B)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 0 < ν.re →
    ‖(∫ u in Ioo 0 B, cexp (-(ν * ψ u)) * q u) - ((q 0 / √(2 * k 0) * √π : ℝ) : ℂ) * (1 / ν) ^ (1 / 2 : ℂ)‖ ≤ C / ν.re := by
  obtain ⟨hm, hp, himg⟩ := side_props hB hd h0 hk ht
  obtain ⟨C, hC, hb⟩ := side_bound hB hd h0 hk ht hq hq0 hkd hqd
  set κ := q 0 / √(2 * k 0)
  have hinj : InjOn ψ (Ioo 0 B) := hm.injOn.mono Ioo_subset_Ico_self
  have hd' : ∀ u ∈ Ioo 0 B, HasDerivWithinAt ψ (u * k u) (Ioo 0 B) u := fun u hu => (hd u ⟨hu.1.le, hu.2⟩).hasDerivWithinAt
  have hw : ∀ u ∈ Ioo 0 B, 0 < u * k u := fun u hu => mul_pos hu.1 (hk u ⟨hu.1.le, hu.2⟩)
  have hψc : ContinuousOn ψ (Ioo 0 B) := fun u hu => (hd u ⟨hu.1.le, hu.2⟩).continuousAt.continuousWithinAt
  refine ⟨C, hC, fun ν hν => ?_⟩
  -- the exact integral
  set g : ℝ → ℂ := fun v => (v : ℂ) ^ ((1 / 2 : ℂ) - 1) * cexp (-(ν * v)) with hg
  have hgi : IntegrableOn g (ψ '' Ioo 0 B) := by rw [himg]; exact integrableOn_cpow_sub_one_mul_cexp_neg (by norm_num) hν
  have hG := integral_cpow_mul_cexp_neg_complex (a := 1 / 2) (by norm_num) hν
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd' hinj] at hG
  have hgi' := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd' hinj g).1 hgi
  -- the bounding integral
  set e : ℝ → ℝ := fun v => Real.exp (-(ν.re * v)) with he
  have hei : IntegrableOn e (ψ '' Ioo 0 B) := by
    rw [himg]; simpa only [he, neg_mul] using integrableOn_exp_mul_Ioi (a := -ν.re) (by linarith) 0
  have hE : ∫ v in ψ '' Ioo 0 B, e v = ν.re⁻¹ := by
    rw [himg]
    have h := integral_exp_mul_Ioi (a := -ν.re) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at h
    rw [h]; field_simp
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd' hinj] at hE
  have hei' := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd' hinj e).1 hei
  have hG2 : Gamma (1 / 2 : ℂ) = √π := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  -- pointwise
  have hpt : ∀ u ∈ Ioo 0 B, ‖cexp (-(ν * ψ u)) * q u - κ * (|u * k u| • g (ψ u))‖ ≤ C * (|u * k u| • e (ψ u)) := fun u hu => by
    have h1 := hp u hu
    have h2 : ((ψ u : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((√(ψ u))⁻¹ : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h1.le, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow]
    have h3 : cexp (-(ν * ψ u)) * q u - κ * (|u * k u| • g (ψ u)) = cexp (-(ν * ψ u)) * ((q u - κ * (u * k u) / √(ψ u) : ℝ) : ℂ) := by
      simp only [hg, h2, abs_of_pos (hw u hu), real_smul]; push_cast; ring
    rw [h3, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp, show (-(ν * (ψ u : ℂ))).re = -(ν.re * ψ u) by simp, abs_of_pos (hw u hu), smul_eq_mul]
    calc _ ≤ Real.exp (-(ν.re * ψ u)) * (C * (u * k u)) := mul_le_mul_of_nonneg_left (hb u hu) (Real.exp_pos _).le
      _ = _ := by simp only [he]; ring
  have hmeas : AEStronglyMeasurable (fun u : ℝ => cexp (-(ν * ψ u)) * q u) (volume.restrict (Ioo 0 B)) :=
    ((Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul (continuous_ofReal.comp_continuousOn hψc)).neg)).mul
      (continuous_ofReal.comp_continuousOn hqc)).aestronglyMeasurable measurableSet_Ioo
  have hdiff : IntegrableOn (fun u : ℝ => cexp (-(ν * ψ u)) * q u - κ * (|u * k u| • g (ψ u))) (Ioo 0 B) :=
    (hei'.const_mul C).mono' (hmeas.sub (hgi'.const_mul (κ : ℂ)).aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hpt))
  have hF : IntegrableOn (fun u : ℝ => cexp (-(ν * ψ u)) * q u) (Ioo 0 B) := by
    refine (hdiff.add (hgi'.const_mul (κ : ℂ))).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  have hfin : (∫ u in Ioo 0 B, cexp (-(ν * ψ u)) * q u) - ((κ * √π : ℝ) : ℂ) * (1 / ν) ^ (1 / 2 : ℂ) =
      ∫ u in Ioo 0 B, (cexp (-(ν * ψ u)) * q u - κ * (|u * k u| • g (ψ u))) := by
    rw [integral_sub hF (hgi'.const_mul _), integral_const_mul]
    simp only [hg]
    rw [hG, hG2]; push_cast; ring
  rw [hfin]
  refine (norm_integral_le_of_norm_le (hei'.const_mul C) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hpt))).trans (le_of_eq ?_)
  rw [integral_const_mul, hE]; ring

/-! ### The maximum of `λt + ln(1 − t²)` -/

/-- `t₀ = λ/(1 + (1 + λ²)^½)`. -/
noncomputable def struveT0 (lam : ℝ) : ℝ := lam / (1 + √(1 + lam ^ 2))

theorem struveT0_props {lam : ℝ} (hl : 0 < lam) : 0 < struveT0 lam ∧ struveT0 lam < 1 ∧ lam * (1 - struveT0 lam ^ 2) = 2 * struveT0 lam := by
  have h1 : √(1 + lam ^ 2) ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : lam < 1 + √(1 + lam ^ 2) := by
    have := Real.lt_sqrt_of_sq_lt (show lam ^ 2 < 1 + lam ^ 2 by linarith); linarith
  refine ⟨by unfold struveT0; positivity, (div_lt_one (by positivity)).2 h2, ?_⟩
  rw [struveT0]
  field_simp
  nlinarith

/-- One side: `t = t₀ + εu`, `ε = ±1`, `0 < u < 1 − εt₀`. -/
theorem struve_side {lam : ℝ} (hl : 0 < lam) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 1 ≤ ν.re →
    ‖(∫ u in Ioo 0 (1 - ε * struveT0 lam), ((1 - (struveT0 lam + ε * u) ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (lam * ν * ((struveT0 lam + ε * u : ℝ) : ℂ))) -
      cexp (ν * ((lam * struveT0 lam + Real.log (1 - struveT0 lam ^ 2) : ℝ) : ℂ)) *
        (((√(1 - struveT0 lam ^ 2))⁻¹ / √(2 * ((2 + 2 * lam * struveT0 lam) / (1 - struveT0 lam ^ 2))) * √π : ℝ) * (1 / ν) ^ (1 / 2 : ℂ))‖ ≤
      ‖cexp (ν * ((lam * struveT0 lam + Real.log (1 - struveT0 lam ^ 2) : ℝ) : ℂ))‖ * (C / ν.re) := by
  obtain ⟨t1, t2, t3⟩ := struveT0_props hl
  set t₀ := struveT0 lam
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hB : 0 < 1 - ε * t₀ := by rcases hε with rfl | rfl <;> linarith
  set S : ℝ → ℝ := fun u => 1 - (t₀ + ε * u) ^ 2 with hS
  have hSpos : ∀ u ∈ Ico 0 (1 - ε * t₀), 0 < S u := fun u hu => by
    simp only [hS]
    rcases hε with rfl | rfl
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
  have hS1 : ∀ u, S u ≤ 1 := fun u => by simp only [hS]; nlinarith [sq_nonneg (t₀ + ε * u)]
  have hκ : ∀ u ∈ Ico 0 (1 - ε * t₀), 1 ≤ 2 + 2 * lam * t₀ + ε * lam * u := fun u hu => by
    have h4 := mul_pos hl t1
    rcases hε with rfl | rfl
    · nlinarith [mul_nonneg hl.le hu.1]
    · have h5 : lam * (1 - t₀) * (1 + t₀) = 2 * t₀ := by linarith
      have h6 : lam * (1 - t₀) ≤ 1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith [mul_lt_mul_of_pos_left hu.2 hl]
  set m := lam * t₀ + Real.log (1 - t₀ ^ 2)
  set ψ : ℝ → ℝ := fun u => m - (lam * (t₀ + ε * u) + Real.log (S u)) with hψ
  set k : ℝ → ℝ := fun u => (2 + 2 * lam * t₀ + ε * lam * u) / S u with hk
  set q : ℝ → ℝ := fun u => (√(S u))⁻¹ with hq
  have hS0 : S 0 = 1 - t₀ ^ 2 := by simp [hS]
  have hSd : ∀ u, HasDerivAt S (-(2 * ε * (t₀ + ε * u))) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => t₀ + ε * u) ε u := by simpa using ((hasDerivAt_id u).const_mul ε).const_add t₀
    refine ((h1.pow 2).const_sub 1).congr_deriv ?_
    push_cast; ring
  have hSc : Continuous S := by simp only [hS]; fun_prop
  have hd : ∀ u ∈ Ico 0 (1 - ε * t₀), HasDerivAt ψ (u * k u) u := fun u hu => by
    have hs := hSpos u hu
    have h1 : HasDerivAt (fun u : ℝ => lam * (t₀ + ε * u)) (lam * ε) u := by
      simpa using (((hasDerivAt_id u).const_mul ε).const_add t₀).const_mul lam
    refine ((h1.add ((hSd u).log hs.ne')).const_sub m).congr_deriv ?_
    simp only [hk]
    field_simp
    simp only [hS]
    linear_combination (-ε) * t3 + (2 * u + 2 * lam * t₀ * u + lam * ε * u ^ 2) * hε2
  have hC := laplace_side hB (ψ := ψ) (k := k) (q := q) hd (by simp only [hψ, hS0, mul_zero, add_zero]; ring) (fun u hu => div_pos (by linarith [hκ u hu]) (hSpos u hu))
    ?_ (Q := 1) (fun u hu => ?_) (by simp only [hq]; positivity) ?_ ?_ ?_
  · obtain ⟨C, hC, h⟩ := hC
    refine ⟨C, hC, fun ν hν => ?_⟩
    have hν0 : 0 < ν.re := by linarith
    have h1 := h ν hν0
    have e : ∫ u in Ioo 0 (1 - ε * t₀), ((1 - (t₀ + ε * u) ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (lam * ν * ((t₀ + ε * u : ℝ) : ℂ)) =
        cexp (ν * (m : ℝ)) * ∫ u in Ioo 0 (1 - ε * t₀), cexp (-(ν * ψ u)) * q u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hs := hSpos u ⟨hu.1.le, hu.2⟩
      have hs0 : ((S u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
      have h2 : ((S u : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = ((q u : ℝ) : ℂ) := by
        rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hs.le, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
      change ((S u : ℝ) : ℂ) ^ (ν - 1 / 2) * _ = _
      rw [sub_eq_add_neg, cpow_add _ _ hs0, h2, cpow_def_of_ne_zero hs0, ← ofReal_log hs.le, ← mul_assoc, ← Complex.exp_add, mul_right_comm,
        ← Complex.exp_add]
      congr 2
      simp only [hψ]; push_cast; ring
    have hq00 : q 0 = (√(1 - t₀ ^ 2))⁻¹ := by simp only [hq, hS0]
    have hk00 : k 0 = (2 + 2 * lam * t₀) / (1 - t₀ ^ 2) := by simp only [hk, hS0, mul_zero, add_zero]
    rw [hq00, hk00] at h1
    rw [e, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · -- `ψ → ∞`
    have h1 : Tendsto S (𝓝[<] (1 - ε * t₀)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : S (1 - ε * t₀) = 0 := by simp only [hS]; linear_combination (-1 + 2 * ε * t₀ - t₀ ^ 2 * (ε ^ 2 - 1)) * hε2
        rw [← h2]; exact (hSc.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hB] with u hu
        exact hSpos u ⟨hu.1.le, hu.2⟩
    have h3 := Real.tendsto_log_nhdsGT_zero.comp h1
    have h4 : Tendsto (fun u : ℝ => m - lam * (t₀ + ε * u)) (𝓝[<] (1 - ε * t₀)) (𝓝 (m - lam * (t₀ + ε * (1 - ε * t₀)))) :=
      ((by fun_prop : Continuous fun u : ℝ => m - lam * (t₀ + ε * u)).tendsto _).mono_left nhdsWithin_le_nhds
    refine (h4.add_atTop (tendsto_neg_atBot_atTop.comp h3)).congr fun u => ?_
    simp only [hψ, Function.comp]; ring
  · have hu' : u ∈ Ico 0 (1 - ε * t₀) := ⟨hu.1.le, hu.2⟩
    have hs := hSpos u hu'
    refine ⟨by simp only [hq]; positivity, ?_⟩
    simp only [hq, hk]
    have h1 : √(S u) ≤ 1 := Real.sqrt_le_one.2 (hS1 u)
    have h2 : (√(S u))⁻¹ ≤ (S u)⁻¹ := inv_anti₀ hs (by
      have h3 := Real.mul_self_sqrt hs.le
      nlinarith [Real.sqrt_nonneg (S u)])
    rw [one_mul, div_eq_mul_inv]
    exact h2.trans (le_mul_of_one_le_left (by positivity) (hκ u hu'))
  · have hs := hSpos 0 (left_mem_Ico.2 hB)
    exact (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => 2 + 2 * lam * t₀ + ε * lam * u) 0).div (hSd 0).differentiableAt hs.ne'
  · have hs := hSpos 0 (left_mem_Ico.2 hB)
    exact ((hSd 0).differentiableAt.sqrt hs.ne').inv (by positivity)
  · exact (hSc.continuousOn.sqrt).inv₀ fun u hu => (Real.sqrt_pos.2 (hSpos u ⟨hu.1.le, hu.2⟩)).ne'

/-- `|∫_{−1}^1 (1 − t²)^{ν−½}e^{λνt}dt| ≥ c|ν|^{−½}` for `ν` large, `|ph ν| ≤ ½π − δ`. -/
theorem exists_integral_ge {lam : ℝ} (hl : 0 < lam) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) : ∃ c R : ℝ, 0 < c ∧ 1 / Real.sin δ ≤ R ∧ ∀ ν : ℂ,
    |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → c * (√‖ν‖)⁻¹ ≤ ‖∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (lam * ν * t)‖ := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨t1, t2, t3⟩ := struveT0_props hl
  obtain ⟨C₁, hC₁, h₁⟩ := struve_side hl (ε := 1) (Or.inl rfl)
  obtain ⟨C₂, hC₂, h₂⟩ := struve_side hl (ε := -1) (Or.inr rfl)
  set t₀ := struveT0 lam
  have hs0 : 0 < 1 - t₀ ^ 2 := by nlinarith
  set κ := (√(1 - t₀ ^ 2))⁻¹ / √(2 * ((2 + 2 * lam * t₀) / (1 - t₀ ^ 2))) * √π with hκ
  have hκ0 : 0 < κ := by positivity
  set m := lam * t₀ + Real.log (1 - t₀ ^ 2) with hm
  -- `m ≥ 0`
  have hm0 : 0 ≤ m := by
    have h1 : 1 - (1 - t₀ ^ 2)⁻¹ ≤ Real.log (1 - t₀ ^ 2) := by
      have := Real.one_sub_inv_le_log_of_pos hs0; exact this
    have h2 : lam * t₀ = 2 * t₀ ^ 2 * (1 - t₀ ^ 2)⁻¹ := by field_simp; linear_combination t3
    have h3 : 1 - (1 - t₀ ^ 2)⁻¹ = -(t₀ ^ 2 * (1 - t₀ ^ 2)⁻¹) := by field_simp; ring
    have h4 : 0 ≤ t₀ ^ 2 * (1 - t₀ ^ 2)⁻¹ := by positivity
    simp only [hm]; linarith
  set K := (C₁ + C₂) / Real.sin δ
  refine ⟨κ, max (1 / Real.sin δ) (max 1 ((K / κ) ^ 2)), hκ0, le_max_left _ _, fun ν ha hR => ?_⟩
  obtain ⟨hν, hν1, hνs⟩ := order_re_facts hδ hδ' ha ((le_max_left _ _).trans hR)
  have hν0 : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hre : 0 < ν.re := by linarith
  set F : ℝ → ℂ := fun t => ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (lam * ν * t) with hF
  have hFc : Continuous F := by
    have hr1 : 0 < (ν - 1 / 2).re := by simp; linarith
    exact ((continuous_ofReal_cpow_const hr1).comp (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2)).mul (by fun_prop)
  have hsplit : ∫ t in (-1 : ℝ)..1, F t = (∫ u in Ioo 0 (1 - -1 * t₀), F (t₀ + -1 * u)) + ∫ u in Ioo 0 (1 - 1 * t₀), F (t₀ + 1 * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-1) t₀) (hFc.intervalIntegrable t₀ 1),
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith)]
    congr 1
    · have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 + t₀) F t₀
      rw [sub_zero, show t₀ - (1 + t₀) = -1 by ring] at h
      rw [← h, show 1 - -1 * t₀ = 1 + t₀ by ring]
      exact intervalIntegral.integral_congr fun u _ => by congr 1; ring
    · have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 1 - t₀) F t₀
      rw [add_zero, show t₀ + (1 - t₀) = 1 by ring] at h
      rw [← h, one_mul]
      exact intervalIntegral.integral_congr fun u _ => by congr 1; ring
  have k1 := h₁ ν hν1
  have k2 := h₂ ν hν1
  change ‖(∫ u in Ioo 0 (1 - 1 * t₀), F (t₀ + 1 * u)) - _‖ ≤ _ at k1
  change ‖(∫ u in Ioo 0 (1 - -1 * t₀), F (t₀ + -1 * u)) - _‖ ≤ _ at k2
  change _ ≤ ‖∫ t in (-1 : ℝ)..1, F t‖
  rw [hsplit]
  set W := cexp (ν * (m : ℝ)) with hW
  have hW1 : 1 ≤ ‖W‖ := by
    rw [hW, Complex.norm_exp, show (ν * (m : ℂ)).re = ν.re * m by simp]
    exact Real.one_le_exp (by positivity)
  set p := (1 / ν) ^ (1 / 2 : ℂ) with hp
  have hpn : ‖p‖ = (√‖ν‖)⁻¹ := by
    rw [hp, norm_cpow_of_ne_zero (one_div_ne_zero hν), show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, Real.exp_zero,
      div_one, norm_div, norm_one, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  generalize (∫ u in Ioo 0 (1 - 1 * t₀), F (t₀ + 1 * u)) = J₁ at *
  generalize (∫ u in Ioo 0 (1 - -1 * t₀), F (t₀ + -1 * u)) = J₂ at *
  -- the error is at most half of the main term
  have herr : (C₁ + C₂) / ν.re ≤ κ * (√‖ν‖)⁻¹ := by
    have h1 : (C₁ + C₂) / ν.re ≤ K / ‖ν‖ := by
      simp only [K]; rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hνs
    refine h1.trans ?_
    have hsq : √‖ν‖ * √‖ν‖ = ‖ν‖ := Real.mul_self_sqrt hν0.le
    have hsq0 : 0 < √‖ν‖ := Real.sqrt_pos.2 hν0
    have h2 : K / κ ≤ √‖ν‖ := Real.le_sqrt_of_sq_le (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
    rw [div_le_iff₀ hκ0] at h2
    rw [div_le_iff₀ hν0]
    calc K ≤ √‖ν‖ * κ := h2
      _ = κ * (√‖ν‖)⁻¹ * (√‖ν‖ * √‖ν‖) := by field_simp
      _ = _ := by rw [hsq]
  have hmain : ‖W * (2 * (κ * p))‖ = ‖W‖ * (2 * (κ * (√‖ν‖)⁻¹)) := by
    rw [norm_mul, norm_mul, norm_mul, hpn, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg hκ0.le]
  have hsum : ‖(J₂ + J₁) - W * (2 * (κ * p))‖ ≤ ‖W‖ * ((C₁ + C₂) / ν.re) := by
    rw [show (J₂ + J₁) - W * (2 * (κ * p)) = (J₂ - W * (κ * p)) + (J₁ - W * (κ * p)) by ring]
    refine (norm_add_le _ _).trans ((add_le_add k2 k1).trans (le_of_eq ?_))
    ring
  have h3 := norm_sub_norm_le (W * (2 * (κ * p))) (W * (2 * (κ * p)) - (J₂ + J₁))
  rw [sub_sub_cancel, norm_sub_rev, hmain] at h3
  have h4 : ‖W‖ * ((C₁ + C₂) / ν.re) ≤ ‖W‖ * (κ * (√‖ν‖)⁻¹) := mul_le_mul_of_nonneg_left herr (norm_nonneg _)
  have h5 : κ * (√‖ν‖)⁻¹ ≤ ‖W‖ * (κ * (√‖ν‖)⁻¹) := le_mul_of_one_le_left (by positivity) hW1
  linarith

/-- **DLMF 11.6.9**: `𝐋_ν(λν) ∼ I_ν(λν)`, `λ > 0` fixed, `|ph ν| ≤ ½π − δ`; more precisely `𝐋_ν(λν)/I_ν(λν) = 1 + O(ν^{−½})`. -/
theorem dlmf_11_6_9 {lam : ℝ} (hl : 0 < lam) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ →
    R ≤ ‖ν‖ → besselI ν (lam * ν) ≠ 0 ∧ ‖struveL ν (lam * ν) / besselI ν (lam * ν) - 1‖ ≤ C / √‖ν‖ := by
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨c, R₁, hc, hR₁, h₁⟩ := exists_integral_ge hl hδ hδ'
  obtain ⟨C, R₂, hC, hR₂, h₂⟩ := dlmf_11_6_7 hl hδ hδ' 0
  refine ⟨C / (lam / 2 * c), max R₁ R₂, by positivity, lt_max_of_lt_right hR₂, fun ν ha hR => ?_⟩
  obtain ⟨hν, hν1, -⟩ := order_re_facts hδ hδ' ha (hR₁.trans ((le_max_left _ _).trans hR))
  have hν0 : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hl0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hP : struveLargeP lam ν ≠ 0 := div_ne_zero (cpow_ne_zero_of_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hl0 hν)) _)
    (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)))
  have hPn := norm_pos_iff.2 hP
  have k1 := h₁ ν ha ((le_max_left _ _).trans hR)
  have k2 := h₂ ν ha ((le_max_right _ _).trans hR)
  rw [Finset.range_zero, Finset.sum_empty, mul_zero, neg_zero, sub_zero, pow_zero, div_one] at k2
  set J := ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (lam * ν * t)
  have hI : besselI ν (lam * ν) = struveLargeP lam ν * (1 / 2 * (lam * ν)) * J := by
    have h := struveLargeP_eq hl hν
    rw [(dlmf_10_32_2_t (by linarith) _).1]
    congr 1
    rw [mul_div_assoc] at h
    linear_combination (1 / 2) * h
  have hsq0 : 0 < √‖ν‖ := Real.sqrt_pos.2 hν0
  have hJ : 0 < ‖J‖ := lt_of_lt_of_le (by positivity) k1
  have hI0 : besselI ν (lam * ν) ≠ 0 := by
    rw [hI]; exact mul_ne_zero (mul_ne_zero hP (mul_ne_zero (by norm_num) (mul_ne_zero hl0 hν))) (norm_pos_iff.1 hJ)
  refine ⟨hI0, ?_⟩
  have e : struveL ν (lam * ν) / besselI ν (lam * ν) - 1 = struveM ν (lam * ν) / besselI ν (lam * ν) := by rw [struveM, sub_div, div_self hI0]
  have hIn : ‖struveLargeP lam ν‖ * (lam / 2 * c) * √‖ν‖ ≤ ‖besselI ν (lam * ν)‖ := by
    rw [hI, norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hl.le, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hsq : √‖ν‖ * √‖ν‖ = ‖ν‖ := Real.mul_self_sqrt hν0.le
    calc _ = ‖struveLargeP lam ν‖ * (1 / 2 * (lam * (√‖ν‖ * √‖ν‖))) * (c * (√‖ν‖)⁻¹) := by field_simp
      _ = ‖struveLargeP lam ν‖ * (1 / 2 * (lam * ‖ν‖)) * (c * (√‖ν‖)⁻¹) := by rw [hsq]
      _ ≤ _ := by gcongr
  rw [e, norm_div]
  calc _ ≤ C * ‖struveLargeP lam ν‖ / (‖struveLargeP lam ν‖ * (lam / 2 * c) * √‖ν‖) := div_le_div₀ (by positivity) k2 (by positivity) hIn
    _ = _ := by field_simp

end Azurite.DLMF
