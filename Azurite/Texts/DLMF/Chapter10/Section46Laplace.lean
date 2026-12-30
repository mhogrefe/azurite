/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section46

@[expose] public section

/-!
# DLMF §10.46: the Laplace transform of `φ(ρ, β; −t)`, `−1 < ρ < 0`

`∫₀^∞ e^{−st}φ(ρ, β; −t) dt = E_{−ρ,β−ρ}(−s)` for all `s ∈ ℂ` (`laplace_wrightPhi_neg`). With `σ = −ρ`,
Hankel's loop (`hankelLoop_eq`, 5.9.2) gives `2πiφ(−σ, β; −t) = ∫ e^uu^{−β}e^{−tu^σ}du` over a keyhole of
radius `δ` with sides `ph u = ±θ`, `θ = π/(1 + σ)`, so that `cos θ < 0` and `cos σθ > 0`. On it
`ℜu^σ ≥ m = δ^σcos σθ`, and for `|s| < m` Fubini and a geometric series give
`∫ e^uu^{−β}(s + u^σ)^{−1}du = ∑ (−s)^k ∫ e^uu^{−β−σ(k+1)}du`; `m` is as large as we please. The three parts of
the loop are treated alike (`piece_exp`, `piece_laplace`).
-/

open Complex Filter Topology Set MeasureTheory Asymptotics
open scoped Real Nat

namespace Azurite.DLMF

section Piece

variable {μ : Measure ℝ} {W U : ℝ → ℂ}

theorem piece_exp (hW : AEStronglyMeasurable W μ) (hU : AEStronglyMeasurable U μ) {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun x => ‖W x‖ * Real.exp (t * ‖U x‖)) μ) :
    HasSum (fun k : ℕ => (-(t : ℂ)) ^ k / (k ! : ℂ) * ∫ x, W x * U x ^ k ∂μ)
      (∫ x, W x * cexp (-(t * U x)) ∂μ) := by
  have hexp : ∀ x, HasSum (fun k : ℕ => ‖W x‖ * ((t * ‖U x‖) ^ k / (k ! : ℝ)))
      (‖W x‖ * Real.exp (t * ‖U x‖)) := fun x => by
    have h := NormedSpace.expSeries_div_hasSum_exp (t * ‖U x‖)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (k : ℕ) x => (-(t : ℂ)) ^ k / (k ! : ℂ) * (W x * U x ^ k)) (f := fun x => W x * cexp (-(t * U x)))
    (fun k x => ‖W x‖ * ((t * ‖U x‖) ^ k / (k ! : ℝ))) (fun k => (hW.mul (hU.pow k)).const_mul _)
    (fun k => ae_of_all _ fun x => le_of_eq (by
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_real, Real.norm_of_nonneg ht, Complex.norm_natCast,
        norm_mul, norm_pow, mul_pow]; ring))
    (ae_of_all _ fun x => (hexp x).summable) (hi.congr (ae_of_all _ fun x => ((hexp x).tsum_eq).symm))
    (ae_of_all _ fun x => by
      have h := NormedSpace.expSeries_div_hasSum_exp (-(t * U x))
      rw [← Complex.exp_eq_exp_ℂ] at h
      refine (h.mul_left (W x)).congr_fun fun k => ?_
      rw [← neg_mul, mul_pow]; ring)
  simpa only [integral_const_mul] using h

theorem piece_laplace [SFinite μ] (hW : Integrable W μ) (hU : AEStronglyMeasurable U μ) {m : ℝ}
    (hm : ∀ᵐ x ∂μ, m ≤ (U x).re) {s : ℂ} (hs : ‖s‖ < m) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * ∫ x, W x * cexp (-(t * U x)) ∂μ) (Ioi 0) ∧
    HasSum (fun k : ℕ => (-s) ^ k * ∫ x, W x * (U x ^ (k + 1))⁻¹ ∂μ)
      (∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ∫ x, W x * cexp (-(t * U x)) ∂μ) := by
  have hm0 : 0 < m := (norm_nonneg s).trans_lt hs
  have hd : 0 < m - ‖s‖ := by linarith
  set G : ℝ × ℝ → ℂ := fun p => cexp (-(s * p.1)) * (W p.2 * cexp (-(p.1 * U p.2))) with hG
  have hGi : Integrable G ((volume.restrict (Ioi 0)).prod μ) := by
    have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-(m - ‖s‖) * p.1) * ‖W p.2‖)
        ((volume.restrict (Ioi 0)).prod μ) :=
      Integrable.mul_prod (f := fun t : ℝ => Real.exp (-(m - ‖s‖) * t)) (g := fun x => ‖W x‖)
        (integrableOn_exp_mul_Ioi (by linarith) 0) hW.norm
    refine h1.mono' ?_ ?_
    · have a1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ)) ((volume.restrict (Ioi 0)).prod μ) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ)).aestronglyMeasurable
      have a2 := hW.1.comp_snd (μ := volume.restrict (Ioi (0 : ℝ)))
      have a3 := hU.comp_snd (μ := volume.restrict (Ioi (0 : ℝ)))
      exact (Complex.continuous_exp.comp_aestronglyMeasurable (a1.const_mul s).neg).mul
        (a2.mul (Complex.continuous_exp.comp_aestronglyMeasurable (a1.mul a3).neg))
    · have b1 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), p.1 ∈ Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have b2 : ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ), m ≤ (U p.2).re :=
        Measure.quasiMeasurePreserving_snd.ae hm
      filter_upwards [b1, b2] with p h1 h2
      have hp : 0 < p.1 := h1
      rw [hG]
      simp only
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm, mul_comm (Real.exp _) ‖W _‖,
        ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have e1 : (-(s * (p.1 : ℂ))).re = -(s.re * p.1) := by simp
      have e2 : (-((p.1 : ℂ) * U p.2)).re = -(p.1 * (U p.2).re) := by simp
      rw [e1, e2]
      have h3 := (abs_le.1 (abs_re_le_norm s)).1
      nlinarith [mul_le_mul_of_nonneg_left h2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le]
  have hcm : ∀ t : ℝ, ∫ x, G (t, x) ∂μ = cexp (-(s * t)) * ∫ x, W x * cexp (-(t * U x)) ∂μ := fun t => by
    simp only [hG, integral_const_mul]
  have hinner : ∀ᵐ x ∂μ, ∫ t in Ioi (0 : ℝ), G (t, x) = W x * (s + U x)⁻¹ := by
    filter_upwards [hm] with x hx
    have hre : (-(s + U x)).re < 0 := by
      rw [neg_re, add_re]; linarith [(abs_le.1 (abs_re_le_norm s)).1]
    have h1 := integral_exp_mul_complex_Ioi hre 0
    have e : ∀ t : ℝ, G (t, x) = W x * cexp (-(s + U x) * t) := fun t => by
      simp only [hG]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
    simp only [e, integral_const_mul]
    rw [h1, ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  refine ⟨hGi.integral_prod_left.congr (ae_of_all _ hcm), ?_⟩
  have hswap : ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ∫ x, W x * cexp (-(t * U x)) ∂μ =
      ∫ x, W x * (s + U x)⁻¹ ∂μ := by
    rw [← integral_congr_ae hinner, ← integral_integral_swap (f := fun t x => G (t, x)) hGi]
    exact integral_congr_ae (ae_of_all _ fun t => (hcm t).symm)
  rw [hswap]
  have hq0 : 0 ≤ ‖s‖ / m := by positivity
  have hq1 : ‖s‖ / m < 1 := (div_lt_one hm0).2 hs
  have hgeo : ∀ x, HasSum (fun k : ℕ => ‖W x‖ * m⁻¹ * (‖s‖ / m) ^ k) (‖W x‖ * m⁻¹ * (1 - ‖s‖ / m)⁻¹) := fun x =>
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun (k : ℕ) x => (-s) ^ k * (W x * (U x ^ (k + 1))⁻¹)) (f := fun x => W x * (s + U x)⁻¹)
    (fun k x => ‖W x‖ * m⁻¹ * (‖s‖ / m) ^ k)
    (fun k => (hW.1.mul (hU.aemeasurable.pow_const (k + 1)).inv.aestronglyMeasurable).const_mul _)
    (fun k => by
      filter_upwards [hm] with x hx
      have hUn : m ≤ ‖U x‖ := hx.trans ((le_abs_self _).trans (abs_re_le_norm _))
      rw [norm_mul, norm_pow, norm_neg, norm_mul, norm_inv, norm_pow, div_pow]
      calc _ ≤ ‖s‖ ^ k * (‖W x‖ * (m ^ (k + 1))⁻¹) := by gcongr
        _ = _ := by rw [pow_succ, mul_inv]; ring)
    (ae_of_all _ fun x => (hgeo x).summable)
    (((hW.norm.mul_const m⁻¹).mul_const (1 - ‖s‖ / m)⁻¹).congr (ae_of_all _ fun x => ((hgeo x).tsum_eq).symm))
    (by
      filter_upwards [hm] with x hx
      have hUn : m ≤ ‖U x‖ := hx.trans ((le_abs_self _).trans (abs_re_le_norm _))
      have hU0 : U x ≠ 0 := norm_pos_iff.1 (hm0.trans_le hUn)
      have hr : ‖-s / U x‖ < 1 := by
        rw [norm_div, norm_neg, div_lt_one (hm0.trans_le hUn)]; exact hs.trans_le hUn
      have h1 := (hasSum_geometric_of_norm_lt_one hr).mul_left (W x * (U x)⁻¹)
      have e : W x * (U x)⁻¹ * (1 - -s / U x)⁻¹ = W x * (s + U x)⁻¹ := by
        rw [mul_assoc, ← mul_inv]; congr 2; field_simp; ring
      rw [e] at h1
      refine h1.congr_fun fun k => ?_
      rw [div_pow, pow_succ, mul_inv]; ring)
  simpa only [integral_const_mul] using h

end Piece

/-! ### The loop -/

/-- `u^σ` at `u = re^{iϑ}`. -/
noncomputable def loopU (σ r ϑ : ℝ) : ℂ := cexp (σ * (Real.log r + ϑ * I))

theorem hankelF_eq_exp (z : ℂ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    hankelF z r ϑ = cexp (r * cexp (ϑ * I)) * cexp (-(z * (Real.log r + ϑ * I))) := by
  rw [hankelF, cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), ← ofReal_log hr.le, ← Complex.exp_add]
  congr 2; ring

theorem hankelF_sub (β : ℂ) (σ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    hankelF (((-σ : ℝ) : ℂ) * k + β) r ϑ = hankelF β r ϑ * loopU σ r ϑ ^ k := by
  rw [hankelF_eq_exp _ hr, hankelF_eq_exp _ hr, loopU, ← Complex.exp_natCast_mul, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem hankelF_add (β : ℂ) (σ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    hankelF ((σ : ℂ) * k + (β + σ)) r ϑ = hankelF β r ϑ * (loopU σ r ϑ ^ (k + 1))⁻¹ := by
  rw [hankelF_eq_exp _ hr, hankelF_eq_exp _ hr, loopU, ← Complex.exp_natCast_mul, ← Complex.exp_neg, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem norm_loopU (σ : ℝ) (r ϑ : ℝ) : ‖loopU σ r ϑ‖ = Real.exp (σ * Real.log r) := by
  rw [loopU, Complex.norm_exp]; congr 1; simp

theorem loopU_re_ge {σ δ θ r ϑ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hr : δ ≤ r) (hϑ : |ϑ| ≤ θ) (hθ : σ * θ < π / 2) :
    Real.exp (σ * Real.log δ) * Real.cos (σ * θ) ≤ (loopU σ r ϑ).re := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hϑ
  have h1 : (loopU σ r ϑ).re = Real.exp (σ * Real.log r) * Real.cos (σ * ϑ) := by
    rw [loopU, Complex.exp_re]; simp
  have h2 : Real.cos (σ * θ) ≤ Real.cos (σ * ϑ) := by
    rw [← Real.cos_abs (σ * ϑ), abs_mul, abs_of_pos hσ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by gcongr)
  have h3 : 0 ≤ Real.cos (σ * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg hσ.le hθ0], hθ.le⟩
  have h4 := Real.log_le_log hδ hr
  rw [h1]
  gcongr

theorem continuousOn_ray (β : ℂ) (σ ϑ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun r : ℝ => hankelF β r ϑ * cexp (ϑ * I)) (Ici δ) ∧
    ContinuousOn (fun r : ℝ => loopU σ r ϑ) (Ici δ) := by
  have hl : ContinuousOn (fun r : ℝ => (Real.log r : ℂ)) (Ici δ) :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun r hr => (hδ.trans_le hr).ne')
  refine ⟨?_, (continuousOn_const.mul (hl.add continuousOn_const)).cexp⟩
  have h1 : ContinuousOn (fun r : ℝ => cexp (r * cexp (ϑ * I)) * cexp (-(β * (Real.log r + ϑ * I))) *
      cexp (ϑ * I)) (Ici δ) :=
    ((by fun_prop : Continuous fun r : ℝ => cexp (r * cexp (ϑ * I))).continuousOn.mul
      ((continuousOn_const.mul (hl.add continuousOn_const)).neg.cexp)).mul continuousOn_const
  exact h1.congr fun r hr => by rw [hankelF_eq_exp β (hδ.trans_le hr)]

/-- `e^uu^{−β}e^{t|u|^σ}` is integrable along `ph u = ϑ`, `cos ϑ < 0`, `σ < 1`. -/
theorem integrable_ray (β : ℂ) {σ ϑ δ : ℝ} (hσ : σ < 1) (hϑ : Real.cos ϑ < 0) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r : ℝ => ‖hankelF β r ϑ * cexp (ϑ * I)‖ * Real.exp (t * ‖loopU σ r ϑ‖)) (Ioi δ) := by
  set c : ℝ := -Real.cos ϑ with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨c1, c2⟩ := continuousOn_ray β σ ϑ hδ
  refine integrable_of_isBigO_exp_neg (b := c / 2) (by positivity)
    (c1.norm.mul (continuousOn_const.mul c2.norm).rexp) ?_
  refine IsBigO.of_bound (Real.exp (β.im * ϑ)) ?_
  have l1 : ∀ᶠ r : ℝ in atTop, ‖Real.log r‖ ≤ c / (4 * (|β.re| + 1)) * ‖r‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have l2 : ∀ᶠ r : ℝ in atTop, r ^ (-(1 - σ)) < c / (4 * (t + 1)) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [l1, l2, eventually_gt_atTop 0] with r h1 h2 hr
  have hW : ‖hankelF β r ϑ * cexp (ϑ * I)‖ = Real.exp (-(c * r) - β.re * Real.log r + β.im * ϑ) := by
    rw [norm_mul, norm_cexp_mul_I_ofReal, mul_one, hankelF_eq_exp β hr, ← Complex.exp_add, Complex.norm_exp]
    congr 1
    rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, neg_re, mul_re]
    simp [hc]; ring
  rw [hW, norm_loopU, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hr.le] at h1
  have e1 : -(β.re * Real.log r) ≤ c / 4 * r := by
    have a1 : -(β.re * Real.log r) ≤ |β.re| * |Real.log r| := by
      rw [← abs_mul]; exact neg_le_abs _
    have a2 : |β.re| * |Real.log r| ≤ (|β.re| + 1) * (c / (4 * (|β.re| + 1)) * r) := by gcongr; linarith
    have a3 : (|β.re| + 1) * (c / (4 * (|β.re| + 1)) * r) = c / 4 * r := by field_simp
    linarith
  have e2 : t * Real.exp (σ * Real.log r) ≤ c / 4 * r := by
    have a1 : Real.exp (σ * Real.log r) = r * r ^ (-(1 - σ)) := by
      nth_rewrite 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr, Real.rpow_def_of_pos hr]; congr 1; ring
    have a2 : t * (r * r ^ (-(1 - σ))) ≤ (t + 1) * (r * (c / (4 * (t + 1)))) := by gcongr; linarith
    have a3 : (t + 1) * (r * (c / (4 * (t + 1)))) = c / 4 * r := by field_simp
    rw [a1]; linarith
  linarith

theorem continuous_arc (β : ℂ) (σ δ : ℝ) :
    Continuous (fun y : ℝ => hankelF β δ y * (I * δ * cexp (y * I))) ∧ Continuous fun y : ℝ => loopU σ δ y := by
  unfold hankelF loopU
  constructor <;> fun_prop

/-- The three parts of the loop, for one set of hypotheses. -/
theorem loop_laplace {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (β s : ℂ) :
    (IntegrableOn (fun t : ℝ => cexp (-(s * t)) * wrightPhi (-σ) β (-(t : ℂ))) (Ioi 0)) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * wrightPhi (-σ) β (-(t : ℂ)) = mittagLefflerE σ (β + σ) (-s) := by
  have hπ := Real.pi_pos
  set θ : ℝ := π / (1 + σ) with hθ
  have hθ1 : π / 2 < θ := by rw [hθ]; gcongr; linarith
  have hθ2 : θ < π := by rw [hθ, div_lt_iff₀ (by linarith)]; nlinarith
  have hσθ : σ * θ < π / 2 := by
    rw [hθ, mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  have hcos : 0 < Real.cos (σ * θ) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hσθ⟩
  have hcn : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)
  have hcn' : Real.cos (-θ) < 0 := by rwa [Real.cos_neg]
  -- the radius
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖s‖ < Real.exp (σ * Real.log δ) * Real.cos (σ * θ) := by
    refine ⟨Real.exp (Real.log ((‖s‖ + 1) / Real.cos (σ * θ)) / σ), Real.exp_pos _, ?_⟩
    rw [Real.log_exp, mul_div_cancel₀ _ hσ0.ne', Real.exp_log (by positivity), div_mul_cancel₀ _ hcos.ne']
    linarith
  set W₁ : ℝ → ℂ := fun r => hankelF β r θ * cexp (θ * I) with hW₁
  set W₂ : ℝ → ℂ := fun r => hankelF β r (-θ) * cexp (((-θ : ℝ) : ℂ) * I) with hW₂
  set W₃ : ℝ → ℂ := fun y => hankelF β δ y * (I * δ * cexp (y * I)) with hW₃
  set U₁ : ℝ → ℂ := fun r => loopU σ r θ with hU₁
  set U₂ : ℝ → ℂ := fun r => loopU σ r (-θ) with hU₂
  set U₃ : ℝ → ℂ := fun y => loopU σ δ y with hU₃
  set μ : Measure ℝ := volume.restrict (Ioi δ) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc (-θ) θ) with hν
  have mr : ∀ {f : ℝ → ℂ}, ContinuousOn f (Ici δ) → AEStronglyMeasurable f μ := fun hf =>
    (hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨a1, b1⟩ := continuousOn_ray β σ θ hδ
  obtain ⟨a2, b2⟩ := continuousOn_ray β σ (-θ) hδ
  obtain ⟨a3, b3⟩ := continuous_arc β σ δ
  have i1 : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖W₁ x‖ * Real.exp (t * ‖U₁ x‖)) μ := fun t ht =>
    integrable_ray β hσ1 hcn hδ ht
  have i2 : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => ‖W₂ x‖ * Real.exp (t * ‖U₂ x‖)) μ := fun t ht =>
    integrable_ray β hσ1 hcn' hδ ht
  have i3 : ∀ t : ℝ, Integrable (fun x => ‖W₃ x‖ * Real.exp (t * ‖U₃ x‖)) ν := fun t =>
    (a3.norm.mul (continuous_const.mul b3.norm).rexp).integrableOn_Ioc
  have w1 : Integrable W₁ μ := (integrable_norm_iff (mr a1)).1 (by
    have h := i1 0 le_rfl
    simp only [zero_mul, Real.exp_zero, mul_one] at h; exact h)
  have w2 : Integrable W₂ μ := (integrable_norm_iff (mr a2)).1 (by
    have h := i2 0 le_rfl
    simp only [zero_mul, Real.exp_zero, mul_one] at h; exact h)
  have w3 : Integrable W₃ ν := a3.integrableOn_Ioc
  -- the loop
  have hloop : ∀ z : ℂ, (∫ r, hankelF z r θ * cexp (θ * I) ∂μ) -
      (∫ r, hankelF z r (-θ) * cexp (((-θ : ℝ) : ℂ) * I) ∂μ) +
      (∫ y, hankelF z δ y * (I * δ * cexp (y * I)) ∂ν) = 2 * π * I * (Gamma z)⁻¹ := fun z => by
    have h := hankelLoop_eq z hδ hθ1 (by linarith) hθ1 (by linarith)
    rwa [hankelLoop, hankelRay, hankelRay, hankelArc, intervalIntegral.integral_of_le (by linarith)] at h
  have hpow : ∀ k : ℕ, (∫ r, W₁ r * U₁ r ^ k ∂μ) - (∫ r, W₂ r * U₂ r ^ k ∂μ) + (∫ y, W₃ y * U₃ y ^ k ∂ν) =
      2 * π * I * (Gamma (((-σ : ℝ) : ℂ) * k + β))⁻¹ := fun k => by
    rw [← hloop]
    congr 1
    · congr 1
      · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          simp only [hW₁, hU₁]; rw [hankelF_sub β σ k (hδ.trans hr)]; ring
      · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          simp only [hW₂, hU₂]; rw [hankelF_sub β σ k (hδ.trans hr)]; ring
    · exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [hW₃, hU₃]; rw [hankelF_sub β σ k hδ]; ring)
  have hinv : ∀ k : ℕ, (∫ r, W₁ r * (U₁ r ^ (k + 1))⁻¹ ∂μ) - (∫ r, W₂ r * (U₂ r ^ (k + 1))⁻¹ ∂μ) +
      (∫ y, W₃ y * (U₃ y ^ (k + 1))⁻¹ ∂ν) = 2 * π * I * (Gamma ((σ : ℂ) * k + (β + σ)))⁻¹ := fun k => by
    rw [← hloop]
    congr 1
    · congr 1
      · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          simp only [hW₁, hU₁]; rw [hankelF_add β σ k (hδ.trans hr)]; ring
      · exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
          simp only [hW₂, hU₂]; rw [hankelF_add β σ k (hδ.trans hr)]; ring
    · exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [hW₃, hU₃]; rw [hankelF_add β σ k hδ]; ring)
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  -- `φ` as a loop integral
  have hφ : ∀ t : ℝ, 0 ≤ t → 2 * π * I * wrightPhi (-σ) β (-(t : ℂ)) =
      (∫ x, W₁ x * cexp (-(t * U₁ x)) ∂μ) - (∫ x, W₂ x * cexp (-(t * U₂ x)) ∂μ) +
        ∫ x, W₃ x * cexp (-(t * U₃ x)) ∂ν := fun t ht => by
    have h1 := ((piece_exp (mr a1) (mr b1) ht (i1 t ht)).sub (piece_exp (mr a2) (mr b2) ht (i2 t ht))).add
      (piece_exp a3.aestronglyMeasurable b3.aestronglyMeasurable ht (i3 t))
    refine ((dlmf_10_46_1 (by linarith : -1 < -σ) β (-(t : ℂ))).mul_left (2 * π * I)).unique ?_
    refine h1.congr_fun fun k => ?_
    rw [← mul_sub, ← mul_add, hpow, ← div_div]; ring
  -- the pieces
  obtain ⟨j1, k1⟩ := piece_laplace w1 (mr b1) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact loopU_re_ge hσ0 hδ (le_of_lt hr) (abs_of_pos (by linarith)).le hσθ) hδm
  obtain ⟨j2, k2⟩ := piece_laplace w2 (mr b2) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact loopU_re_ge hσ0 hδ (le_of_lt hr) (by rw [abs_neg, abs_of_pos (by linarith)]) hσθ) hδm
  obtain ⟨j3, k3⟩ := piece_laplace w3 b3.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hφ
    exact loopU_re_ge hσ0 hδ le_rfl (abs_le.2 ⟨hφ.1.le, hφ.2⟩) hσθ) hδm
  have hj := (j1.sub j2).add j3
  have he : EqOn (fun t : ℝ => (2 * π * I)⁻¹ * (cexp (-(s * t)) * (∫ x, W₁ x * cexp (-(t * U₁ x)) ∂μ) -
      cexp (-(s * t)) * (∫ x, W₂ x * cexp (-(t * U₂ x)) ∂μ) +
      cexp (-(s * t)) * ∫ x, W₃ x * cexp (-(t * U₃ x)) ∂ν))
      (fun t : ℝ => cexp (-(s * t)) * wrightPhi (-σ) β (-(t : ℂ))) (Ioi 0) := fun t ht => by
    have h1 := hφ t (le_of_lt ht)
    simp only
    rw [← mul_sub, ← mul_add, ← h1]
    field_simp
  refine ⟨IntegrableOn.congr_fun ?_ he measurableSet_Ioi, ?_⟩
  · exact hj.const_mul (2 * π * I)⁻¹
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul]
  have hsplit : ∫ t in Ioi (0 : ℝ), (cexp (-(s * t)) * (∫ x, W₁ x * cexp (-(t * U₁ x)) ∂μ) -
      cexp (-(s * t)) * (∫ x, W₂ x * cexp (-(t * U₂ x)) ∂μ) +
      cexp (-(s * t)) * ∫ x, W₃ x * cexp (-(t * U₃ x)) ∂ν) =
      (∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * (∫ x, W₁ x * cexp (-(t * U₁ x)) ∂μ)) -
      (∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * (∫ x, W₂ x * cexp (-(t * U₂ x)) ∂μ)) +
      ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ∫ x, W₃ x * cexp (-(t * U₃ x)) ∂ν := by
    rw [← integral_sub j1 j2]
    exact integral_add (j1.sub j2) j3
  rw [hsplit]
  refine (((k1.sub k2).add k3).mul_left (2 * π * I)⁻¹).unique ?_
  refine (dlmf_10_46_3 hσ0 (β + σ) (-s)).congr_fun fun k => ?_
  rw [← mul_sub, ← mul_add, hinv]
  field_simp

/-- "The Laplace transform of `φ(ρ, β; z)` can be expressed in terms of the Mittag-Leffler function" (§10.46),
`−1 < ρ < 0`: `∫₀^∞ e^{−st}φ(ρ, β; −t) dt = E_{−ρ,β−ρ}(−s)` for all `s ∈ ℂ`. -/
theorem laplace_wrightPhi_neg {ρ : ℝ} (h1 : -1 < ρ) (h0 : ρ < 0) (β s : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * wrightPhi ρ β (-(t : ℂ))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * wrightPhi ρ β (-(t : ℂ)) = mittagLefflerE (-ρ) (β - ρ) (-s) := by
  have h := loop_laplace (σ := -ρ) (by linarith) (by linarith) β s
  rw [neg_neg] at h
  rwa [ofReal_neg, ← sub_eq_add_neg] at h

end Azurite.DLMF
