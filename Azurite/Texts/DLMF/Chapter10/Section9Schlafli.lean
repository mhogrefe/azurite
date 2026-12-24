/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9
public import Azurite.Texts.DLMF.Chapter5.Section9Hankel

@[expose] public section

/-!
# DLMF §10.9: Schläfli's loop integral

Summing Hankel's loop integral (5.9.2) for `1/Γ(ν+k+1)` against `(−¼z²)^k/k!` gives
`J_ν(z) = (½z)^ν (2πi)⁻¹ ∫ e^{s − z²/(4s)} s^{−ν−1} ds` over the keyhole loop around `(−∞, 0]`
(`besselJ_eq_schlafliLoop`; DLMF 10.9.19). The kernel `schlafliK` is `hankelF (ν+1)` times
`e^{−z²/(4s)}`; on each piece of the loop the exponential series is integrated termwise.

**10.9.6** for `z = x > 0` (`dlmf_10_9_6_real`): with `δ = x/2`, the arc `s = (x/2)e^{iθ}` gives
`i(x/2)^{−ν} ∫_{−π}^{π} e^{i(x sin θ − νθ)} dθ` (`schlafliK_arc`), and on the rays `arg s = ±π`
the substitution `s = −(x/2)e^u` gives `e^{∓νπi}(x/2)^{−ν} ∫₀^∞ e^{−x sinh u − νu} du`
(`schlafliK_ray`, `integral_schlafli_ray_subst`).

**10.9.6** for `|ph z| < ½π` (`dlmf_10_9_6`) by analytic continuation in `z`: both sides are
holomorphic on `ℜz > 0` (`differentiable_schlafliC`; `differentiableOn_schlafliT`, dominated by
`sinh t · e^{ct − ε sinh t}`, integrable by `exp_mul_sub_sinh_le`) and agree on `(0, ∞)`.
**10.9.7** (`dlmf_10_9_7`): for `ν ∉ ℤ` from 10.9.6 at `±ν` and `θ ↦ π − θ`
(`integral_cos_add_eq`); at the integers by continuity in `ν` (`continuous_schlafliT`,
`continuous_schlafliS`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `e^{s − z²/(4s)} s^{−ν−1}` at `s = r e^{iϑ}` (branch of `hankelF`). -/
noncomputable def schlafliK (ν z : ℂ) (r ϑ : ℝ) : ℂ :=
  hankelF (ν + 1) r ϑ * cexp (-(z ^ 2 / (4 * (r * cexp (ϑ * I)))))

/-- The coefficients `(−¼z²)^k/k!`. -/
noncomputable def schlafliC (z : ℂ) (k : ℕ) : ℂ := (-(z ^ 2 / 4)) ^ k / (k ! : ℂ)

theorem hankelF_add_nat (ν : ℂ) (k : ℕ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    hankelF (ν + k + 1) r ϑ = hankelF (ν + 1) r ϑ * ((r : ℂ) * cexp (ϑ * I))⁻¹ ^ k := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have e1 : (r : ℂ) ^ (-(ν + k + 1)) = (r : ℂ) ^ (-(ν + 1)) * ((r : ℂ) ^ k)⁻¹ := by
    rw [show -(ν + k + 1) = -(ν + 1) + -(k : ℂ) by ring, cpow_add _ _ hr0, cpow_neg (r : ℂ) (k : ℂ),
      cpow_natCast]
  have e2 : cexp (-((ν + k + 1) * ϑ * I)) = cexp (-((ν + 1) * ϑ * I)) * (cexp (ϑ * I) ^ k)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  unfold hankelF
  rw [e1, e2, inv_pow, mul_pow, mul_inv]
  ring

/-- Pointwise: `∑ (−¼z²)^k/k! · hankelF(ν+k+1) = schlafliK`. -/
theorem hasSum_schlafliK (ν z : ℂ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    HasSum (fun k : ℕ => schlafliC z k * hankelF (ν + k + 1) r ϑ) (schlafliK ν z r ϑ) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-(z ^ 2 / (4 * (r * cexp (ϑ * I)))))).mul_left
    (hankelF (ν + 1) r ϑ)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun k => ?_
  rw [schlafliC, hankelF_add_nat ν k hr]
  rw [show -(z ^ 2 / (4 * (r * cexp (ϑ * I)))) = -(z ^ 2 / 4) * ((r : ℂ) * cexp (ϑ * I))⁻¹ by
    field_simp, mul_pow]
  ring

/-- `‖hankelF w r ϑ‖ = e^{r cos ϑ} r^{−ℜw} e^{ℑw ϑ}`. -/
theorem norm_hankelF_eq (w : ℂ) {r : ℝ} (hr : 0 < r) (ϑ : ℝ) :
    ‖hankelF w r ϑ‖ = Real.exp (r * Real.cos ϑ) * (r ^ (-w.re) * Real.exp (w.im * ϑ)) := by
  unfold hankelF
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos hr]
  congr 1
  · congr 1; simp [mul_re, exp_ofReal_mul_I_re]
  · congr 1
    · simp

/-- `r^a e^{−r}` is integrable on `(δ, ∞)` for every real `a` (`δ > 0`). -/
theorem integrableOn_rpow_mul_exp_neg_Ioi {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ a * Real.exp (-r)) (Ioi δ) := by
  set s : ℝ := max a 0 + 1
  have hs : 0 < s := by positivity
  have hG := (Real.GammaIntegral_convergent hs).mono_set (Ioi_subset_Ioi hδ.le)
  refine (hG.const_mul (δ ^ (a - (s - 1)))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun r : ℝ => r ^ a * Real.exp (-r)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hδ.trans hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : r ^ (a - (s - 1)) ≤ δ ^ (a - (s - 1)) :=
      Real.rpow_le_rpow_of_nonpos hδ hr.le (by simp only [s]; linarith [le_max_left a 0])
    have h2 : r ^ a = r ^ (a - (s - 1)) * r ^ (s - 1) := by
      rw [← Real.rpow_add hr0]; ring_nf
    rw [h2]
    calc r ^ (a - (s - 1)) * r ^ (s - 1) * Real.exp (-r)
        ≤ δ ^ (a - (s - 1)) * r ^ (s - 1) * Real.exp (-r) := by gcongr
      _ = δ ^ (a - (s - 1)) * (Real.exp (-r) * r ^ (s - 1)) := by ring

/-! ### Termwise integration on the loop -/

theorem summable_schlafli_bound (z : ℂ) {δ : ℝ} (_hδ : 0 < δ) :
    Summable fun k : ℕ => (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) :=
  Real.summable_pow_div_factorial _

theorem norm_schlafliC_hankelF_le (ν z : ℂ) (k : ℕ) {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (ϑ : ℝ) :
    ‖schlafliC z k * hankelF (ν + k + 1) r ϑ‖ ≤
      (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) * ‖hankelF (ν + 1) r ϑ‖ := by
  have hr0 : 0 < r := hδ.trans_le hr
  have hc : ‖schlafliC z k‖ = (‖z‖ ^ 2 / 4) ^ k / (k ! : ℝ) := by
    rw [schlafliC, norm_div, norm_pow, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
    norm_num
  have hs : ‖((r : ℂ) * cexp (ϑ * I))⁻¹ ^ k‖ = r⁻¹ ^ k := by
    rw [norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      norm_cexp_mul_I_ofReal, mul_one]
  rw [hankelF_add_nat ν k hr0, norm_mul, norm_mul, hc, hs]
  have h1 : (r⁻¹) ^ k ≤ (δ⁻¹) ^ k := pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ hr) k
  calc (‖z‖ ^ 2 / 4) ^ k / (k ! : ℝ) * (‖hankelF (ν + 1) r ϑ‖ * r⁻¹ ^ k)
      ≤ (‖z‖ ^ 2 / 4) ^ k / (k ! : ℝ) * (‖hankelF (ν + 1) r ϑ‖ * δ⁻¹ ^ k) := by gcongr
    _ = _ := by rw [div_pow, div_pow, div_pow]; ring

theorem measurable_hankelF (w : ℂ) (ϑ : ℝ) : Measurable fun r : ℝ => hankelF w r ϑ := by
  unfold hankelF; fun_prop

/-- On a ray `arg s = ϑ` with `cos ϑ = −1`: `∑ c_k hankelRay(ν+k+1) = ∫_δ^∞ schlafliK e^{iϑ}`. -/
theorem hasSum_schlafliRay (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) {ϑ : ℝ} (hϑ : Real.cos ϑ = -1) :
    HasSum (fun k : ℕ => schlafliC z k * hankelRay (ν + k + 1) δ ϑ)
      (∫ r in Ioi δ, schlafliK ν z r ϑ * cexp (ϑ * I)) := by
  have hint : IntegrableOn (fun r : ℝ => ‖hankelF (ν + 1) r ϑ‖) (Ioi δ) := by
    refine IntegrableOn.congr_fun (μ := volume) (s := Ioi δ)
      ((integrableOn_rpow_mul_exp_neg_Ioi hδ (-(ν + 1).re)).const_mul
        (Real.exp ((ν + 1).im * ϑ))) (fun r hr => ?_) measurableSet_Ioi
    rw [norm_hankelF_eq _ (hδ.trans hr), hϑ]; ring_nf
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi δ))
    (F := fun k r => schlafliC z k * hankelF (ν + k + 1) r ϑ * cexp (ϑ * I))
    (f := fun r => schlafliK ν z r ϑ * cexp (ϑ * I))
    (fun k r => (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) * ‖hankelF (ν + 1) r ϑ‖)
    (fun k => ((measurable_hankelF _ ϑ).const_mul _ |>.mul_const _).aestronglyMeasurable)
    (fun k => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => by
      rw [norm_mul, norm_cexp_mul_I_ofReal, mul_one]
      exact norm_schlafliC_hankelF_le ν z k hδ (le_of_lt hr) ϑ))
    (Eventually.of_forall fun r => (summable_schlafli_bound z hδ).mul_right _)
    (by
      simp_rw [tsum_mul_right]
      exact hint.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
      (hasSum_schlafliK ν z (hδ.trans hr) ϑ).mul_right _))
  refine hsum.congr_fun fun k => ?_
  simp only [hankelRay]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun r => by ring)

/-- On the arc `|s| = δ`, `−β ≤ arg s ≤ α`: `∑ c_k hankelArc(ν+k+1) = ∫ schlafliK · iδe^{iθ}`. -/
theorem hasSum_schlafliArc (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (α β : ℝ) :
    HasSum (fun k : ℕ => schlafliC z k * hankelArc (ν + k + 1) δ α β)
      (∫ θ in (-β)..α, schlafliK ν z δ θ * (I * δ * cexp (θ * I))) := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := -β) (b := α)).exists_bound_of_continuousOn
    (f := fun θ : ℝ => ‖hankelF (ν + 1) δ θ‖ * δ)
    (by unfold hankelF; fun_prop)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -β) (b := α)
    (F := fun k θ => schlafliC z k * (hankelF (ν + k + 1) δ θ * (I * δ * cexp (θ * I))))
    (f := fun θ => schlafliK ν z δ θ * (I * δ * cexp (θ * I)))
    (fun k _ => (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) * M)
    (fun k => (by unfold hankelF; fun_prop : Continuous fun θ : ℝ =>
      schlafliC z k * (hankelF (ν + k + 1) δ θ * (I * δ * cexp (θ * I)))).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun θ hθ => by
      have hb := norm_schlafliC_hankelF_le ν z k hδ le_rfl θ
      have hMθ := hM θ (uIoc_subset_uIcc hθ)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hMθ
      have hn : ‖I * (δ : ℂ) * cexp (θ * I)‖ = δ := by
        rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hδ, norm_cexp_mul_I_ofReal, mul_one]
      rw [← mul_assoc, norm_mul _ (I * (δ : ℂ) * cexp (θ * I)), hn]
      calc ‖schlafliC z k * hankelF (ν + k + 1) δ θ‖ * δ
          ≤ (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) * ‖hankelF (ν + 1) δ θ‖ * δ := by gcongr
        _ ≤ (‖z‖ ^ 2 / 4 / δ) ^ k / (k ! : ℝ) * M := by
          rw [mul_assoc]; gcongr)
    (Eventually.of_forall fun θ _ => (summable_schlafli_bound z hδ).mul_right _)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => by
      have := (hasSum_schlafliK ν z hδ θ).mul_right (I * δ * cexp (θ * I))
      exact this.congr_fun fun k => by ring)
  refine hsum.congr_fun fun k => ?_
  simp only [hankelArc]
  rw [intervalIntegral.integral_const_mul]

/-- `J_ν(z) = (½z)^ν (2πi)⁻¹ [R(π) − R(−π) + A]` with the summed loop pieces (DLMF 10.9.19). -/
theorem besselJ_eq_schlafliLoop (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    besselJ ν z = (1 / 2 * z) ^ ν / (2 * π * I) *
      ((∫ r in Ioi δ, schlafliK ν z r π * cexp (π * I)) -
        (∫ r in Ioi δ, schlafliK ν z r (-π) * cexp ((-π : ℝ) * I)) +
        ∫ θ in (-π)..π, schlafliK ν z δ θ * (I * δ * cexp (θ * I))) := by
  have hR1 := hasSum_schlafliRay ν z hδ (ϑ := π) Real.cos_pi
  have hR2 := hasSum_schlafliRay ν z hδ (ϑ := -π) (by rw [Real.cos_neg, Real.cos_pi])
  have hA := hasSum_schlafliArc ν z hδ π π
  have hL := (hR1.sub hR2).add hA
  have hπI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hk : ∀ k : ℕ, (-1) ^ k * (1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1)) =
      (2 * π * I)⁻¹ * (schlafliC z k * hankelRay (ν + k + 1) δ π -
        schlafliC z k * hankelRay (ν + k + 1) δ (-π) +
          schlafliC z k * hankelArc (ν + k + 1) δ π π) :=
    fun k => by
      have hp := Real.pi_pos
      have hl := hankelLoop_eq (ν + k + 1) (α := π) (β := π) hδ (by linarith) (by linarith)
        (by linarith) (by linarith)
      simp only [hankelLoop] at hl
      rw [show schlafliC z k * hankelRay (ν + k + 1) δ π -
          schlafliC z k * hankelRay (ν + k + 1) δ (-π) +
          schlafliC z k * hankelArc (ν + k + 1) δ π π = schlafliC z k * (hankelRay (ν + k + 1) δ π -
          hankelRay (ν + k + 1) δ (-π) + hankelArc (ν + k + 1) δ π π) by ring, hl, schlafliC,
        show (-(z ^ 2 / 4)) ^ k = (-1) ^ k * (1 / 4 * z ^ 2) ^ k by rw [← mul_pow]; ring_nf]
      field_simp
  rw [besselJ]
  simp_rw [hk]
  rw [tsum_mul_left, hL.tsum_eq]
  ring


/-! ### Schläfli's integral 10.9.6 for `x > 0` -/

/-- The ray integral
`∫_{x/2}^∞ e^{−r + x²/(4r)} r^{−ν−1} dr = (½x)^{−ν} ∫₀^∞ e^{−x sinh u − νu} du`. -/
theorem integral_schlafli_ray_subst (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ r in Ioi (x / 2), cexp (-(r : ℂ) + (x : ℂ) ^ 2 / (4 * r)) * (r : ℂ) ^ (-(ν + 1)) =
      ((x / 2 : ℝ) : ℂ) ^ (-ν) * ∫ u in Ioi (0 : ℝ), cexp (-(x * Real.sinh u : ℝ) - ν * u) := by
  have hx2 : 0 < x / 2 := by positivity
  have himg : (fun u : ℝ => x / 2 * Real.exp u) '' Ioi 0 = Ioi (x / 2) := by
    ext r; constructor
    · rintro ⟨u, hu, rfl⟩
      exact lt_mul_of_one_lt_right hx2 (by simpa using Real.exp_lt_exp.2 hu)
    · intro hr
      refine ⟨Real.log (r / (x / 2)), ?_, ?_⟩
      · exact Real.log_pos ((one_lt_div hx2).2 hr)
      · simp only; rw [Real.exp_log (div_pos (hx2.trans hr) hx2)]; field_simp
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun u : ℝ => x / 2 * Real.exp u) (f' := fun u => x / 2 * Real.exp u) measurableSet_Ioi
    (fun u _ => ((Real.hasDerivAt_exp u).const_mul (x / 2)).hasDerivWithinAt)
    (fun a _ b _ h => by
      simp only at h
      exact Real.exp_injective (mul_left_cancel₀ hx2.ne' h))
    (fun r : ℝ => cexp (-(r : ℂ) + (x : ℂ) ^ 2 / (4 * r)) * (r : ℂ) ^ (-(ν + 1)))
  rw [himg] at hcv
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [real_smul]
  rw [abs_of_pos (by positivity)]
  have hpow : (((x / 2 * Real.exp u : ℝ)) : ℂ) ^ (-(ν + 1)) =
      ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1)) * cexp (-(ν + 1) * u) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hx2.le (Real.exp_pos u).le, ofReal_exp,
      cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos])
        (by simp [Real.pi_pos.le])]
    ring_nf
  have hneg : ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1)) = ((x / 2 : ℝ) : ℂ) ^ (-ν) / ((x / 2 : ℝ) : ℂ) := by
    rw [show -(ν + 1) = -ν - 1 by ring, cpow_sub _ _ (ofReal_ne_zero.2 hx2.ne'), cpow_one]
  rw [hpow, hneg]
  have hx2c : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx2.ne'
  have he : cexp (-(((x / 2 * Real.exp u : ℝ)) : ℂ) +
      (x : ℂ) ^ 2 / (4 * ((x / 2 * Real.exp u : ℝ) : ℂ))) =
      cexp (-(x * Real.sinh u : ℝ)) := by
    congr 1
    rw [Real.sinh_eq]
    push_cast
    rw [Complex.exp_neg]
    have : cexp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    ring
  rw [he]
  push_cast
  rw [show -((x : ℂ) * Complex.sinh u) - ν * u =
    -((x : ℂ) * Complex.sinh u) + -(ν + 1) * u + u by ring, Complex.exp_add, Complex.exp_add]
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  field_simp


theorem schlafliK_ray (ν : ℂ) (x : ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ) (hσ : σ = π ∨ σ = -π) :
    schlafliK ν x r σ * cexp (σ * I) =
      cexp (-(ν * σ * I)) * (cexp (-(r : ℂ) + (x : ℂ) ^ 2 / (4 * r)) * (r : ℂ) ^ (-(ν + 1))) := by
  have he : cexp (σ * I) = -1 := by
    rcases hσ with rfl | rfl
    · exact Complex.exp_pi_mul_I
    · push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  unfold schlafliK hankelF
  rw [he]
  have e1 : cexp (-((ν + 1) * σ * I)) = cexp (-(ν * σ * I)) * (cexp (σ * I))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  rw [e1, he, show -((x : ℂ) ^ 2 / (4 * (r * -1))) = (x : ℂ) ^ 2 / (4 * r) by ring,
    show (r : ℂ) * -1 = -r by ring, Complex.exp_add]
  field_simp

theorem schlafliK_arc (ν : ℂ) {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    schlafliK ν x (x / 2) θ * (I * ((x / 2 : ℝ) : ℂ) * cexp (θ * I)) =
      I * ((x / 2 : ℝ) : ℂ) ^ (-ν) * cexp (I * (x * Real.sin θ - ν * θ)) := by
  have hx2 : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have heθ : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  unfold schlafliK hankelF
  have hcp : ((x / 2 : ℝ) : ℂ) ^ (-(ν + 1)) = ((x / 2 : ℝ) : ℂ) ^ (-ν) / ((x / 2 : ℝ) : ℂ) := by
    rw [show -(ν + 1) = -ν - 1 by ring, cpow_sub _ _ hx2, cpow_one]
  rw [hcp]
  have hsin := ofReal_sin_eq θ
  have hexp : cexp (((x / 2 : ℝ) : ℂ) * cexp (θ * I)) *
      cexp (-((x : ℂ) ^ 2 / (4 * (((x / 2 : ℝ) : ℂ) * cexp (θ * I))))) *
      cexp (-((ν + 1) * θ * I)) * cexp (θ * I) = cexp (I * (x * Real.sin θ - ν * θ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hsin]
    congr 1
    rw [Complex.exp_neg (θ * I)]
    push_cast
    field_simp
    ring_nf
  rw [← hexp]
  field_simp

/-- **DLMF 10.9.6** for `z = x > 0`:
`J_ν(x) = (1/π) ∫₀^π cos(x sin θ − νθ) dθ − (sin νπ/π) ∫₀^∞ e^{−x sinh t − νt} dt`. -/
theorem dlmf_10_9_6_real (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ ν x = 1 / π * (∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - ν * θ)) -
      sin (ν * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - ν * t) := by
  have hx2 : 0 < x / 2 := by positivity
  have hx2c : ((x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hx2.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [besselJ_eq_schlafliLoop ν x hx2]
  -- the rays
  have hR : ∀ σ : ℝ, σ = π ∨ σ = -π → ∫ r in Ioi (x / 2), schlafliK ν x r σ * cexp (σ * I) =
      cexp (-(ν * σ * I)) * (((x / 2 : ℝ) : ℂ) ^ (-ν) *
        ∫ u in Ioi (0 : ℝ), cexp (-(x * Real.sinh u : ℝ) - ν * u)) := by
    intro σ hσ
    rw [← integral_schlafli_ray_subst ν hx, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr =>
      schlafliK_ray ν x (hx2.trans hr) σ hσ
  rw [hR π (Or.inl rfl), show ((-π : ℝ) : ℂ) = -(π : ℂ) by push_cast; ring]
  rw [show (∫ r in Ioi (x / 2), schlafliK ν x r (-π) * cexp (-(π : ℂ) * I)) =
    ∫ r in Ioi (x / 2), schlafliK ν x r (-π) * cexp (((-π : ℝ) : ℂ) * I) by push_cast; rfl,
    hR (-π) (Or.inr rfl)]
  -- the arc
  have hA : ∫ θ in (-π)..π, schlafliK ν x (x / 2) θ * (I * ((x / 2 : ℝ) : ℂ) * cexp (θ * I)) =
      I * ((x / 2 : ℝ) : ℂ) ^ (-ν) * (2 * ∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - ν * θ)) := by
    simp_rw [schlafliK_arc ν hx]
    rw [intervalIntegral.integral_const_mul,
      integral_neg_pi_pi_eq_add_neg (f := fun θ : ℝ => cexp (I * (x * Real.sin θ - ν * θ)))
        (by fun_prop)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (μ := volume) fun θ _ => ?_
    rw [cos_eq_half_exp, Real.sin_neg]
    push_cast
    ring_nf
  push_cast at hA ⊢
  rw [hA]
  -- algebra
  have hpw : (1 / 2 * (x : ℂ)) ^ ν * ((x : ℂ) / 2) ^ (-ν) = 1 := by
    rw [cpow_neg, show 1 / 2 * (x : ℂ) = (x : ℂ) / 2 by ring,
      mul_inv_cancel₀ ((cpow_ne_zero_iff).mpr (Or.inl (by push_cast at hx2c; exact hx2c)))]
  have hsin : cexp (-(ν * π * I)) - cexp (-(ν * -π * I)) = -2 * I * sin (ν * π) := by
    rw [Complex.sin]; ring_nf; rw [I_sq]; ring_nf
  generalize ∫ u in Ioi (0 : ℝ), cexp (-((x : ℂ) * Complex.sinh u) - ν * u) = T
  generalize ∫ θ in (0 : ℝ)..π, cos ((x : ℂ) * Complex.sin θ - ν * θ) = C
  generalize ((x : ℂ) / 2) ^ (-ν) = q at hpw ⊢
  generalize (1 / 2 * (x : ℂ)) ^ ν = p at hpw ⊢
  generalize cexp (-(ν * π * I)) = e1 at hsin ⊢
  generalize cexp (-(ν * -π * I)) = e2 at hsin ⊢
  generalize sin (ν * π) = sn at hsin ⊢
  rw [show e1 * (q * T) - e2 * (q * T) + I * q * (2 * C) = q * (T * (e1 - e2) + 2 * I * C) by ring,
    hsin]
  field_simp
  linear_combination (C - sn * T) * hpw


/-! ### 10.9.6 for `ℜz > 0` -/

/-- `e^{ct − ε sinh t} ≤ K e^{−t}` for `t ≥ 0`. -/
theorem exp_mul_sub_sinh_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (c * t - ε * Real.sinh t) ≤ K * Real.exp (-t) := by
  set N : ℕ := ⌈c⌉₊ + 1
  set a : ℝ := ε / 2
  have ha : 0 < a := by positivity
  refine ⟨Real.exp a * (N ! / a ^ N), fun t ht => ?_⟩
  have hx1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hsinh : (Real.exp t - 1) / 2 ≤ Real.sinh t := by
    rw [Real.sinh_eq]; have := Real.exp_le_one_iff.2 (neg_nonpos.2 ht); linarith
  have hc : c * t ≤ ((N : ℝ) - 1) * t := by
    apply mul_le_mul_of_nonneg_right _ ht
    have := Nat.le_ceil c; simp only [N]; push_cast; linarith
  have h1 : Real.exp (c * t - ε * Real.sinh t) ≤
      Real.exp a * (Real.exp (N * t) * Real.exp (-(a * Real.exp t))) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [a]; nlinarith [hsinh, hε]
  have h2 : Real.exp (N * t) * Real.exp (-(a * Real.exp t)) ≤ N ! / a ^ N := by
    have hf := Real.pow_div_factorial_le_exp (a * Real.exp t) (by positivity) N
    rw [show Real.exp (N * t) = Real.exp t ^ N by rw [← Real.exp_nat_mul], Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at hf
    nlinarith [hf, pow_pos ha N, Real.exp_pos (a * Real.exp t)]
  calc Real.exp (c * t - ε * Real.sinh t)
      ≤ Real.exp a * (Real.exp (N * t) * Real.exp (-(a * Real.exp t))) * Real.exp (-t) := h1
    _ ≤ Real.exp a * (N ! / a ^ N) * Real.exp (-t) := by gcongr

theorem integrableOn_exp_mul_sub_sinh (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => Real.exp (c * t - ε * Real.sinh t)) (Ioi 0) := by
  obtain ⟨K, hK⟩ := exp_mul_sub_sinh_le c hε
  refine (((exp_neg_integrableOn_Ioi 0 one_pos).const_mul K)).mono'
    (by fun_prop : Measurable fun t => Real.exp (c * t - ε * Real.sinh t)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul, one_mul]
  exact hK t (le_of_lt ht)

theorem integrableOn_sinh_mul_exp_mul_sub_sinh (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => Real.sinh t * Real.exp (c * t - ε * Real.sinh t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_sub_sinh (c + 1) hε).mono'
    ((by fun_prop : Measurable fun t => Real.sinh t * Real.exp (c * t - ε * Real.sinh t))
      |>.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 (le_of_lt ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hse : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-t), Real.exp_pos t]
  calc Real.sinh t * Real.exp (c * t - ε * Real.sinh t)
      ≤ Real.exp t * Real.exp (c * t - ε * Real.sinh t) := by gcongr
    _ = Real.exp ((c + 1) * t - ε * Real.sinh t) := by rw [← Real.exp_add]; ring_nf

theorem norm_cexp_sinh (z ν : ℂ) (t : ℝ) :
    ‖cexp (-(z * Real.sinh t) - ν * t)‖ = Real.exp (-ν.re * t - z.re * Real.sinh t) := by
  rw [Complex.norm_exp]; congr 1
  simp only [sub_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; ring

/-- `z ↦ ∫₀^∞ e^{−z sinh t − νt} dt` is holomorphic on `ℜz > 0`. -/
theorem differentiableOn_schlafliT (ν : ℂ) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - ν * t))
      {z | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set ε := z₀.re / 2
  have hε : 0 < ε := by positivity
  have hre : ∀ z ∈ Metric.ball z₀ ε, ε < z.re := fun z hz => by
    have := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_re, abs_lt] at this; simp only [ε] at this ⊢; linarith [this.1]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z t => cexp (-(z * Real.sinh t) - ν * t))
    (F' := fun z t => -(Real.sinh t : ℂ) * cexp (-(z * Real.sinh t) - ν * t))
    (bound := fun t => Real.sinh t * Real.exp (-ν.re * t - ε * Real.sinh t))
    (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z => (by fun_prop : Continuous fun t : ℝ =>
      cexp (-(z * Real.sinh t) - ν * t)).aestronglyMeasurable)
    (by
      refine (integrableOn_exp_mul_sub_sinh (-ν.re) hz₀').mono'
        ((by fun_prop : Continuous fun t : ℝ => cexp (-(z₀ * Real.sinh t) - ν * t))
          |>.aestronglyMeasurable) ?_
      exact Eventually.of_forall fun t => by rw [norm_cexp_sinh])
    ((by fun_prop : Continuous fun t : ℝ =>
      -(Real.sinh t : ℂ) * cexp (-(z₀ * Real.sinh t) - ν * t)).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht z hz => by
      have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 (le_of_lt ht)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
        norm_cexp_sinh]
      gcongr
      nlinarith [hre z hz]))
    (integrableOn_sinh_mul_exp_mul_sub_sinh (-ν.re) hε)
    (Eventually.of_forall fun t z _ => by
      have := ((((hasDerivAt_id z).mul_const (Real.sinh t : ℂ)).neg).sub_const (ν * t)).cexp
      exact this.congr_deriv (by simp [id]; ring))
  exact hd.2.differentiableAt.differentiableWithinAt

/-- `z ↦ ∫₀^π cos(z sin θ − νθ) dθ` is entire. -/
theorem differentiable_schlafliC (ν : ℂ) :
    Differentiable ℂ fun z => ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ) := by
  have e : (fun z => ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ)) = fun z =>
      1 / 2 * (∫ θ in (0 : ℝ)..π, cexp (-(I * ν * θ)) * cexp (-(z * (-(I * Real.sin θ))))) +
        1 / 2 * ∫ θ in (0 : ℝ)..π, cexp (I * ν * θ) * cexp (-(z * (I * Real.sin θ))) := by
    funext z
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [cos_eq_half_exp, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [e]
  exact ((differentiable_integral_mul_cexp (by fun_prop) (by fun_prop) 0 π).const_mul _).add
    ((differentiable_integral_mul_cexp (by fun_prop) (by fun_prop) 0 π).const_mul _)

/-- **DLMF 10.9.6** (Schläfli's integral): for `|ph z| < ½π`,
`J_ν(z) = (1/π) ∫₀^π cos(z sin θ − νθ) dθ − (sin νπ/π) ∫₀^∞ e^{−z sinh t − νt} dt`. -/
theorem dlmf_10_9_6 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselJ ν z = 1 / π * (∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ)) -
      sin (ν * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - ν * t) := by
  set U : Set ℂ := {z | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (besselJ ν) U := fun w hw =>
    dlmf_10_2_2_analytic ν w (by rw [mem_slitPlane_iff]; left; exact hw)
  have hg : AnalyticOnNhd ℂ (fun z => 1 / π * (∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ)) -
      sin (ν * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - ν * t)) U :=
    (((differentiable_schlafliC ν).const_mul _).differentiableOn.sub
      ((differentiableOn_schlafliT ν).const_mul _)).analyticOnNhd hUo
  have hseq : Filter.Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have := (continuous_ofReal.tendsto 1).comp h1
      rwa [ofReal_one] at this
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      have h' := congrArg Complex.re h
      rw [ofReal_re, one_re] at h'
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), besselJ ν w = 1 / π * (∫ θ in (0 : ℝ)..π,
      cos (w * Real.sin θ - ν * θ)) - sin (ν * π) / π *
        ∫ t in Ioi (0 : ℝ), cexp (-(w * Real.sinh t) - ν * t) := by
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    have hx : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    rw [dlmf_10_9_6_real ν hx]
    push_cast; rfl
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc (by simp [U]) hfreq hz


/-! ### 10.9.7 -/

/-- `T_μ(z) = ∫₀^∞ e^{−z sinh t − μt} dt`. -/
noncomputable def schlafliT (z μ : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - μ * t)

/-- `S_μ(z) = ∫₀^π sin(z sin θ − μθ) dθ`. -/
noncomputable def schlafliS (z μ : ℂ) : ℂ := ∫ θ in (0 : ℝ)..π, sin (z * Real.sin θ - μ * θ)

theorem integrableOn_schlafliT {z : ℂ} (hz : 0 < z.re) (μ : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(z * Real.sinh t) - μ * t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_sub_sinh (-μ.re) hz).mono'
    ((by fun_prop : Continuous fun t : ℝ => cexp (-(z * Real.sinh t) - μ * t))
      |>.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t => by rw [norm_cexp_sinh]

theorem continuous_schlafliT {z : ℂ} (hz : 0 < z.re) : Continuous (schlafliT z) := by
  refine continuous_iff_continuousAt.2 fun μ₀ => ?_
  refine continuousAt_of_dominated (μ := volume.restrict (Ioi 0))
    (bound := fun t => Real.exp ((|μ₀.re| + 1) * t - z.re * Real.sinh t))
    (Eventually.of_forall fun μ => (by fun_prop : Continuous fun t : ℝ =>
      cexp (-(z * Real.sinh t) - μ * t)).aestronglyMeasurable) ?_
    (integrableOn_exp_mul_sub_sinh _ hz)
    (Eventually.of_forall fun t => (by fun_prop : Continuous fun μ : ℂ =>
      cexp (-(z * Real.sinh t) - μ * t)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds μ₀ one_pos] with μ hμ
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [norm_cexp_sinh]
  apply Real.exp_le_exp.2
  have h1 : |μ.re - μ₀.re| < 1 := by
    have := (Complex.abs_re_le_norm (μ - μ₀)).trans_lt (by rw [← dist_eq_norm]; exact hμ)
    rwa [sub_re] at this
  rw [abs_lt] at h1
  have h2 := neg_abs_le μ₀.re
  have ht0 : 0 < t := ht
  nlinarith

theorem continuous_schlafliS (z : ℂ) : Continuous (schlafliS z) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun μ θ => sin (z * Real.sin θ - μ * θ)) (by fun_prop) 0 π

/-- `∫₀^π cos(z sin θ + μθ) dθ = cos(μπ) C_μ − sin(μπ) S_μ`. -/
theorem integral_cos_add_eq (z μ : ℂ) :
    ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - -μ * θ) =
      cos (μ * π) * (∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - μ * θ)) -
        sin (μ * π) * schlafliS z μ := by
  have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
    (fun θ : ℝ => cos (z * Real.sin θ - -μ * θ)) π
  rw [sub_self, sub_zero] at e
  rw [← e, schlafliS, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.sin_pi_sub, show z * (Real.sin θ : ℂ) - -μ * ((π - θ : ℝ) : ℂ) =
    (z * Real.sin θ - μ * θ) + μ * π by push_cast; ring, Complex.cos_add]
  ring

theorem integral_schlafliY_eq {z : ℂ} (hz : 0 < z.re) (μ : ℂ) :
    ∫ t in Ioi (0 : ℝ), (cexp (μ * t) + cexp (-(μ * t)) * cos (μ * π)) *
      cexp (-(z * Real.sinh t)) = schlafliT z (-μ) + cos (μ * π) * schlafliT z μ := by
  have e : ∀ t : ℝ, (cexp (μ * t) + cexp (-(μ * t)) * cos (μ * π)) * cexp (-(z * Real.sinh t)) =
      cexp (-(z * Real.sinh t) - -μ * t) + cos (μ * π) * cexp (-(z * Real.sinh t) - μ * t) :=
    fun t => by
      rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_add (integrableOn_schlafliT hz _) ((integrableOn_schlafliT hz _).const_mul _),
    integral_const_mul]
  rfl

/-- **DLMF 10.9.7** (Schläfli's integral for `Y_ν`): for `|ph z| < ½π`,
`Y_ν(z) = (1/π) ∫₀^π sin(z sin θ − νθ) dθ
  − (1/π) ∫₀^∞ (e^{νt} + e^{−νt} cos νπ) e^{−z sinh t} dt`. -/
theorem dlmf_10_9_7 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselY ν z = 1 / π * (∫ θ in (0 : ℝ)..π, sin (z * Real.sin θ - ν * θ)) -
      1 / π * ∫ t in Ioi (0 : ℝ), (cexp (ν * t) + cexp (-(ν * t)) * cos (ν * π)) *
        cexp (-(z * Real.sinh t)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the right-hand side in terms of `S`, `T`
  have hR : ∀ μ : ℂ, ∫ t in Ioi (0 : ℝ), (cexp (μ * t) + cexp (-(μ * t)) * cos (μ * π)) *
      cexp (-(z * Real.sinh t)) = schlafliT z (-μ) + cos (μ * π) * schlafliT z μ := by
    intro μ
    have e : ∀ t : ℝ, (cexp (μ * t) + cexp (-(μ * t)) * cos (μ * π)) * cexp (-(z * Real.sinh t)) =
        cexp (-(z * Real.sinh t) - -μ * t) + cos (μ * π) * cexp (-(z * Real.sinh t) - μ * t) :=
      fun t => by
        rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add]; ring_nf
    simp_rw [e]
    rw [integral_add (integrableOn_schlafliT hz _) ((integrableOn_schlafliT hz _).const_mul _),
      integral_const_mul]
    rfl
  simp_rw [hR]
  set F : ℂ → ℂ := fun μ => besselY μ z - (1 / π * schlafliS z μ -
    1 / π * (schlafliT z (-μ) + cos (μ * π) * schlafliT z μ))
  have hF0 : ∀ μ : ℂ, (∀ m : ℤ, μ ≠ m) → F μ = 0 := by
    intro μ hμ
    have hs : sin (μ * π) ≠ 0 := (sin_mul_pi_ne_zero_iff μ).2 hμ
    have hμ' : ∀ m : ℤ, -μ ≠ m := fun m h => hμ (-m) (by push_cast; rw [← h, neg_neg])
    simp only [F]
    rw [dlmf_10_2_3 hμ, dlmf_10_9_6 μ hz, dlmf_10_9_6 (-μ) hz, integral_cos_add_eq,
      show -μ * (π : ℂ) = -(μ * π) by ring, Complex.sin_neg]
    simp only [schlafliT]
    generalize ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - μ * θ) = C
    generalize schlafliS z μ = S
    generalize ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - μ * t) = T1
    generalize ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.sinh t) - -μ * t) = T2
    generalize cos (μ * π) = cs
    generalize sin (μ * π) = sn at hs ⊢
    field_simp
    ring
  have hFc : Continuous F := by
    simp only [F]
    have hY := (dlmf_10_2_3_entire_nu hz0).continuous
    have hT := continuous_schlafliT hz
    exact hY.sub ((continuous_const.mul (continuous_schlafliS z)).sub (continuous_const.mul
      ((hT.comp continuous_neg).add
        ((Complex.continuous_cos.comp (continuous_id.mul continuous_const)).mul hT))))
  have h0 : F ν = 0 := by
    by_cases hi : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hi; exact eq_of_eq_off_int hFc hF0 n
    · push Not at hi; exact hF0 ν hi
  simp only [F, schlafliS] at h0
  linear_combination h0

end Azurite.DLMF
