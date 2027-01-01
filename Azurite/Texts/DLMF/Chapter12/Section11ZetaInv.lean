/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Relations

@[expose] public section

/-!
# The inverse function `t(ζ)` of `ζ(t)` (DLMF 12.11.5) and smoothness of the coefficients at the turning point

* `pcft`: `t(ζ)`, the inverse of the strictly increasing function `ζ(t)`, `t > −1` (12.10.39); it is `C^∞` at `ζ = 0`.
* `contDiffAt_pcf_coeff`: `Aₛ`, `Bₛ`, `Cₛ`, `Dₛ` are `C^∞` at `t = 1`.
-/

open Filter Topology Set
open scoped Real ContDiff

namespace Azurite.DLMF

theorem pcfζ_strictMonoOn : StrictMonoOn pcfζ (Ioi (-1)) := by
  intro x hx y hy hxy
  have hx' : -1 < x := hx
  rcases lt_or_ge y 1 with h1 | h1
  · rw [(pcfζ_lt hx'.le (hxy.trans h1)).1, (pcfζ_lt (hx'.trans hxy).le h1).1, neg_lt_neg_iff]
    have h2 : pcfη y < pcfη x := pcfη_strictAnti ⟨hx'.le, (hxy.trans h1).le⟩ ⟨(hx'.trans hxy).le, h1.le⟩ hxy
    exact Real.rpow_lt_rpow (by have := pcfη_pos (hx'.trans hxy).le h1; positivity) (by linarith) (by norm_num)
  · rcases lt_or_ge x 1 with h2 | h2
    · refine (pcfζ_lt hx'.le h2).2.trans_le ?_
      rcases h1.eq_or_lt with rfl | h1
      · rw [pcfζ_one]
      · exact (pcfζ_gt h1).2.le
    · have h3 : 1 < y := h2.trans_lt hxy
      rcases h2.eq_or_lt with rfl | h2
      · rw [pcfζ_one]; exact (pcfζ_gt h3).2
      · rw [(pcfζ_gt h2).1, (pcfζ_gt h3).1]
        have h4 : pcfξ x < pcfξ y := pcfξ_strictMono (mem_Ici.2 h2.le) (mem_Ici.2 h3.le) hxy
        exact Real.rpow_lt_rpow (by have := pcfξ_pos h2; positivity) (by linarith) (by norm_num)

/-- **DLMF 12.11.5**: `t(ζ)`, the inverse of `ζ(t)`. -/
noncomputable def pcft : ℝ → ℝ := Function.invFunOn pcfζ (Ioi (-1))

theorem pcft_pcfζ {t : ℝ} (ht : -1 < t) : pcft (pcfζ t) = t := pcfζ_strictMonoOn.injOn.leftInvOn_invFunOn ht
theorem pcft_zero : pcft 0 = 1 := by rw [← pcfζ_one]; exact pcft_pcfζ (by norm_num)

/-! ### Smoothness at the turning point -/

theorem contDiffAt_of_holo {g : ℂ → ℂ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball 1 r)) (h : ∀ t : ℝ, |t - 1| < r → g t = (f t : ℝ)) : ContDiffAt ℝ ∞ f 1 := by
  have h1 : AnalyticAt ℂ g 1 := hg.analyticAt (Metric.ball_mem_nhds 1 hr)
  have h2 : ContDiffAt ℝ ∞ g ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact h1.contDiffAt.restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => (g t).re) 1 := Complex.reCLM.contDiff.contDiffAt.comp (1 : ℝ) (h2.comp (1 : ℝ) Complex.ofRealCLM.contDiff.contDiffAt)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hr] with t ht
  rw [h t (by simpa [Real.dist_eq] using ht), Complex.ofReal_re]

/-- The coefficient functions are `C^∞` at `t = 1`; so is `ζ(t)`. -/
theorem contDiffAt_pcf_coeff (s : ℕ) : ContDiffAt ℝ ∞ (pcfAs' s) 1 ∧ ContDiffAt ℝ ∞ (pcfBs' s) 1 ∧ ContDiffAt ℝ ∞ (pcfCs' s) 1 ∧ ContDiffAt ℝ ∞ (pcfDs' s) 1 := by
  obtain ⟨r, hr0, hr1, gA, gB, gC, gD, hg, -⟩ := exists_disk_bound
  have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hval {x : ℝ} (hx1 : x ≠ 1) (hx : |x - 1| < r) : gA s x = (pcfAfm s x : ℝ) ∧ gB s x = (pcfBfm s x : ℝ) ∧ gC s x = (pcfCfm s x : ℝ) ∧ gD s x = (pcfDfm s x : ℝ) := by
    have h3 : -1 < x := by have := (abs_lt.1 hx).1; linarith
    obtain ⟨h5, a1, a2, a3, a4⟩ := (hg s).2 x (by simp) (fun h0 => hx1 (by exact_mod_cast h0)) (by rwa [hnorm])
    obtain ⟨c1, c2, c3, c4⟩ := pcf_coeff_eq h3 hx1 s
    rw [(h5.unique (lgAiry_real h3 hx1).1).2] at a2 a3
    exact ⟨a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4⟩
  obtain ⟨h1, h2, h3, h4⟩ := (hg s).1
  exact ⟨contDiffAt_of_holo hr0 h1 fun t ht => pcfAtOne_eq hr0 h1 (fun x hx1 hx => (hval hx1 hx).1) ht, contDiffAt_of_holo hr0 h2 fun t ht => pcfAtOne_eq hr0 h2 (fun x hx1 hx => (hval hx1 hx).2.1) ht,
    contDiffAt_of_holo hr0 h3 fun t ht => pcfAtOne_eq hr0 h3 (fun x hx1 hx => (hval hx1 hx).2.2.1) ht, contDiffAt_of_holo hr0 h4 fun t ht => pcfAtOne_eq hr0 h4 (fun x hx1 hx => (hval hx1 hx).2.2.2) ht⟩

/-- `A₀ = D₀ = 1`. -/
theorem pcf_coeff_zero (t : ℝ) : pcfAs' 0 t = 1 ∧ pcfDs' 0 t = 1 := by
  have h {t : ℝ} : pcfAfm 0 t = 1 ∧ pcfDfm 0 t = 1 := by
    constructor <;> simp [pcfAfm, pcfDfm, pcfSfm, pcfα, pcfβ, dlmf_12_10_9.1, dlmf_12_10_10.1]
  rcases eq_or_ne t 1 with rfl | ht
  · have key {f : ℝ → ℝ} (hc : ContDiffAt ℝ ∞ f 1) (h1 : ∀ t, t ≠ 1 → f t = 1) : f 1 = 1 := by
      have h2 : Tendsto f (𝓝[≠] 1) (𝓝 (f 1)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm
    obtain ⟨k1, -, -, k4⟩ := contDiffAt_pcf_coeff 0
    exact ⟨key k1 fun t ht => by rw [pcfAs', pcfAtOne_ne ht]; exact h.1, key k4 fun t ht => by rw [pcfDs', pcfAtOne_ne ht]; exact h.2⟩
  · rw [pcfAs', pcfDs', pcfAtOne_ne ht, pcfAtOne_ne ht]; exact h

/-- `ζ(t)` is `C^∞` at `t = 1` with `ζ′(1) > 0`. -/
theorem contDiffAt_pcfζ : ContDiffAt ℝ ∞ pcfζ 1 ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt pcfζ d 1 := by
  obtain ⟨r, hr0, hr1, hdisk⟩ := exists_lgAiry_disk
  have hnorm (x : ℝ) : ‖(x : ℂ) - 1‖ = |x - 1| := by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hval (t : ℝ) (ht : |t - 1| < r) : pcfζc t = (pcfζ t : ℝ) := by
    rcases eq_or_ne t 1 with rfl | h1
    · rw [Complex.ofReal_one]; exact pcfζc_one.1
    · have h3 : -1 < t := by have := (abs_lt.1 ht).1; linarith
      exact ((hdisk t (by rw [hnorm]; exact ht.le) (by simp) (fun h0 => h1 (by exact_mod_cast h0))).1.unique (lgAiry_real h3 h1).1).1
  have hκ : DifferentiableOn ℂ lgκf (Metric.ball 1 r) := fun z hz => ((lgκf_facts (t := z) (by have := mem_ball_iff_norm.1 hz; linarith)).2.2.2).differentiableWithinAt
  have hζ : DifferentiableOn ℂ pcfζc (Metric.ball 1 r) := by
    have e : pcfζc = fun z => (z - 1) * lgκf z := by ext z; rw [pcfζc]
    rw [e]; exact (differentiableOn_id.sub_const 1).mul hκ
  have hs := contDiffAt_of_holo hr0 hζ hval
  refine ⟨hs, ?_⟩
  obtain ⟨k, hk, hk1, -, -⟩ := pcfζc_real (x := 1) (by simp)
  refine ⟨k, hk, ?_⟩
  have hc : HasDerivAt pcfζc (k : ℂ) ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one] at hk1 ⊢
    have h1 : DifferentiableAt ℂ lgκf 1 := hκ.differentiableAt (Metric.ball_mem_nhds 1 hr0)
    have h2 := ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul h1.hasDerivAt
    have e : pcfζc = fun z => (z - 1) * lgκf z := by ext z; rw [pcfζc]
    rw [e]; exact h2.congr_deriv (by simp [hk1])
  have h3 := hc.real_of_complex
  rw [Complex.ofReal_re] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hr0] with t ht
  rw [hval t (by simpa [Real.dist_eq] using ht), Complex.ofReal_re]

/-- `t(ζ)` is `C^∞` at `0`, and `ζ(t(ζ)) = ζ` near `0`. -/
theorem contDiffAt_pcft : ContDiffAt ℝ ∞ pcft 0 ∧ ∀ᶠ z in 𝓝 (0 : ℝ), pcfζ (pcft z) = z ∧ 0 < pcft z := by
  obtain ⟨hs, d, hd, hd'⟩ := contDiffAt_pcfζ
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hst : HasStrictDerivAt pcfζ d 1 := hs.hasStrictDerivAt hd' hinf
  set f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne') with hf'
  have hF : HasFDerivAt pcfζ (f' : ℝ →L[ℝ] ℝ) 1 := by
    have := hd'.hasFDerivAt
    convert! this using 1
  have hSF : HasStrictFDerivAt pcfζ (f' : ℝ →L[ℝ] ℝ) 1 := hs.hasStrictFDerivAt hF hinf
  set φ := hSF.localInverse pcfζ f' 1 with hφ
  have hφs : ContDiffAt ℝ ∞ φ (pcfζ 1) := hs.to_localInverse hF hinf
  rw [pcfζ_one] at hφs
  have hr : ∀ᶠ z in 𝓝 (0 : ℝ), pcfζ (φ z) = z := by have := hSF.eventually_right_inverse; rwa [pcfζ_one] at this
  have hφ1 : φ 0 = 1 := by have := hSF.localInverse_apply_image; rwa [pcfζ_one] at this
  have hpos : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < φ z := hφs.continuousAt.eventually (lt_mem_nhds (by rw [hφ1]; norm_num))
  have he : ∀ᶠ z in 𝓝 (0 : ℝ), pcft z = φ z := by
    filter_upwards [hr, hpos] with z h1 h2
    nth_rw 1 [← h1]; exact pcft_pcfζ (by linarith)
  exact ⟨hφs.congr_of_eventuallyEq he, by filter_upwards [hr, hpos, he] with z h1 h2 h3; rw [h3]; exact ⟨h1, h2⟩⟩

/-- `dt/dζ = φ²` for `ζ ≠ 0` near `0`. -/
theorem deriv_pcft : ∀ᶠ z in 𝓝 (0 : ℝ), z ≠ 0 → deriv pcft z = pcfφ (pcft z) ^ 2 := by
  obtain ⟨h1, h2⟩ := contDiffAt_pcft
  have h1' : ∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ pcft z := ((h1.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  filter_upwards [h1', h2, h2.eventually_nhds] with z k1 k2 k3 hz
  have ht : pcft z ≠ 1 := fun h => hz (by rw [← k2.1, h, pcfζ_one])
  have hφ := pcfφ_pos (by linarith [k2.2] : -1 < pcft z)
  have d := (hasDerivAt_pcfζ (by linarith [k2.2] : -1 < pcft z) ht).comp z k1.hasDerivAt
  have d2 : HasDerivAt (pcfζ ∘ pcft) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq (k3.mono fun w hw => hw.1)
  have := d.unique d2
  field_simp at this; linarith

end Azurite.DLMF
