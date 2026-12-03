/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Master
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

/-!
# The number of zeros of the theta function on the Fermat curve

`docs/schneider_beta_plan.md`, F5.  For a good parameter `e`, `mθ T e g φ = θ(U g φ − e)`.

* `isForm_dU`: the differentials of the first kind form a form (`IsForm`).
* `integral_dU`: `∫_0^∞ dU g (π/2 + iy) dy = −i·Dv g`.
* `Good.finite_zeros`: `mθ T e g` has finitely many zeros in the open strip, of finite order.
* **`Good.count`**: the number of zeros on all sheets, with multiplicity, is `|Idx N|` — the
  genus.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem residue_congr {f f' : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : EqOn f f' (sphere z₀ (R / 2))) : residue f z₀ R = residue f' z₀ R := by
  unfold residue laurentCoeff
  congr 1
  refine circleIntegral.integral_congr (by linarith) fun z hz => ?_
  simp only [h hz]

theorem exists_radii (S : Finset ℂ) (hS : ∀ s ∈ S, s ∈ oS) :
    ∃ R : ℂ → ℝ, ∀ s ∈ S, 0 < R s ∧ ball s (R s) ⊆ oS ∧ ∀ t ∈ S, t ≠ s → R s ≤ dist t s := by
  have h : ∀ s ∈ S, ∃ r > 0, ball s r ⊆ oS \ (↑S \ {s}) := by
    intro s hs
    have ho : IsOpen (oS \ ((↑S : Set ℂ) \ {s})) :=
      isOpen_oS.sdiff (S.finite_toSet.sdiff).isClosed
    exact Metric.isOpen_iff.mp ho s ⟨hS s hs, fun h => h.2 rfl⟩
  choose! R hR0 hRb using h
  refine ⟨R, fun s hs => ⟨hR0 s hs, fun z hz => (hRb s hs hz).1, fun t ht hne => ?_⟩⟩
  by_contra hlt
  push Not at hlt
  exact (hRb s hs (mem_ball.mpr hlt)).2 ⟨ht, hne⟩

theorem mem_Sdom_of_mem_oS {φ : ℂ} (hφ : φ ∈ oS) : φ ∈ Sdom :=
  ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos], Or.inr hφ⟩

theorem mem_Sdom_of_mem_cS {φ : ℂ} (hφ : φ ∈ cS) (h0 : φ ≠ 0) (h1 : φ ≠ (π / 2 : ℂ)) :
    φ ∈ Sdom := by
  have hπ := Real.pi_pos
  refine ⟨by linarith [hφ.1], by linarith [hφ.2], ?_⟩
  by_cases him : φ.im = 0
  · right
    have hφr : φ = (φ.re : ℂ) := Complex.ext rfl (by simpa using him)
    constructor
    · refine lt_of_le_of_ne hφ.1 fun h => h0 ?_
      rw [hφr, ← h]
      simp
    · refine lt_of_le_of_ne hφ.2 fun h => h1 ?_
      rw [hφr, h]
      push_cast
      ring
  · exact Or.inl him

theorem mF_anti {κ δ δ' : ℝ} (h : δ ≤ δ') (y : ℝ) : mF κ δ' y ≤ mF κ δ y := by
  unfold mF
  split_ifs
  · exact le_rfl
  · have : δ * |y| ≤ δ' * |y| := mul_le_mul_of_nonneg_right h (abs_nonneg y)
    have := Real.exp_le_exp.mpr (neg_le_neg this)
    linarith

/-- The norm of the differentials on the closed strip. -/
theorem norm_dU_le (g : Grp N) {φ : ℂ} (hφ : φ ∈ cS) (hy : φ.im ≠ 0) :
    ‖dU g φ‖ ≤ mF (κN N) (2 / N) φ.im := by
  rw [pi_norm_le_iff_of_nonneg (mF_nonneg _ _ _)]
  intro k
  have h := norm_sF_le_mF κN_nonneg κN_lt_one.le (neg_κN_le_eα k) (neg_κN_le_eβ k)
    (eα_le_one k) (eβ_le_one k) (eα_add_eβ_neg k).le hφ hy
  have h2 := mF_anti (κ := κN N) (δ := 2 / (N : ℝ)) (δ' := -(eα k + eβ k))
    (by linarith [eα_add_eβ_le k]) φ.im
  simp only [dU]
  rw [norm_mul, norm_chi, one_mul]
  exact h.trans h2

/-- **The differentials of the first kind form a form.** -/
theorem isForm_dU : IsForm (N := N) (fun g => dU g) (fun _ => ∅) (mF (κN N) (2 / N)) (π / 8) where
  diff g := by
    intro φ hφ
    exact (hasDerivAt_pi.mpr fun k => ((differentiableOn_sF (eα k) (eβ k)).differentiableAt
      (isOpen_Sdom.mem_nhds (mem_Sdom_of_mem_oS hφ.1))).hasDerivAt.const_mul
        (chi k g)).differentiableAt.differentiableWithinAt
  cont g := by
    intro φ hφ
    have hS : φ ∈ Sdom := mem_Sdom_of_mem_cS hφ.1 (fun h => hφ.2 (Or.inl (Or.inl h)))
      (fun h => hφ.2 (Or.inl (Or.inr h)))
    exact (hasDerivAt_pi.mpr fun k => ((differentiableOn_sF (eα k) (eβ k)).differentiableAt
      (isOpen_Sdom.mem_nhds hS)).hasDerivAt.const_mul
        (chi k g)).continuousAt.continuousWithinAt
  hm := integrable_mF κN_lt_one (by
    have := natCast_pos' (N := N)
    positivity)
  hε := by
    have := Real.pi_pos
    positivity
  bound g t ht _ y hy := by
    have := norm_dU_le g (vl_mem_cS ht y) (by rwa [vl_im])
    rwa [vl_im] at this
  decay δ hδ := by
    have hN : 0 < 2 / (N : ℝ) := by
      have := natCast_pos' (N := N)
      positivity
    have h1 : Tendsto (fun Y : ℝ => 32 * Real.exp (-(2 / (N : ℝ) * Y))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hN))).const_mul 32
      simpa using this
    obtain ⟨Y, hY⟩ := ((h1.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 1)).exists
    refine ⟨Y, fun g t ht y hy => ?_⟩
    have h2 := norm_dU_le g (vl_mem_cS ht y) (by
      rw [vl_im]
      intro h0
      rw [h0, abs_zero] at hy
      linarith [hY.2])
    rw [vl_im] at h2
    refine h2.trans ?_
    unfold mF
    simp only [show ¬|y| ≤ 1 from by push Not; linarith [hY.2], ↓reduceIte]
    have h3 : Real.exp (-(2 / (N : ℝ) * |y|)) ≤ Real.exp (-(2 / (N : ℝ) * Y)) := by
      rw [Real.exp_le_exp]
      nlinarith
    linarith [hY.1]
  left g y hy := dU_left g hy
  right g y hy := dU_right g hy

/-- The integrals of the first kind tend to `Lp g` at the upper end. -/
theorem tendsto_U_Lp (g : Grp N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) :
    Tendsto (fun y : ℝ => U g (vl t y)) atTop (𝓝 (Lp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hN : 0 < 2 / (N : ℝ) := by
    have := natCast_pos' (N := N)
    positivity
  have h1 : Tendsto (fun y : ℝ => Kend N * Real.exp (-(2 / (N : ℝ)) * y)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hN))).const_mul (Kend N)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  exact norm_U_sub_Lp_le g ht hy

/-- **The increment of the integrals along the right boundary line.** -/
theorem integral_dU (g : Grp N) :
    ∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y) = (-I) • (PD N).Dv g := by
  have hπ := Real.pi_pos
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hvc : Continuous fun y : ℝ => vl (π / 2) y := by
    unfold vl
    fun_prop
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ => U g (vl (π / 2) y))
      (I • dU g (vl (π / 2) y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => vl (π / 2) y) I y := by
      unfold vl
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add
        ((π / 2 : ℝ) : ℂ)
    have := HasDerivAt.scomp y (hasDerivAt_U g (vl_mem_Sdom hmem (ne_of_gt hy))) h1
    simpa [Function.comp_def] using this
  have hcont : ContinuousWithinAt (fun y : ℝ => U g (vl (π / 2) y)) (Ici 0) 0 :=
    ((continuousOn_U g).comp hvc.continuousOn fun y _ => vl_mem_cS hmem y).continuousWithinAt
      (mem_Ici.mpr le_rfl)
  have hint : IntegrableOn (fun y : ℝ => dU g (vl (π / 2) y)) (Ioi 0) := by
    have h1 : ContinuousOn (fun y : ℝ => dU g (vl (π / 2) y)) (Ioi 0) :=
      (isForm_dU.cont g).comp hvc.continuousOn fun y hy => by
        refine ⟨vl_mem_cS hmem y, ?_⟩
        simp only [Finset.coe_empty, union_empty, mem_insert_iff, mem_singleton_iff]
        rintro (h | h)
        · have := congrArg Complex.im h
          simp only [vl_im, Complex.zero_im] at this
          exact (ne_of_gt hy) this
        · have h' := congrArg Complex.im h
          simp only [vl_im] at h'
          have : ((π / 2 : ℂ)).im = 0 := by
            rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
          exact (ne_of_gt hy) (h'.trans this)
    refine (isForm_dU (N := N)).hm.integrableOn.mono'
      (h1.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    exact isForm_dU.bound g _ hmem (Or.inr (by linarith)) y (ne_of_gt hy)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (hint.smul I) (tendsto_U_Lp g hmem)
  rw [Lp_sub] at key
  have h2 : ∫ y in Ioi (0 : ℝ), I • dU g (vl (π / 2) y)
      = I • ∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y) := integral_smul _ _
  rw [h2] at key
  rw [← key, smul_smul]
  simp

namespace FermatTheta

variable (T : FermatTheta N)

/-- The theta function on the sheet `g`. -/
noncomputable def mθ (e : Idx N → ℂ) (g : Grp N) (φ : ℂ) : ℂ := T.θ (U g φ - e)

theorem hasDerivAt_mθ (e : Idx N → ℂ) (g : Grp N) {φ : ℂ} (hφ : φ ∈ Sdom) :
    HasDerivAt (T.mθ e g) (fderiv ℂ T.θ (U g φ - e) (dU g φ)) φ :=
  (T.differentiable _).hasFDerivAt.comp_hasDerivAt φ ((hasDerivAt_U g hφ).sub_const e)

theorem differentiableOn_mθ (e : Idx N → ℂ) (g : Grp N) : DifferentiableOn ℂ (T.mθ e g) oS :=
  fun _ hφ => (T.hasDerivAt_mθ e g (mem_Sdom_of_mem_oS hφ)).differentiableAt.differentiableWithinAt

theorem Aint_dU (e : Idx N → ℂ) (g : Grp N) {φ : ℂ} (hφ : φ ∈ Sdom) :
    T.Aint e (fun g => dU g) g φ = 1 * (deriv (T.mθ e g) φ / T.mθ e g φ) := by
  rw [(T.hasDerivAt_mθ e g hφ).deriv, Aint, ld, mθ]
  simp only [smul_apply, smul_eq_mul]
  ring

variable {T}

theorem convex_oS : Convex ℝ oS :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (π / 2))

/-- **A good parameter has finitely many zeros, of finite order.** -/
theorem Good.finite_zeros {e : Idx N → ℂ} (he : T.Good e) (g : Grp N) :
    {φ | φ ∈ oS ∧ T.mθ e g φ = 0}.Finite ∧
      ∀ s ∈ oS, analyticOrderAt (T.mθ e g) s ≠ ⊤ := by
  have hπ := Real.pi_pos
  obtain ⟨ε₀, Y₀, c, r, hε₀, hY₀, hc, hr, hmargin⟩ := he.margin
  have hmarg : ∀ φ ∈ cS, (φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) → T.mθ e g φ ≠ 0 :=
    fun φ hφ hz h0 => by
      have := hmargin e (by rw [dist_self]; exact hr) g φ hφ hz
      rw [show T.θ (U g φ - e) = T.mθ e g φ from rfl, h0, norm_zero] at this
      linarith
  have han : AnalyticOnNhd ℂ (T.mθ e g) oS := (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS
  have hpre : IsPreconnected oS := convex_oS.isPreconnected
  -- a point where the function does not vanish
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ oS, T.mθ e g p ≠ 0 := by
    have h1 : 0 < min ε₀ (π / 4) := lt_min hε₀ (by positivity)
    refine ⟨vl (min ε₀ (π / 4)) 0, ⟨by rw [vl_re]; exact h1, by
      rw [vl_re]
      linarith [min_le_right ε₀ (π / 4)]⟩, hmarg _ (vl_mem_cS ⟨h1.le, by
        linarith [min_le_right ε₀ (π / 4)]⟩ 0) (Or.inl (by rw [vl_re]; exact min_le_left _ _))⟩
  have hkey : ∀ x ∈ oS, ¬ ∃ᶠ z in 𝓝[≠] x, T.mθ e g z = 0 := fun x hx hfreq =>
    hp0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre hx hfreq hp)
  constructor
  · -- the zeros lie in a compact rectangle
    have hK : IsCompact (Icc ε₀ (π / 2 - ε₀) ×ℂ Icc (-Y₀) Y₀) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hsub : {φ | φ ∈ oS ∧ T.mθ e g φ = 0} ⊆ Icc ε₀ (π / 2 - ε₀) ×ℂ Icc (-Y₀) Y₀ := by
      rintro φ ⟨hφ, h0⟩
      have h1 : ¬(φ.re ≤ ε₀ ∨ π / 2 - ε₀ ≤ φ.re ∨ Y₀ ≤ |φ.im|) :=
        fun hz => hmarg φ (oS_subset_cS hφ) hz h0
      push Not at h1
      exact ⟨⟨h1.1.le, h1.2.1.le⟩, abs_le.mp h1.2.2.le⟩
    by_contra hinf
    obtain ⟨x, hxK, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
    have hxo : x ∈ oS := ⟨lt_of_lt_of_le hε₀ hxK.1.1, by linarith [hxK.1.2]⟩
    refine hkey x hxo ?_
    rw [accPt_iff_frequently] at hacc
    rw [frequently_nhdsWithin_iff]
    exact hacc.mono fun y hy => ⟨hy.2.2, hy.1⟩
  · intro s hs htop
    rw [analyticOrderAt_eq_top] at htop
    exact hkey s hs (eventually_nhdsWithin_of_eventually_nhds htop).frequently

/-- **The number of zeros of `θ(U − e)` on the Fermat curve is the genus.** -/
theorem Good.count {e : Idx N → ℂ} (he : T.Good e) :
    ∑ g : Grp N, ∑ s ∈ (he.finite_zeros g).1.toFinset,
      (analyticOrderAt (T.mθ e g) s).toNat = Fintype.card (Idx N) := by
  obtain ⟨S, hSdef⟩ : ∃ S : Grp N → Finset ℂ, S = fun g => (he.finite_zeros g).1.toFinset :=
    ⟨_, rfl⟩
  have hSmem : ∀ g s, s ∈ S g ↔ s ∈ oS ∧ T.mθ e g s = 0 := fun g s => by
    rw [hSdef]
    exact Set.Finite.mem_toFinset _
  have hS : ∀ g, ∀ s ∈ S g, s ∈ oS := fun g s hs => ((hSmem g s).mp hs).1
  have hrad : ∀ g, ∃ R : ℂ → ℝ, ∀ s ∈ S g, 0 < R s ∧ ball s (R s) ⊆ oS ∧
      ∀ t ∈ S g, t ≠ s → R s ≤ dist t s := fun g => exists_radii (S g) (hS g)
  choose R hR using hrad
  have hmaster := T.master (σ := fun g => dU g) he isForm_dU S hS (fun g => Finset.empty_subset _)
    (fun g φ hφ h0 => (hSmem g φ).mpr ⟨hφ, h0⟩) R hR
  -- the residues are the orders
  have hres : ∀ g, ∀ s ∈ S g, residue (T.Aint e (fun g => dU g) g) s (R g s)
      = ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) := by
    intro g s hs
    obtain ⟨hR0, hRb, hRd⟩ := hR g s hs
    have hso := hS g s hs
    have hsph : sphere s (R g s / 2) ⊆ oS := fun z hz =>
      hRb (by rw [mem_ball, mem_sphere.mp hz]; linarith)
    rw [residue_congr hR0.le (f' := fun z => 1 * (deriv (T.mθ e g) z / T.mθ e g z))
      fun z hz => T.Aint_dU e g (mem_Sdom_of_mem_oS (hsph hz))]
    have han : AnalyticAt ℂ (T.mθ e g) s :=
      (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS s hso
    obtain ⟨h, hh, hh0, hfac⟩ := exists_factor_of_analyticOrderAt han
      ((he.finite_zeros g).2 s hso)
    have hann : annulus s 0 (R g s) ⊆ oS := fun z hz =>
      hRb (by rw [mem_ball, dist_eq_norm]; exact hz.2)
    have := residue_mul_logDeriv hR0 ((T.differentiableOn_mθ e g).mono hann)
      (fun z hz h0 => by
        have hzS : z ∈ S g := (hSmem g z).mpr ⟨hann hz, h0⟩
        have hne : z ≠ s := by
          rintro rfl
          have := hz.1
          simp at this
        have := hRd z hzS hne
        rw [dist_eq_norm] at this
        linarith [hz.2])
      (differentiable_const (1 : ℂ)) hh hh0 hfac
    rw [this]
    simp
  have hsum : ∑ g : Grp N, ∑ s ∈ S g, residue (T.Aint e (fun g => dU g) g) s (R g s)
      = ((∑ g : Grp N, ∑ s ∈ S g, (analyticOrderAt (T.mθ e g) s).toNat : ℕ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s hs => hres g s hs
  rw [hsum] at hmaster
  have hrhs : I * ∑ g : Grp N, T.ell ((PD N).cj g) (∫ y in Ioi (0 : ℝ), dU g (vl (π / 2) y))
      = (Fintype.card (Idx N) : ℂ) := by
    simp only [integral_dU, map_smul, smul_eq_mul]
    rw [← Finset.mul_sum, T.sum_ell_cj_Dv]
    ring_nf
    rw [I_sq]
    ring
  rw [hrhs] at hmaster
  rw [hSdef] at hmaster
  exact_mod_cast hmaster

end FermatTheta

end Azurite.Fermat
