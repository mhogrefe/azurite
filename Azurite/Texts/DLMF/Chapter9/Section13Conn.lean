/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13

@[expose] public section

/-!
# DLMF 9.13.34: `A₁ + A₂ + A₃ + B₀ = 0` for `p ∈ ℤ`

For integer `p` the integrand `t^{−p}e^{zt−t³/3}` is holomorphic off `0`. The six rays of
`𝓛₁ ∪ 𝓛₂ ∪ 𝓛₃` pair up by direction `ω ∈ {e^{2πi/3}, e^{−2πi/3}, 1}`; each pair starts at two points
`e^{iθ_a}`, `e^{iθ_b}` of the unit circle and lies, with the arc between them, in the half-plane
`ℜ(t ω̄) > ¼`, which avoids `0`. A primitive there turns the difference of the two ray integrals
into the arc integral (`pair_arc`). The three arcs make up the unit circle clockwise, so
`2πi(A₁ + A₂ + A₃) = −∮ = −2πi B₀`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem re_exp_mul_exp_neg (θ φ : ℝ) :
    (cexp (θ * I) * cexp (-(φ * I))).re = Real.cos (θ - φ) := by
  rw [← Complex.exp_add, show (θ : ℂ) * I + -(φ * I) = ((θ - φ : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re]

theorem hasDerivAt_exp_mul_I (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cexp (θ * I)) (cexp (θ * I) * I) θ := by
  have := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  simpa using this

/-- **Two parallel rays and an arc.** If the arc `θ ↦ e^{iθ}` between `θ_a` and `θ_b` stays in the
half-plane `ℜ(t e^{−iφ}) > ¼`, then for `p ∈ ℤ`
`∫_{ray e^{iθ_a}} − ∫_{ray e^{iθ_b}} = ∫_{θ_a}^{θ_b} f(e^{iθ}) ie^{iθ} dθ` (direction `e^{iφ}`). -/
theorem pair_arc (z : ℂ) (p : ℤ) {φ θa θb : ℝ} (hω3 : cexp (φ * I) ^ 3 = 1)
    (harc : ∀ θ ∈ uIcc θa θb, 1 / 4 < Real.cos (θ - φ))
    (hia : IntegrableOn (fun r : ℝ => cexp (φ * I) * reidF z p (cexp (θa * I) + r * cexp (φ * I)))
      (Ioi 0))
    (hib : IntegrableOn (fun r : ℝ => cexp (φ * I) * reidF z p (cexp (θb * I) + r * cexp (φ * I)))
      (Ioi 0)) :
    vray (reidF z p) (cexp (θa * I)) (cexp (φ * I)) - vray (reidF z p) (cexp (θb * I)) (cexp (φ * I)) =
      ∫ θ in θa..θb, reidF z p (cexp (θ * I)) * (cexp (θ * I) * I) := by
  set ω := cexp (φ * I)
  set c := cexp (-(φ * I))
  have hωc : (ω * c).re = 1 := by rw [re_exp_mul_exp_neg, sub_self, Real.cos_zero]
  have hω1 : ‖ω‖ = 1 := norm_exp_ofReal_mul_I φ
  set H := {t : ℂ | 1 / 4 < (t * c).re}
  have hlin : IsLinearMap ℝ fun t : ℂ => (t * c).re :=
    ⟨fun x y => by simp [add_mul], fun r x => by simp [mul_assoc]⟩
  have hHo : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hHconv : Convex ℝ H := convex_halfSpace_gt hlin _
  have hHc : IsConnected H := hHconv.isConnected ⟨ω, by simp only [H, mem_ofPred_eq, hωc]; norm_num⟩
  have hHs : IsSimplyConnectedDLMF H := by
    refine isSimplyConnectedDLMF_of_rays hHo fun q hq => ⟨q + ω, ?_, fun t ht hmem => hq ?_⟩
    · intro h; have : ω = 0 := by linear_combination -h
      rw [this, norm_zero] at hω1; norm_num at hω1
    · simp only [H, mem_ofPred_eq] at hmem ⊢
      have e : (q + ω + t • (q - (q + ω))) * c = q * c + ((1 - t : ℝ) : ℂ) * (ω * c) := by
        simp only [real_smul]; push_cast; ring
      rw [e, add_re, re_ofReal_mul, hωc] at hmem
      nlinarith
  have hne : ∀ t ∈ H, t ≠ 0 := fun t ht h => by
    simp only [H, mem_ofPred_eq, h, zero_mul, zero_re] at ht; norm_num at ht
  have hfd : DifferentiableOn ℂ (reidF z p) H := fun t ht =>
    (differentiableAt_reidF_intCast (hne t ht) z p).differentiableWithinAt
  have hfc : ContinuousOn (reidF z p) H := hfd.continuousOn
  obtain ⟨G, -, hG⟩ := exists_primitive_of_simplyConnected hHo hHc hHs hfd (mem_ofPred_eq ▸ (show
    ω ∈ H by simp only [H, mem_ofPred_eq, hωc]; norm_num))
  have hproj : ∀ (θ : ℝ) (r : ℝ), (( cexp (θ * I) + r * ω) * c).re = Real.cos (θ - φ) + r := by
    intro θ r
    rw [add_mul, add_re, re_exp_mul_exp_neg, mul_assoc, re_ofReal_mul, hωc, mul_one]
  have ha : cexp (θa * I) ∈ H := by
    simp only [H, mem_ofPred_eq]; rw [re_exp_mul_exp_neg]; exact harc θa left_mem_uIcc
  have hb : cexp (θb * I) ∈ H := by
    simp only [H, mem_ofPred_eq]; rw [re_exp_mul_exp_neg]; exact harc θb right_mem_uIcc
  have hray : ∀ {θ : ℝ}, θ ∈ uIcc θa θb → ∀ r : ℝ, 0 ≤ r → cexp (θ * I) + r * ω ∈ H :=
    fun hθ r hr => by
      simp only [H, mem_ofPred_eq]; rw [hproj]; linarith [harc _ hθ]
  have ta := tendsto_vray (F := G) (fun r hr => hG _ (hray left_mem_uIcc r hr))
    (hfc.comp (by fun_prop) fun r hr => hray left_mem_uIcc r hr) hia
  have tb := tendsto_vray (F := G) (fun r hr => hG _ (hray right_mem_uIcc r hr))
    (hfc.comp (by fun_prop) fun r hr => hray right_mem_uIcc r hr) hib
  obtain ⟨C, hC⟩ := reidF_bound (p : ℂ) ⌈|((p : ℂ)).re|⌉₊ (Nat.le_ceil _) (norm_nonneg z)
    zero_le_one
  have hseg : ∀ R : ℝ, 2 ≤ R → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖cexp (θa * I) + s * (cexp (θb * I) - cexp (θa * I))‖ ≤ 1 := fun R _ s hs => by
    have e : cexp (θa * I) + s * (cexp (θb * I) - cexp (θa * I)) =
        ((1 - s : ℝ) : ℂ) * cexp (θa * I) + (s : ℂ) * cexp (θb * I) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_ofReal_mul_I,
      norm_exp_ofReal_mul_I, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
    linarith
  have hd := tendsto_sub_of_seg (U := H) hG hfc (a := cexp (θa * I)) (b := cexp (θb * I)) (ω := ω)
    (R₀ := 2) (C := C) (fun R hR s hs => by
      simp only [H, mem_ofPred_eq]
      have e : (cexp (θa * I) + R * ω + s * (cexp (θb * I) - cexp (θa * I))) * c =
          ((1 - s : ℝ) : ℂ) * (cexp (θa * I) * c) + (s : ℂ) * (cexp (θb * I) * c) +
            (R : ℂ) * (ω * c) := by push_cast; ring
      rw [e, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, re_exp_mul_exp_neg,
        re_exp_mul_exp_neg, hωc]
      have h1 := harc θa left_mem_uIcc
      have h2 := harc θb right_mem_uIcc
      nlinarith [hs.1, hs.2]) fun R hR s hs => by
      have hc := hseg R hR s hs
      have hbig : 1 ≤ ‖cexp (θa * I) + s * (cexp (θb * I) - cexp (θa * I)) + R * ω‖ := by
        have := norm_sub_norm_le ((R : ℂ) * ω) (-(cexp (θa * I) + s * (cexp (θb * I) - cexp (θa * I))))
        rw [norm_neg, norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          sub_neg_eq_add] at this
        rw [add_comm]; linarith
      have := hC z _ ω R le_rfl hc hω3 hω1 (by linarith) (Or.inl hbig)
      rwa [show cexp (θa * I) + s * (cexp (θb * I) - cexp (θa * I)) + R * ω =
        cexp (θa * I) + R * ω + s * (cexp (θb * I) - cexp (θa * I)) by ring] at this
  rw [vray_sub_vray ta tb hd]
  have hderiv : ∀ θ ∈ uIcc θa θb, HasDerivAt (fun θ : ℝ => G (cexp (θ * I)))
      (reidF z p (cexp (θ * I)) * (cexp (θ * I) * I)) θ := fun θ hθ => by
    have h := hray hθ 0 le_rfl
    rw [ofReal_zero, zero_mul, add_zero] at h
    exact (hG _ h).comp θ (hasDerivAt_exp_mul_I θ)
  have hii : IntervalIntegrable (fun θ : ℝ => reidF z p (cexp (θ * I)) * (cexp (θ * I) * I))
      volume θa θb := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine hfc.comp (by fun_prop) fun θ hθ => ?_
    have h := hray hθ 0 le_rfl
    rwa [ofReal_zero, zero_mul, add_zero] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]

theorem cos_gt_quarter {α : ℝ} (h : |α| ≤ π / 3) : 1 / 4 < Real.cos α := by
  have := cos_le_cos_of_abs_le h (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at this; linarith

/-- **DLMF 9.13.34**: `A₁(z, p) + A₂(z, p) + A₃(z, p) + B₀(z, p) = 0`, `p ∈ ℤ`. -/
theorem dlmf_9_13_34 (z : ℂ) (p : ℤ) :
    reidA1 z p + reidA2 z p + reidA3 z p + reidB0 z p = 0 := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := dlmf_9_13_25 z p
  have eP := omegaP_eq_exp_real
  have eM := omegaM_eq_exp_real
  have e1 : (1 : ℂ) = cexp (((0 : ℝ) : ℂ) * I) := by simp
  have vπ : (-1 : ℂ) = cexp ((π : ℝ) * I) := by rw [exp_pi_mul_I]
  have vmπ : (-1 : ℂ) = cexp (((-π : ℝ) : ℂ) * I) := by
    rw [ofReal_neg, neg_mul, Complex.exp_neg, exp_pi_mul_I]; norm_num
  have v3 : -omegaM = cexp (((π / 3 : ℝ) : ℂ) * I) := by
    rw [show ((π / 3 : ℝ) : ℂ) * I = π * I / 3 by push_cast; ring, airyOmega_eq.1, omegaM_eq,
      zeta12_eight_eq]; ring
  have vm3 : -omegaP = cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [show ((-(π / 3) : ℝ) : ℂ) * I = -(π * I / 3) by push_cast; ring, airyOmega_eq.2, omegaP_eq,
      zeta12_ten_eq]
  have hpi := Real.pi_pos
  have P1 := pair_arc z p (φ := 2 * π / 3) (θa := π) (θb := π / 3) expP_cube
    (fun θ hθ => cos_gt_quarter (by
      rw [uIcc_of_ge (by linarith)] at hθ
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]))
    (by rw [← eP, ← vπ]; exact i1) (by rw [← eP, ← v3]; exact i6)
  have P2 := pair_arc z p (φ := -(2 * π / 3)) (θa := -(π / 3)) (θb := -π) expM_cube
    (fun θ hθ => cos_gt_quarter (by
      rw [uIcc_of_ge (by linarith)] at hθ
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]))
    (by rw [← eM, ← vm3]; exact i3) (by rw [← eM, ← vmπ]; exact i2)
  have P3 := pair_arc z p (φ := 0) (θa := π / 3) (θb := -(π / 3)) (by simp)
    (fun θ hθ => cos_gt_quarter (by
      rw [uIcc_of_ge (by linarith)] at hθ
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]))
    (by rw [← e1, ← v3]; exact i5) (by rw [← e1, ← vm3]; exact i4)
  rw [← eP, ← vπ, ← v3] at P1
  rw [← eM, ← vm3, ← vmπ] at P2
  rw [← e1, ← v3, ← vm3] at P3
  set g : ℝ → ℂ := fun θ => reidF z p (cexp (θ * I)) * (cexp (θ * I) * I) with hg
  have hgc : Continuous g := by
    have : Continuous fun θ : ℝ => reidF z p (cexp (θ * I)) :=
      continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (g := reidF z p)
        (differentiableAt_reidF_intCast (Complex.exp_ne_zero _) z p).continuousAt (by fun_prop)
    exact this.mul (by fun_prop)
  have hii : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  have hper : Function.Periodic g (2 * π) := fun θ => by
    simp only [hg]
    rw [show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, exp_two_pi_mul_I, mul_one]
  have hcirc : (∮ t in C(0, 1), reidF z p t) = ∫ θ in (-π)..π, g θ := by
    rw [circleIntegral]
    have h := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul, hg]
    ring
  have hsplit : (∫ θ in (-π)..π, g θ) =
      (∫ θ in (-π)..(-(π / 3)), g θ) + (∫ θ in (-(π / 3))..(π / 3), g θ) +
        ∫ θ in (π / 3)..π, g θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hsum : 2 * π * I * (reidA1 z p + reidA2 z p + reidA3 z p) =
      (∫ θ in π..(π / 3), g θ) + (∫ θ in (-(π / 3))..(-π), g θ) +
        ∫ θ in (π / 3)..(-(π / 3)), g θ := by
    rw [← P1, ← P2, ← P3, reidA1, reidA2, reidA3]
    field_simp
    ring
  rw [intervalIntegral.integral_symm (π / 3) π, intervalIntegral.integral_symm (-π) (-(π / 3)),
    intervalIntegral.integral_symm (-(π / 3)) (π / 3)] at hsum
  have hB : 2 * π * I * reidB0 z p = ∫ θ in (-π)..π, g θ := by
    rw [reidB0, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, hcirc]
  have : 2 * π * I * (reidA1 z p + reidA2 z p + reidA3 z p + reidB0 z p) = 0 := by
    rw [mul_add, hsum, hB, hsplit]; ring
  exact (mul_eq_zero.1 this).resolve_left h2pi

end Azurite.DLMF
