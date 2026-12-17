/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexInv
public import Azurite.Texts.DLMF.Chapter9.Section9Asym6PolyC
public import Azurite.Texts.DLMF.Chapter9.Section9Asym

@[expose] public section

/-!
# DLMF 9.9.14: `β_k = e^{πi/3} T(t_k)`

With `t_k = (3π/8)(4k − 1) + (3/4) i ln 2`, the point `ζ_k` (`β_k = airyZp ζ_k`) satisfies
`(3/2)(ζ_k + Φ(ζ_k)) = t_k`, so `v_k = 3ζ_k/2` solves `t_k = G₆(v_k) + O(|v_k|^{−11})`
(`norm_airyThetaC_G_le`). Complex inversion (`inv_asympC`) and the `2/3` power (`twothirds_asympC`)
give `β_k = e^{πi/3} v_k^{2/3} = e^{πi/3} t_k^{2/3}(1 + (5/48)t_k^{−2} − ⋯) + O(|t_k|^{2/3−12})`, with
`T` through `t^{−10}` as in 9.9.18.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `t_k = (3π/8)(4k − 1) + (3/4) i ln 2`. -/
noncomputable def airyBetaT (k : ℕ) : ℂ :=
  ((3 / 8 * π * (4 * k - 1) : ℝ) : ℂ) + ((3 / 4 * Real.log 2 : ℝ) : ℂ) * I

theorem airyBetaT_re (k : ℕ) : (airyBetaT k).re = 3 / 8 * π * (4 * k - 1) := by
  simp only [airyBetaT, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]; ring

theorem airyBetaT_eq {k : ℕ} (hk : 1 ≤ k) :
    3 / 2 * (airyBetaZeta k + nemesPhi (airyBetaZeta k)) = airyBetaT k := by
  have h := (airyBetaZeta_spec hk).2
  rw [airyThetaC, airyTau] at h
  rw [airyBetaT]
  push_cast at h ⊢
  linear_combination (3 / 2 : ℂ) * h

theorem airyBeta_eq (k : ℕ) :
    airyBeta k = cexp (π * I / 3) * (3 / 2 * airyBetaZeta k) ^ (2 / 3 : ℂ) := by
  rw [airyBeta, airyZp, airyY, mul_comm]
  congr 2; push_cast; ring

/-- **DLMF 9.9.14**: `β_k = e^{πi/3} T(t_k)`, `t_k = (3π/8)(4k − 1) + (3/4) i ln 2`, with
`T(t) = t^{2/3}(1 + (5/48)t^{−2} − (5/36)t^{−4} + (77125/82944)t^{−6} − (108056875/6967296)t^{−8}
+ (162375596875/334430208)t^{−10} + O(t^{−12}))` (9.9.18). -/
theorem dlmf_9_9_14 : ∃ C, ∀ᶠ k : ℕ in atTop,
    ‖airyBeta k - cexp (π * I / 3) * (airyBetaT k ^ (2 / 3 : ℂ) *
      zeroT6C (1 / airyBetaT k ^ 2))‖ ≤ C * ‖airyBetaT k‖ ^ (2 / 3 : ℝ) / ‖airyBetaT k‖ ^ 12 := by
  have hp : Continuous zeroPTheta6C := by unfold zeroPTheta6C; fun_prop
  have hR : Continuous zeroRTheta6C := by unfold zeroRTheta6C; fun_prop
  have hR2 : Continuous zeroR2Theta6C := by unfold zeroR2Theta6C; fun_prop
  have hT : Continuous zeroT6C := by unfold zeroT6C; fun_prop
  obtain ⟨C₁, R₁, hinv⟩ := inv_asympC (K := 3 * nemesMoment 5 * (3 / 2) ^ 11 / π) hp
    (by simp [zeroPTheta6C]) hR zeroPTheta6C_id
  obtain ⟨C₂, R₂, h23⟩ := twothirds_asympC hp (by simp [zeroPTheta6C]) hT (by simp [zeroT6C]) hR2
    zeroT6C_id C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [(tendsto_zero_t 1).eventually_ge_atTop (max R₁ R₂), eventually_ge_atTop 1]
    with k hk hk1
  have hp' := Real.pi_pos
  have hs := airyBetaZeta_mem_sector hk1
  have hG := norm_airyThetaC_G_le hs
  rw [airyBetaT_eq hk1] at hG
  set t := airyBetaT k
  set ζ := airyBetaZeta k
  set v := 3 / 2 * ζ with hv
  have hre : (3 / 8 * π * (4 * k - 1)) ≤ ‖t‖ := by
    rw [← airyBetaT_re]; exact re_le_norm t
  have htR₁ : R₁ ≤ ‖t‖ := (le_max_left _ _).trans (hk.trans hre)
  have htR₂ : R₂ ≤ ‖t‖ := (le_max_right _ _).trans (hk.trans hre)
  have htre : 0 < t.re := by
    rw [airyBetaT_re]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hζ2 : 2 ≤ ‖ζ‖ := two_le_norm_of_re (airyBetaZeta_spec hk1).1.1
  have hvn : ‖v‖ = 3 / 2 * ‖ζ‖ := by rw [hv, norm_mul]; norm_num
  have hv1 : 1 ≤ ‖v‖ := by rw [hvn]; linarith
  have hG' : ‖t - phaseG6C (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
      (-(1683480621875 / 2415919104)) v‖ ≤ 3 * nemesMoment 5 * (3 / 2) ^ 11 / π / ‖v‖ ^ 11 := by
    refine hG.trans_eq ?_
    rw [hvn]
    have : 0 < ‖ζ‖ := by linarith
    field_simp
  have h1 := hinv t v htR₁ hv1 hG'
  have h2 := h23 t v htR₂ htre h1
  rw [airyBeta_eq, ← mul_sub, norm_mul, norm_exp, show (π * I / 3).re = 0 by simp, Real.exp_zero,
    one_mul]
  exact h2

end Azurite.DLMF
