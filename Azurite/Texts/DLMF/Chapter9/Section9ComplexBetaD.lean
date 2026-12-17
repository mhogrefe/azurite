/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9ComplexBeta

@[expose] public section

/-!
# DLMF 9.9.15: `Bi′(β_k)`

Differentiating `e^{2iΘ(ζ)} = e^{πi/3} Ai(z₋)/Ai(z₊)` and using the Wronskian 9.2.8 gives
`Θ′(ζ) Ai(z₋) Ai(z₊) = Y′(ζ)/(4π)` with `Y = (3ζ/2)^{2/3}`, `Y′ = (3ζ/2)^{−1/3}`. At a zero of `Bi`,
`Ai(z₋) = e^{−πi/3}Ai(z₊)/2` and `Bi′ = 1/(πAi)` (9.2.7), so `Bi′(β)² = 2e^{−πi/3} Θ′(ζ)/(π Y′(ζ))`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-- `Y′(ζ) = (2/3)(3ζ/2)^{−1/3}(3/2)`. -/
noncomputable def airyYD (ζ : ℂ) : ℂ := 2 / 3 * (3 / 2 * ζ) ^ ((2 / 3 : ℂ) - 1) * (3 / 2)

theorem three_halves_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ slitPlane) : 3 / 2 * ζ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hζ ⊢
  rcases hζ with h | h
  · left; simp; linarith
  · right; simpa using h

theorem hasDerivAt_airyY {ζ : ℂ} (hζ : ζ ∈ slitPlane) : HasDerivAt airyY (airyYD ζ) ζ := by
  have h := ((hasDerivAt_id ζ).const_mul (3 / 2 : ℂ)).cpow_const (c := (2 / 3 : ℂ))
    (three_halves_mem_slitPlane hζ)
  simp only [id, mul_one] at h
  exact h

theorem hasDerivAt_airyZp {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    HasDerivAt airyZp (airyYD ζ * cexp ((π / 3 : ℝ) * I)) ζ :=
  (hasDerivAt_airyY hζ).mul_const _

theorem hasDerivAt_airyZm {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    HasDerivAt airyZm (airyYD ζ * cexp ((-(π / 3) : ℝ) * I)) ζ :=
  (hasDerivAt_airyY hζ).mul_const _

theorem openRHP_mem_slitPlane {ζ : ℂ} (h : ζ ∈ openRHP) : ζ ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl h)

theorem differentiableAt_airyThetaC {ζ : ℂ} (h : ζ ∈ openRHP) : DifferentiableAt ℂ airyThetaC ζ := by
  have := (differentiableOn_nemesPhi ζ h).differentiableAt (isOpen_openRHP.mem_nhds h)
  unfold airyThetaC
  fun_prop

/-- **`Θ′ Ai(z₋) Ai(z₊) = Y′/(4π)`** on the open right half-plane. -/
theorem deriv_airyThetaC_mul {ζ : ℂ} (h : ζ ∈ openRHP) :
    deriv airyThetaC ζ * (airyAi (airyZm ζ) * airyAi (airyZp ζ)) = airyYD ζ / (4 * π) := by
  have hs := openRHP_mem_slitPlane h
  have hc : ζ ∈ closedRHP := le_of_lt (show (0:ℝ) < ζ.re from h)
  have hp := airyAi_airyZp_ne (Or.inl hc)
  have hm := airyAi_airyZm_ne (Or.inl hc)
  -- `g = e^{πi/3} A₋/A₊`
  have hAm := (hasDerivAt_airyAi (airyZm ζ)).comp ζ (hasDerivAt_airyZm hs)
  have hAp := (hasDerivAt_airyAi (airyZp ζ)).comp ζ (hasDerivAt_airyZp hs)
  have hg := (hAm.div hAp hp).const_mul (cexp (π * I / 3))
  -- `f = e^{2iΘ}`
  have hT := (differentiableAt_airyThetaC h).hasDerivAt
  have hf := ((hT.const_mul (2 * I)).cexp)
  have heq : (fun ζ => cexp (2 * I * airyThetaC ζ)) =ᶠ[𝓝 ζ]
      (fun ζ => cexp (π * I / 3) * ((airyAi ∘ airyZm) ζ / (airyAi ∘ airyZp) ζ)) := by
    filter_upwards [isOpen_openRHP.mem_nhds h] with z hz
    rw [cexp_two_I_airyThetaC (le_of_lt (show (0:ℝ) < z.re from hz))]; simp only [Function.comp]; ring
  have huniq := hf.unique (hg.congr_of_eventuallyEq heq)
  -- the Wronskian at `z₊`
  have hW := dlmf_9_2_8_upper (airyZp ζ)
  rw [airyZp_mul_rot] at hW
  rw [cexp_two_I_airyThetaC hc] at huniq
  simp only [Function.comp] at huniq
  obtain ⟨e1, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  have ecp : cexp ((π / 3 : ℝ) * I) = zeta12 ^ 2 := by
    rw [← e2]; congr 1; push_cast; ring
  have ecm : cexp ((-(π / 3) : ℝ) * I) = zeta12 ^ 10 := by
    rw [← e10]; congr 1; push_cast; ring
  rw [ecp, ecm] at huniq
  rw [e8, e1] at hW
  rw [e2] at huniq
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hz := zeta12_ne_zero
  set D := deriv airyThetaC ζ
  set A := airyAi (airyZm ζ)
  set B := airyAi (airyZp ζ)
  set A' := airyAiD (airyZm ζ)
  set B' := airyAiD (airyZp ζ)
  set Y := airyYD ζ
  field_simp at huniq hW
  rw [eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hπ)]
  have hI := I_eq_zeta12_pow
  linear_combination (-I) * (2 * π * huniq + zeta12 ^ 2 * Y * hW) + (I * Y) * hI +
    (D * (A * B) * (4 * π) - Y) * I_sq

theorem cexp_two_I_airyTau (k : ℤ) : cexp (2 * I * airyTau k) = 1 / 2 := by
  have e : 2 * I * airyTau k = -(Real.log 2 : ℂ) + k * (2 * π * I) := by
    rw [airyTau]; push_cast; linear_combination (Real.log 2 : ℂ) * I_sq
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
    ← ofReal_exp, Real.exp_log (by norm_num)]
  push_cast; ring

theorem airyYD_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : airyYD ζ ≠ 0 := by
  unfold airyYD
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (by norm_num)
  rw [Ne, cpow_eq_zero_iff]; exact fun h => three_halves_mul_ne_zero hζ h.1

theorem airyBetaZeta_mem_openRHP {k : ℕ} (hk : 1 ≤ k) : airyBetaZeta k ∈ openRHP :=
  nemesSector_re_pos (airyBetaZeta_mem_sector hk)

/-- **`Bi′(β_k)² = 2e^{−πi/3} Θ′(ζ_k)/(π Y′(ζ_k))`**. -/
theorem airyBiD_airyBeta_sq {k : ℕ} (hk : 1 ≤ k) :
    airyBiD (airyBeta k) ^ 2 = 2 * cexp (-(π * I / 3)) * deriv airyThetaC (airyBetaZeta k) /
      (π * airyYD (airyBetaZeta k)) := by
  set ζ := airyBetaZeta k
  have ho := airyBetaZeta_mem_openRHP hk
  have hc : ζ ∈ closedRHP := le_of_lt (show (0 : ℝ) < ζ.re from ho)
  have hD := deriv_airyThetaC_mul ho
  have hE := cexp_two_I_airyThetaC hc
  rw [(airyBetaZeta_spec hk).2, cexp_two_I_airyTau] at hE
  have hW := dlmf_9_2_7 (airyBeta k)
  rw [airyBi_airyBeta hk, mul_zero, sub_zero] at hW
  have hp := airyAi_airyZp_ne (Or.inl hc)
  have hY := airyYD_ne_zero (airyBetaZeta_mem_sector hk).2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨e1, e2, e4, e8, e10, e11⟩ := cexp_eq_zeta12_pow
  rw [e2] at hE
  rw [e10]
  have h12 := zeta12_pow_twelve
  have hz := zeta12_ne_zero
  rw [airyBeta] at hW ⊢
  set D := deriv airyThetaC ζ
  set A := airyAi (airyZm ζ)
  set B := airyAi (airyZp ζ)
  set Y := airyYD ζ
  set F := airyBiD (airyZp ζ)
  -- `A = ζ¹⁰ B/2`
  have hA : A = zeta12 ^ 10 * B / 2 := by
    field_simp at hE
    linear_combination (-(zeta12 ^ 10 / 2)) * hE - A * h12
  rw [hA] at hD
  field_simp at hD hW ⊢
  linear_combination (-(F ^ 2 * π / 2)) * hD + (2 * zeta12 ^ 10 * D * (B * π * F + 1)) * hW

/-! ### `Θ′ = G₆′(3ζ/2) + O(|ζ|^{−12})` -/

/-- `G₆` with the coefficients of 9.8.22. -/
noncomputable def phaseGT (w : ℂ) : ℂ :=
  phaseG6C (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
    (-(1683480621875 / 2415919104)) w

/-- `G₆′(w) = 1 − a₁/w² − 3a₃/w⁴ − 5a₅/w⁶ − 7a₇/w⁸ − 9a₉/w¹⁰`. -/
noncomputable def phaseG6CD (a₁ a₃ a₅ a₇ a₉ w : ℂ) : ℂ :=
  1 - a₁ / w ^ 2 - 3 * a₃ / w ^ 4 - 5 * a₅ / w ^ 6 - 7 * a₇ / w ^ 8 - 9 * a₉ / w ^ 10

theorem hasDerivAt_const_div_pow (c : ℂ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun w : ℂ => c / w ^ n) (-(n * c) / w ^ (n + 1)) w := by
  have h := ((hasDerivAt_pow n w).inv (pow_ne_zero n hw)).const_mul c
  convert h using 1
  · ext x; simp [div_eq_mul_inv]
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [show w ^ (n + 1) = w ^ (n - 1) * w ^ 2 by rw [← pow_add]; congr 1; omega]
      have : w ^ n = w ^ (n - 1) * w := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp

theorem hasDerivAt_phaseG6C (a₁ a₃ a₅ a₇ a₉ : ℂ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (phaseG6C a₁ a₃ a₅ a₇ a₉) (phaseG6CD a₁ a₃ a₅ a₇ a₉ w) w := by
  have h1 := hasDerivAt_const_div_pow a₁ 1 hw
  have h3 := hasDerivAt_const_div_pow a₃ 3 hw
  have h5 := hasDerivAt_const_div_pow a₅ 5 hw
  have h7 := hasDerivAt_const_div_pow a₇ 7 hw
  have h9 := hasDerivAt_const_div_pow a₉ 9 hw
  have h := (((((hasDerivAt_id w).add h1).add h3).add h5).add h7).add h9
  convert h using 1
  · funext x; simp only [Pi.add_apply, id, pow_one, phaseG6C]
  · unfold phaseG6CD; push_cast; ring

/-- The remainder `R(ζ) = Θ(ζ) − π/4 − (2/3)G₆(3ζ/2)`. -/
noncomputable def airyThetaRem (ζ : ℂ) : ℂ := airyThetaC ζ - π / 4 - 2 / 3 * phaseGT (3 / 2 * ζ)

theorem norm_airyThetaRem_le {ζ : ℂ} (h : ζ ∈ nemesSector) :
    ‖airyThetaRem ζ‖ ≤ 2 * nemesMoment 5 / (π * ‖ζ‖ ^ 11) := by
  have hb := norm_airyThetaC_G_le h
  have e : airyThetaRem ζ = 2 / 3 * (3 / 2 * (ζ + nemesPhi ζ) - phaseGT (3 / 2 * ζ)) := by
    unfold airyThetaRem airyThetaC; ring
  rw [e, norm_mul, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
  unfold phaseGT
  calc 2 / 3 * ‖3 / 2 * (ζ + nemesPhi ζ) - _‖ ≤ 2 / 3 * (3 * nemesMoment 5 / (π * ‖ζ‖ ^ 11)) := by
        gcongr
    _ = _ := by ring

theorem hasDerivAt_phaseGT_comp {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun ζ => 2 / 3 * phaseGT (3 / 2 * ζ))
      (phaseG6CD (-(5 / 32)) (1105 / 6144) (-(82825 / 65536)) (1282031525 / 58720256)
        (-(1683480621875 / 2415919104)) (3 / 2 * ζ)) ζ := by
  have h := ((hasDerivAt_phaseG6C (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
    (1282031525 / 58720256) (-(1683480621875 / 2415919104)) (three_halves_mul_ne_zero hζ)).comp ζ
    ((hasDerivAt_id ζ).const_mul (3 / 2 : ℂ))).const_mul (2 / 3 : ℂ)
  exact h.congr_deriv (by ring)

/-- A disc of radius `|ζ|/4` around a point of the rectangle with `ℜζ ≥ 3` stays in the sector. -/
theorem closedBall_sub_sector {ζ : ℂ} (hre : 3 ≤ ζ.re) (him0 : 0 ≤ ζ.im) (him1 : ζ.im ≤ 1) :
    closedBall ζ (‖ζ‖ / 4) ⊆ nemesSector ∩ openRHP ∧
      ∀ z ∈ closedBall ζ (‖ζ‖ / 4), 3 / 4 * ‖ζ‖ ≤ ‖z‖ := by
  have hn : ‖ζ‖ ≤ ζ.re + 1 := by
    refine (norm_le_abs_re_add_abs_im ζ).trans ?_
    rw [abs_of_nonneg (by linarith), abs_of_nonneg him0]; linarith
  have hn0 : 0 ≤ ‖ζ‖ := norm_nonneg _
  have key : ∀ z ∈ closedBall ζ (‖ζ‖ / 4), ζ.re - ‖ζ‖ / 4 ≤ z.re ∧ |z.im| ≤ 1 + ‖ζ‖ / 4 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := abs_le.1 ((abs_re_le_norm (z - ζ)).trans hz)
    have h2 := abs_le.1 ((abs_im_le_norm (z - ζ)).trans hz)
    rw [sub_re] at h1; rw [sub_im] at h2
    refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := key z hz
    have hzre : 0 < z.re := by linarith
    refine ⟨⟨by linarith, fun h0 => by rw [h0, zero_re] at hzre; exact lt_irrefl _ hzre⟩, hzre⟩
  · rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_norm_le ζ z
    rw [norm_sub_rev] at this
    linarith

/-- **`|Θ′(ζ) − G₆′(3ζ/2)| ≤ C/|ζ|^{12}`** on the rectangle with `ℜζ ≥ 3`. -/
theorem norm_deriv_airyThetaC_sub_le {ζ : ℂ} (hre : 3 ≤ ζ.re) (him0 : 0 ≤ ζ.im) (him1 : ζ.im ≤ 1) :
    ‖deriv airyThetaC ζ - phaseG6CD (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
      (1282031525 / 58720256) (-(1683480621875 / 2415919104)) (3 / 2 * ζ)‖ ≤
      8 * nemesMoment 5 * (4 / 3) ^ 11 / π / ‖ζ‖ ^ 12 := by
  obtain ⟨hsub, hfar⟩ := closedBall_sub_sector hre him0 him1
  have hn : 0 < ‖ζ‖ := by have := re_le_norm ζ; linarith
  have hp := Real.pi_pos
  have hdiffR : DifferentiableOn ℂ airyThetaRem (closedBall ζ (‖ζ‖ / 4)) := fun z hz => by
    obtain ⟨hzs, hzo⟩ := hsub hz
    have h1 := (differentiableAt_airyThetaC hzo)
    have h2 := (hasDerivAt_phaseGT_comp hzs.2).differentiableAt
    exact ((h1.sub_const _).sub h2).differentiableWithinAt
  have hC := norm_deriv_le_of_forall_mem_sphere_norm_le (c := ζ) (R := ‖ζ‖ / 4)
    (f := airyThetaRem) (C := 2 * nemesMoment 5 / (π * (3 / 4 * ‖ζ‖) ^ 11)) (by positivity)
    (hdiffR.diffContOnCl_ball le_rfl) (fun z hz => by
      have hz' := sphere_subset_closedBall hz
      refine (norm_airyThetaRem_le (hsub hz').1).trans ?_
      have := hfar z hz'
      have hm := nemesMoment_nonneg 5
      gcongr)
  have hζs := (hsub (mem_closedBall_self (by positivity))).1
  have hζo := (hsub (mem_closedBall_self (by positivity))).2
  have hderiv : deriv airyThetaC ζ = phaseG6CD (-(5 / 32)) (1105 / 6144) (-(82825 / 65536))
      (1282031525 / 58720256) (-(1683480621875 / 2415919104)) (3 / 2 * ζ) +
        deriv airyThetaRem ζ := by
    have hR := (((differentiableAt_airyThetaC hζo).hasDerivAt.sub_const (π / 4 : ℂ)).sub
      (hasDerivAt_phaseGT_comp hζs.2))
    have hR' : HasDerivAt airyThetaRem _ ζ := hR
    rw [hR'.deriv]; ring
  rw [hderiv, add_sub_cancel_left]
  refine hC.trans_eq ?_
  field_simp
  ring

end Azurite.DLMF


