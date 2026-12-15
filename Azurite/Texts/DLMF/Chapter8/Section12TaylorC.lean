/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Taylor

@[expose] public section

/-!
# DLMF §8.12: the Taylor coefficients of `c_k(η)` (8.12.11, 8.12.12, 8.12.17)

`c_k` as a function of `η` near `0` is `cEta k = etaC k ∘ lamFun`. With `μ′ = η/μ + η`:
`η c₀ = λ′ − 1 − η` (`eta_mul_cEta_zero`) and
`η c_{k+1} = c_k′ + ε_{k+1} + ε_{k+1} η c₀` (`eta_mul_cEta_succ`), `ε_k = (−1)^k g_k`. Comparing
Taylor coefficients `d_{k,n}` (`dCoeff`) gives 8.12.12 (`dlmf_8_12_12_zero`, `dlmf_8_12_12`),
8.12.11 is the Taylor series (`dlmf_8_12_11`), and the rational recursion gives the values
`c_k(0)`, `k ≤ 5`, of 8.12.17 (`dlmf_8_12_17`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `c_k` as a function of `η` near `η = 0`. -/
noncomputable def cEta (k : ℕ) (y : ℂ) : ℂ := etaC k (lamFun y)

theorem cEta_zero_arg (k : ℕ) : cEta k 0 = etaC k 1 := by rw [cEta, lamFun_zero]

theorem differentiableOn_cEta (k : ℕ) : DifferentiableOn ℂ (cEta k) lamDom := fun y hy =>
  (((differentiableOn_etaC k).differentiableAt (isOpen_etaDom'.mem_nhds (lamFun_mem hy))).comp y
    (hasDerivAt_lamFun hy).differentiableAt).differentiableWithinAt

theorem contDiffAt_cEta (k : ℕ) {y : ℂ} (hy : y ∈ lamDom) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (cEta k) y :=
  ((differentiableOn_cEta k).contDiffOn isOpen_lamDom).contDiffAt (isOpen_lamDom.mem_nhds hy)

theorem contDiffAt_deriv_cEta (k : ℕ) {y : ℂ} (hy : y ∈ lamDom) (n : WithTop ℕ∞) :
    ContDiffAt ℂ n (deriv (cEta k)) y :=
  (((differentiableOn_cEta k).deriv isOpen_lamDom).contDiffOn isOpen_lamDom).contDiffAt
    (isOpen_lamDom.mem_nhds hy)

/-- `c_k(η(λ)) = c_k` as a function of `λ`, near `λ = 1`. -/
theorem cEta_etaFun (k : ℕ) {l : ℂ} (hl : l ∈ etaHom.source) : cEta k (etaFun l) = etaC k l := by
  have h := etaHom.left_inv hl
  rw [etaHom_coe] at h
  rw [cEta, lamFun, h]

theorem deriv_cEta (k : ℕ) {y : ℂ} (hy : y ∈ lamDom) :
    deriv (cEta k) y = etaD (etaC k) (lamFun y) := by
  have h := ((differentiableOn_etaC k).differentiableAt
    (isOpen_etaDom'.mem_nhds (lamFun_mem hy))).hasDerivAt.comp y (hasDerivAt_lamFun hy)
  rw [show deriv (cEta k) y = _ from h.deriv, etaD, div_eq_mul_inv]

/-- `η/μ = η c₀ + 1`. -/
theorem div_mu_eq {y : ℂ} (hy : y ∈ lamDom) (h0 : y ≠ 0) :
    y / (lamFun y - 1) = y * cEta 0 y + 1 := by
  have h1 := lamFun_ne_one hy h0
  rw [cEta, etaC_zero_eq (lamFun_mem hy) h1, etaFun_lamFun hy]
  have hs : lamFun y - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp
  ring

/-- `η c₀ = λ′ − 1 − η`. -/
theorem eta_mul_cEta_zero {y : ℂ} (hy : y ∈ lamDom) :
    y * cEta 0 y = deriv lamFun y - 1 - y := by
  by_cases h0 : y = 0
  · subst h0
    rw [(hasDerivAt_lamFun zero_mem_lamDom).deriv, lamFun_zero, deriv_etaFun_one]; simp
  · have h := mu_mul_deriv_mu hy
    have hd := div_mu_eq hy h0
    have hs : lamFun y - 1 ≠ 0 := sub_ne_zero.mpr (lamFun_ne_one hy h0)
    rw [div_eq_iff hs] at hd
    have : (lamFun y - 1) * (y * cEta 0 y) = (lamFun y - 1) * (deriv lamFun y - 1 - y) := by
      linear_combination -h - hd
    exact mul_left_cancel₀ hs this

theorem eta_mul_cEta_succ_of_ne (k : ℕ) {y : ℂ} (hy : y ∈ lamDom) (h0 : y ≠ 0) :
    y * cEta (k + 1) y =
      deriv (cEta k) y + etaEps (k + 1) + etaEps (k + 1) * (y * cEta 0 y) := by
  have h1 := lamFun_ne_one hy h0
  have hd := div_mu_eq hy h0
  rw [cEta, etaC_succ_eq k (lamFun_mem hy) h1, etaFun_lamFun hy, deriv_cEta k hy]
  have hs : lamFun y - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [mul_add, mul_div_cancel₀ _ h0, show y * (etaEps (k + 1) / (lamFun y - 1)) =
    etaEps (k + 1) * (y / (lamFun y - 1)) by ring, hd]
  ring

/-- `η c_{k+1} = c_k′ + ε_{k+1} + ε_{k+1} η c₀`. -/
theorem eta_mul_cEta_succ (k : ℕ) {y : ℂ} (hy : y ∈ lamDom) :
    y * cEta (k + 1) y =
      deriv (cEta k) y + etaEps (k + 1) + etaEps (k + 1) * (y * cEta 0 y) := by
  by_cases h0 : y = 0
  · subst h0
    have hU := isOpen_lamDom.mem_nhds zero_mem_lamDom
    have hcL : ContinuousAt (fun y => y * cEta (k + 1) y) 0 :=
      continuousAt_id.mul ((differentiableOn_cEta (k + 1)).differentiableAt hU).continuousAt
    have hcR : ContinuousAt (fun y => deriv (cEta k) y + etaEps (k + 1) +
        etaEps (k + 1) * (y * cEta 0 y)) 0 :=
      ((((differentiableOn_cEta k).deriv isOpen_lamDom).differentiableAt hU).continuousAt.add
        continuousAt_const).add (continuousAt_const.mul
          (continuousAt_id.mul ((differentiableOn_cEta 0).differentiableAt hU).continuousAt))
    have hev : (fun y => y * cEta (k + 1) y) =ᶠ[𝓝[≠] 0] fun y => deriv (cEta k) y +
        etaEps (k + 1) + etaEps (k + 1) * (y * cEta 0 y) := by
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hy0
      exact eta_mul_cEta_succ_of_ne k hy hy0
    exact tendsto_nhds_unique ((hcL.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcR.tendsto.mono_left nhdsWithin_le_nhds)
  · exact eta_mul_cEta_succ_of_ne k hy h0

/-! ### Taylor coefficients -/

/-- **DLMF 8.12.11**: `d_{k,n}`, the Taylor coefficients of `c_k(η)` at `η = 0`. -/
noncomputable def dCoeff (k n : ℕ) : ℂ := iteratedDeriv n (cEta k) 0 / n !

theorem iteratedDeriv_cEta_eq (k n : ℕ) : iteratedDeriv n (cEta k) 0 = n ! * dCoeff k n := by
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [dCoeff, ← mul_div_assoc, mul_div_cancel_left₀ _ this]

/-- `(η f)^{(n+1)}(0) = (n + 1) f^{(n)}(0)`. -/
theorem iteratedDeriv_id_mul {f : ℂ → ℂ} (n : ℕ)
    (hf : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) f 0) :
    iteratedDeriv (n + 1) ((fun y : ℂ => y) * f) 0 = (n + 1) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_mul (f := fun y : ℂ => y) (g := f) contDiffAt_id hf, Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi; rw [iteratedDeriv_fun_id_zero, ite_eq_right hi]; simp
  · intro h; simp at h

/-- **DLMF 8.12.12** (`k = 0`): `d_{0,0} = −1/3`, `d_{0,n} = (n + 2) α_{n+2}` (`n ≥ 1`). -/
theorem dlmf_8_12_12_zero (n : ℕ) :
    dCoeff 0 n = (n + 2) * (betaQ (n + 2) : ℂ) - if n = 0 then 1 else 0 := by
  have hev : deriv lamFun =ᶠ[𝓝 0]
      fun y => 1 + (((fun y : ℂ => y) * cEta 0) y + (fun y : ℂ => y) y) := by
    filter_upwards [lamDom_mem_nhds_zero] with y hy
    have := eta_mul_cEta_zero hy
    simp only [Pi.mul_apply]
    linear_combination -this
  have h := hev.iteratedDeriv_eq (n + 1)
  have hc : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (cEta 0) 0 :=
    contDiffAt_cEta 0 zero_mem_lamDom _
  have hid : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun y : ℂ => y) 0 := contDiffAt_id
  have hR : iteratedDeriv (n + 1)
      (fun y => 1 + (((fun y : ℂ => y) * cEta 0) y + (fun y : ℂ => y) y)) 0 =
      (n + 1) * iteratedDeriv n (cEta 0) 0 + if n + 1 = 1 then 1 else 0 := by
    rw [iteratedDeriv_const_add (Nat.succ_pos n)]
    have := iteratedDeriv_add (f := (fun y : ℂ => y) * cEta 0) (g := fun y : ℂ => y)
      (hid.mul hc) hid
    rw [iteratedDeriv_id_mul n hc, iteratedDeriv_fun_id_zero] at this
    exact this
  rw [hR, ← iteratedDeriv_succ', iteratedDeriv_lamFun_eq, iteratedDeriv_cEta_eq,
    lamCoeff_eq_betaQ] at h
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [Nat.factorial_succ, Nat.factorial_succ] at h
  push_cast at h
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.factorial_zero, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one, one_mul,
      ite_true] at h ⊢
    linear_combination -h
  · rw [ite_eq_right (by omega), add_zero] at h
    rw [ite_eq_right (by omega), sub_zero]
    apply mul_left_cancel₀ (mul_ne_zero h1 hf)
    linear_combination -h

/-- **DLMF 8.12.12**: `d_{k,n} = (−1)^k g_k d_{0,n} + (n + 2) d_{k−1,n+2}` (`k ≥ 1`). -/
theorem dlmf_8_12_12 (k n : ℕ) :
    dCoeff (k + 1) n = (-1) ^ (k + 1) * (BZ.stirlingCoeff (k + 1) : ℂ) * dCoeff 0 n +
      (n + 2) * dCoeff k (n + 2) := by
  rw [← etaEps_eq]
  set ε := etaEps (k + 1)
  have hev : ((fun y : ℂ => y) * cEta (k + 1)) =ᶠ[𝓝 0]
      fun y => ε + ((deriv (cEta k)) y + (fun y => ε * ((fun y : ℂ => y) * cEta 0) y) y) := by
    filter_upwards [lamDom_mem_nhds_zero] with y hy
    have := eta_mul_cEta_succ k hy
    simp only [Pi.mul_apply]
    linear_combination this
  have h := hev.iteratedDeriv_eq (n + 1)
  have hc1 : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (cEta (k + 1)) 0 :=
    contDiffAt_cEta _ zero_mem_lamDom _
  have hc0 : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (cEta 0) 0 :=
    contDiffAt_cEta 0 zero_mem_lamDom _
  have hd : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (deriv (cEta k)) 0 :=
    contDiffAt_deriv_cEta k zero_mem_lamDom _
  have hid : ContDiffAt ℂ ((n + 1 : ℕ) : WithTop ℕ∞) (fun y : ℂ => y) 0 := contDiffAt_id
  have hR : iteratedDeriv (n + 1) (fun y => ε + ((deriv (cEta k)) y +
      (fun y => ε * ((fun y : ℂ => y) * cEta 0) y) y)) 0 =
      iteratedDeriv (n + 1) (deriv (cEta k)) 0 + ε * ((n + 1) * iteratedDeriv n (cEta 0) 0) := by
    rw [iteratedDeriv_const_add (Nat.succ_pos n)]
    have h1 := iteratedDeriv_add (f := deriv (cEta k))
      (g := fun y => ε * ((fun y : ℂ => y) * cEta 0) y) hd (contDiffAt_const.mul (hid.mul hc0))
    have h2 := iteratedDeriv_const_mul (f := (fun y : ℂ => y) * cEta 0) ε (hid.mul hc0)
    rw [iteratedDeriv_id_mul n hc0] at h2
    rw [h2] at h1
    exact h1
  rw [hR, iteratedDeriv_id_mul n hc1, ← iteratedDeriv_succ',
    iteratedDeriv_cEta_eq, iteratedDeriv_cEta_eq, iteratedDeriv_cEta_eq] at h
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)
  rw [Nat.factorial_succ, Nat.factorial_succ] at h
  push_cast at h
  apply mul_left_cancel₀ (mul_ne_zero h1 hf)
  linear_combination h

/-- **DLMF 8.12.11**: `c_k(η) = ∑_n d_{k,n} η^n` near `η = 0` (DLMF: `|η| < 2√π`; proved here on
some disc). -/
theorem dlmf_8_12_11 : ∃ r : ℝ, 0 < r ∧ ∀ (k : ℕ) (y : ℂ), ‖y‖ < r →
    HasSum (fun n : ℕ => dCoeff k n * y ^ n) (cEta k y) := by
  obtain ⟨r, hr, hsub⟩ := exists_ball_lamDom
  refine ⟨r, hr, fun k y hy => ?_⟩
  exact hasSum_taylor_of_ball ((differentiableOn_cEta k).mono hsub)
    (by rwa [mem_ball_zero_iff])

/-- `c_k(0) = d_{k,0}`. -/
theorem etaC_one_eq_dCoeff (k : ℕ) : etaC k 1 = dCoeff k 0 := by
  rw [dCoeff, iteratedDeriv_zero, cEta_zero_arg]; simp

/-! ### DLMF 8.12.17 -/

theorem dCoeff_zero_val (n : ℕ) (q : ℚ) (hn : n ≠ 0) (h : betaQ (n + 2) = q) :
    dCoeff 0 n = (((n + 2 : ℕ) : ℚ) * q : ℚ) := by
  rw [dlmf_8_12_12_zero, ite_eq_right hn, h]; push_cast; ring

theorem betaQ_values :
    betaQ 2 = 1 / 3 ∧ betaQ 4 = -1 / 270 ∧ betaQ 6 = 1 / 17010 ∧ betaQ 8 = 1 / 204120 ∧
      betaQ 10 = -281 / 1515591000 ∧ betaQ 12 = -5221 / 354648294000 := by
  decide +kernel

theorem dCoeff_step (k n : ℕ) (g q0 qk r : ℚ) (hg : BZ.stirlingCoeff (k + 1) = g)
    (h0 : dCoeff 0 n = (q0 : ℂ)) (hk : dCoeff k (n + 2) = (qk : ℂ))
    (hr : r = (-1) ^ (k + 1) * g * q0 + (n + 2) * qk) : dCoeff (k + 1) n = (r : ℂ) := by
  rw [dlmf_8_12_12, hg, h0, hk, hr]; push_cast; ring

/-- **DLMF 8.12.17**: `c₀(0) = −1/3`, `c₁(0) = −1/540`, `c₂(0) = 25/6048`,
`c₃(0) = 101/155520`, `c₄(0) = −3184811/3695155200`, `c₅(0) = −2745493/8151736320`. -/
theorem dlmf_8_12_17 :
    etaC 0 1 = -1 / 3 ∧ etaC 1 1 = -1 / 540 ∧ etaC 2 1 = 25 / 6048 ∧ etaC 3 1 = 101 / 155520 ∧
      etaC 4 1 = -3184811 / 3695155200 ∧ etaC 5 1 = -2745493 / 8151736320 := by
  obtain ⟨b2, b4, b6, b8, b10, b12⟩ := betaQ_values
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := dlmf_5_11_4
  have d_0_0 : dCoeff 0 0 = ((-1 / 3 : ℚ) : ℂ) := by
    rw [dlmf_8_12_12_zero, ite_eq_left rfl, b2]; push_cast; norm_num
  have d_0_2 : dCoeff 0 2 = ((-2 / 135 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 2 _ (by norm_num) b4]; norm_num
  have d_0_4 : dCoeff 0 4 = ((1 / 2835 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 4 _ (by norm_num) b6]; norm_num
  have d_0_6 : dCoeff 0 6 = ((1 / 25515 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 6 _ (by norm_num) b8]; norm_num
  have d_0_8 : dCoeff 0 8 = ((-281 / 151559100 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 8 _ (by norm_num) b10]; norm_num
  have d_0_10 : dCoeff 0 10 = ((-5221 / 29554024500 : ℚ) : ℂ) := by
    rw [dCoeff_zero_val 10 _ (by norm_num) b12]; norm_num
  have d_1_0 : dCoeff 1 0 = ((-1 / 540 : ℚ) : ℂ) :=
    dCoeff_step 0 0 _ _ _ _ g1 d_0_0 d_0_2 (by norm_num)
  have d_1_2 : dCoeff 1 2 = ((1 / 378 : ℚ) : ℂ) :=
    dCoeff_step 0 2 _ _ _ _ g1 d_0_2 d_0_4 (by norm_num)
  have d_1_4 : dCoeff 1 4 = ((1 / 4860 : ℚ) : ℂ) :=
    dCoeff_step 0 4 _ _ _ _ g1 d_0_4 d_0_6 (by norm_num)
  have d_1_6 : dCoeff 1 6 = ((-2743 / 151559100 : ℚ) : ℂ) :=
    dCoeff_step 0 6 _ _ _ _ g1 d_0_6 d_0_8 (by norm_num)
  have d_1_8 : dCoeff 1 8 = ((-11 / 6823440 : ℚ) : ℂ) :=
    dCoeff_step 0 8 _ _ _ _ g1 d_0_8 d_0_10 (by norm_num)
  have d_2_0 : dCoeff 2 0 = ((25 / 6048 : ℚ) : ℂ) :=
    dCoeff_step 1 0 _ _ _ _ g2 d_0_0 d_1_2 (by norm_num)
  have d_2_2 : dCoeff 2 2 = ((1 / 1296 : ℚ) : ℂ) :=
    dCoeff_step 1 2 _ _ _ _ g2 d_0_2 d_1_4 (by norm_num)
  have d_2_4 : dCoeff 2 4 = ((-6199 / 57736800 : ℚ) : ℂ) :=
    dCoeff_step 1 4 _ _ _ _ g2 d_0_4 d_1_6 (by norm_num)
  have d_2_6 : dCoeff 2 6 = ((-1219 / 95528160 : ℚ) : ℂ) :=
    dCoeff_step 1 6 _ _ _ _ g2 d_0_6 d_1_8 (by norm_num)
  have d_3_0 : dCoeff 3 0 = ((101 / 155520 : ℚ) : ℂ) :=
    dCoeff_step 2 0 _ _ _ _ g3 d_0_0 d_2_2 (by norm_num)
  have d_3_2 : dCoeff 3 2 = ((-54179 / 115473600 : ℚ) : ℂ) :=
    dCoeff_step 2 2 _ _ _ _ g3 d_0_2 d_2_4 (by norm_num)
  have d_3_4 : dCoeff 3 4 = ((-20639 / 272937600 : ℚ) : ℂ) :=
    dCoeff_step 2 4 _ _ _ _ g3 d_0_4 d_2_6 (by norm_num)
  have d_4_0 : dCoeff 4 0 = ((-3184811 / 3695155200 : ℚ) : ℂ) :=
    dCoeff_step 3 0 _ _ _ _ g4 d_0_0 d_3_2 (by norm_num)
  have d_4_2 : dCoeff 4 2 = ((-8707 / 29113344 : ℚ) : ℂ) :=
    dCoeff_step 3 2 _ _ _ _ g4 d_0_2 d_3_4 (by norm_num)
  have d_5_0 : dCoeff 5 0 = ((-2745493 / 8151736320 : ℚ) : ℂ) :=
    dCoeff_step 4 0 _ _ _ _ g5 d_0_0 d_4_2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [etaC_one_eq_dCoeff, d_0_0]; push_cast; norm_num
  · rw [etaC_one_eq_dCoeff, d_1_0]; push_cast; norm_num
  · rw [etaC_one_eq_dCoeff, d_2_0]; push_cast; norm_num
  · rw [etaC_one_eq_dCoeff, d_3_0]; push_cast; norm_num
  · rw [etaC_one_eq_dCoeff, d_4_0]; push_cast; norm_num
  · rw [etaC_one_eq_dCoeff, d_5_0]; push_cast; norm_num

end Azurite.DLMF
