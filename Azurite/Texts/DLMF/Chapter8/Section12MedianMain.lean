/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Median

@[expose] public section

/-!
# DLMF §8.12: the median of the gamma distribution (8.12.22)

* **8.12.22** (`dlmf_8_12_22`): as `a → ∞` the solution `x = x(a, ½)` of `Q(a, x) = ½` satisfies
  `x(a, ½) = a − 1/3 + 8/(405a) + 184/(25515a²) + 2248/(3444525a³) + O(a^{−4})`.

With `λ = x/a`, `τ = aη(λ)`, `u = η (a/2)^{1/2}`, the uniform expansion 8.12.7 reads
`Y := (2a)^{1/2} e^{u²} ∫₀^u e^{−s²} ds = ∑_{k<5} c_k(η) a^{−k} + O(a^{−4})` (`med_Y`). As
`|Y| ≥ |τ|`, `τ` is bounded; then `Y = τ + τ³/(3a) + τ⁵/(15a²) + τ⁷/(105a³) + O(a^{−4})` and the
Taylor expansions 8.12.11 of the `c_k` give `medF τ a⁻¹ = O(a^{−4})` (`med_equation`), 8.12.13
gives `x − a = medZ τ a⁻¹ + O(a^{−4})`, and `med_algebra` finishes.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `τ + ετ³/3 + ε²τ⁵/15 + ε³τ⁷/105`: `(2a)^{1/2} e^{u²} ∫₀^u e^{−s²} ds` to `O(ε⁴)`. -/
noncomputable def medY (τ ε : ℝ) : ℝ :=
  τ + ε * τ ^ 3 / 3 + ε ^ 2 * τ ^ 5 / 15 + ε ^ 3 * τ ^ 7 / 105

/-- **The equation for the median**, from 8.12.7 with five terms: with `Q(a, x) = ½`,
`η = η(x/a)` and `τ = aη`, there is a real `Y` with `|τ| ≤ |Y|`-type bound `|τ| ≤ M`,
`Y = ∑_{k<5} c_k a^{−k} + O(a^{−4})` and `Y = medY τ a⁻¹ + O(a^{−4})`. -/
theorem med_Y :
    ∃ L' M A : ℝ, 0 ≤ L' ∧ 0 ≤ M ∧ 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ x : ℝ, 0 < x →
      incGammaQ a x = 1 / 2 → ∃ Y : ℝ, |a * etaR (x / a)| ≤ M ∧
        ‖(Y : ℂ) - ∑ k ∈ Finset.range 5, etaC k ((x / a : ℝ) : ℂ) * (a : ℂ)⁻¹ ^ k‖ ≤
          L' * a⁻¹ ^ 4 ∧
        |Y - medY (a * etaR (x / a)) a⁻¹| ≤ M ^ 9 * a⁻¹ ^ 4 := by
  obtain ⟨L, A₁, hA₁, hL⟩ := etaRem_bound 5
  choose Mc hMc0 hMc using etaC_bounded
  set L' := |L| * Real.sqrt (2 * π) with hL'
  have hL'0 : 0 ≤ L' := by positivity
  set M := ∑ k ∈ Finset.range 5, Mc k + L' with hM
  have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun k _ => hMc0 k) hL'0
  refine ⟨L', M, max (max A₁ 1) (M ^ 2), hL'0, hM0, by positivity, fun a ha x hx hQ => ?_⟩
  have haA : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha1 : 1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have haM : M ^ 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  set t := x / a with ht
  have ht0 : 0 < t := div_pos hx ha0
  set η := etaR t with hη
  set ε := a⁻¹ with hε
  have hε0 : 0 < ε := inv_pos.mpr ha0
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ ha1
  have haε : a * ε = 1 := mul_inv_cancel₀ ha0.ne'
  set c := Real.sqrt (a / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hac : a = 2 * c ^ 2 := by linarith
  have hπ0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt (2 * π * a) = 2 * c * Real.sqrt π := by
    rw [show 2 * π * a = (2 * c) ^ 2 * π by rw [hac]; ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  set u := η * c with hu
  set E := Real.exp (u ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEinv : Real.exp (-u ^ 2) = E⁻¹ := Real.exp_neg _
  -- the equation `Q = ½`
  have hP : etaPR a t = 1 / 2 := by
    have h := incGammaQ_ofReal ha0 hx
    rw [hQ] at h
    have h' : (1 / 2 : ℝ) = 1 - etaPR a (x / a) := by
      have h2 : ((1 / 2 : ℝ) : ℂ) = ((1 - etaPR a (x / a) : ℝ) : ℂ) := by rw [← h]; push_cast; ring
      exact_mod_cast h2
    linarith
  have hS : etaSR a t = gaussInt u / Real.sqrt π := by
    rw [etaSR_eq ha0 ht0, hP, BZ_erfc_eq_gaussInt]
    field_simp
    ring
  have hG : gaussR a t = E⁻¹ := by
    rw [gaussR_eq ht0, ← hEinv]
    congr 1
    rw [hu, mul_pow, hc2]; ring
  have hrem := hL a haA t ht0
  set Sg := ∑ k ∈ Finset.range 5, etaC k (t : ℂ) * (a : ℂ)⁻¹ ^ k with hSg
  set Y := 2 * c * gaussInt u * E with hY
  have hYSg : (Y : ℂ) - Sg = ((2 * c * Real.sqrt π * E : ℝ) : ℂ) * etaRem a 5 t := by
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hπC : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ0.ne'
    have hEC : (E : ℂ) ≠ 0 := by exact_mod_cast hE0.ne'
    rw [etaRem, hS, hG, hsq, ← hSg, hY]
    push_cast
    field_simp
  have hsqa : Real.sqrt a ≤ a := by
    rw [Real.sqrt_le_iff]; exact ⟨ha0.le, by nlinarith⟩
  have hnorm : ‖(Y : ℂ) - Sg‖ ≤ L' * ε ^ 4 := by
    rw [hYSg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 2 * c * Real.sqrt π * E * ‖etaRem a 5 t‖
        ≤ 2 * c * Real.sqrt π * E * (L * ε ^ 5 * E⁻¹) := by
          rw [← hG]; gcongr
      _ = 2 * c * Real.sqrt π * (L * ε ^ 5) := by field_simp
      _ ≤ 2 * c * Real.sqrt π * (|L| * ε ^ 5) := by
          gcongr; exact le_abs_self L
      _ = Real.sqrt (2 * π) * Real.sqrt a * (|L| * ε ^ 5) := by
          rw [← hsq, Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt (2 * π) * a * (|L| * ε ^ 5) := by gcongr
      _ = L' * ε ^ 4 := by
          rw [hL', show ε ^ 5 = ε ^ 4 * ε by ring]
          have : a * (|L| * (ε ^ 4 * ε)) = |L| * ε ^ 4 * (a * ε) := by ring
          rw [mul_assoc, this, haε]; ring
  have hSgle : ‖Sg‖ ≤ ∑ k ∈ Finset.range 5, Mc k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    calc ‖etaC k (t : ℂ)‖ * a⁻¹ ^ k ≤ Mc k * 1 :=
          mul_le_mul (hMc k t ht0) (pow_le_one₀ hε0.le hε1) (by positivity) (hMc0 k)
      _ = Mc k := mul_one _
  set τ := a * η with hτ
  -- the a priori bound
  have hYτ : |τ| ≤ |Y| := by
    have h := abs_gaussInt_ge u
    rw [hEinv] at h
    have h1 : |u| ≤ |gaussInt u| * E := by
      have := mul_le_mul_of_nonneg_right h hE0.le
      rwa [mul_assoc, inv_mul_cancel₀ hE0.ne', mul_one] at this
    have h2 : |τ| = 2 * c * |u| := by
      rw [hτ, hu, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hc0, hac]; ring
    have h3 : |Y| = 2 * c * (|gaussInt u| * E) := by
      rw [hY, abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos (by positivity : (0 : ℝ) < 2 * c)]
      ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hτM : |τ| ≤ M := by
    have h1 : |Y| = ‖(Y : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(Y : ℂ)‖ ≤ ‖(Y : ℂ) - Sg‖ + ‖Sg‖ := by
      have := norm_add_le ((Y : ℂ) - Sg) Sg
      rwa [sub_add_cancel] at this
    have h3 : L' * ε ^ 4 ≤ L' := by
      have : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
      nlinarith
    rw [hM]; linarith
  refine ⟨Y, hτM, hnorm, ?_⟩
  -- the expansion of `Y`
  have hu2 : u ^ 2 ≤ 1 := by
    have h1 : u ^ 2 = τ ^ 2 * ε / 2 := by
      rw [hu, hτ, mul_pow, hc2, hε]; field_simp
    have h2 : τ ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg _) hτM 2
    have h3 : τ ^ 2 * ε ≤ a * ε := by gcongr; exact h2.trans haM
    rw [h1]; linarith
  have hE3 : E ≤ 3 := by
    have := Real.exp_le_exp.mpr hu2
    have := Real.exp_one_lt_d9
    rw [hE]; linarith
  have hYP : Y - medY τ ε = 2 * c * E * (gaussInt u - E⁻¹ * medP u) := by
    have h1 : medY τ ε = 2 * c * medP u := by
      rw [medY, medP, hu, hτ, hε, hac]; field_simp; ring
    rw [h1, hY]; field_simp
  have hu9 : 2 * c * |u| ^ 9 = |τ| ^ 9 * ε ^ 4 / 16 := by
    rw [hτ, hu, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hc0, hε, mul_pow, mul_pow,
      show c ^ 9 = (c ^ 2) ^ 4 * c by ring, hc2]
    have : 2 * c * (|η| ^ 9 * ((a / 2) ^ 4 * c)) = |η| ^ 9 * (a / 2) ^ 4 * (2 * c ^ 2) := by ring
    rw [this, hc2]; field_simp; ring
  have h9 : |τ| ^ 9 ≤ M ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hτM 9
  have hg := abs_gaussInt_sub_le u
  rw [hEinv] at hg
  rw [hYP, abs_mul, abs_of_pos (by positivity)]
  calc 2 * c * E * |gaussInt u - E⁻¹ * medP u| ≤ 2 * c * 3 * (16 / 105 * |u| ^ 9) := by gcongr
    _ = 3 * (16 / 105) * (2 * c * |u| ^ 9) := by ring
    _ = 3 / 105 * (|τ| ^ 9 * ε ^ 4) := by rw [hu9]; ring
    _ ≤ 1 * (M ^ 9 * ε ^ 4) := by gcongr; norm_num
    _ = M ^ 9 * ε ^ 4 := one_mul _

theorem taylor_cEta (k N : ℕ) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y : ℂ, ‖y‖ < r →
    ‖cEta k y - ∑ n ∈ Finset.range N, dCoeff k n * y ^ n‖ ≤ C * ‖y‖ ^ N :=
  taylor_bound_of_analyticAt (analyticAt_cEta k) N

theorem taylor_lamFun (N : ℕ) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ y : ℂ, ‖y‖ < r →
    ‖lamFun y - ∑ n ∈ Finset.range N, (betaQ n : ℂ) * y ^ n‖ ≤ C * ‖y‖ ^ N := by
  simp_rw [← lamCoeff_eq_betaQ]
  exact taylor_bound_of_analyticAt analyticAt_lamFun N

/-- With `Q(a, x) = ½` and `τ = aη(x/a)`: `τ` is bounded, `medF τ a⁻¹ = O(a^{−4})` and
`x − a = medZ τ a⁻¹ + O(a^{−4})`. -/
theorem med_equation :
    ∃ C M A : ℝ, 0 ≤ M ∧ 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ x : ℝ, 0 < x → incGammaQ a x = 1 / 2 →
      |a * etaR (x / a)| ≤ M ∧ |medF (a * etaR (x / a)) a⁻¹| ≤ C * a⁻¹ ^ 4 ∧
        |x - a - medZ (a * etaR (x / a)) a⁻¹| ≤ C * a⁻¹ ^ 4 := by
  obtain ⟨L', M, A₀, hL'0, hM0, hA₀, hY⟩ := med_Y
  obtain ⟨M4, hM40, hM4⟩ := etaC_bounded 4
  obtain ⟨ρ, hρ, hsmall⟩ := exists_etaR_small
  obtain ⟨C0, r0, hC0, hr0, hT0⟩ := taylor_cEta 0 4
  obtain ⟨C1, r1, hC1, hr1, hT1⟩ := taylor_cEta 1 3
  obtain ⟨C2, r2, hC2, hr2, hT2⟩ := taylor_cEta 2 2
  obtain ⟨C3, r3, hC3, hr3, hT3⟩ := taylor_cEta 3 1
  obtain ⟨Cl, rl, hCl, hrl, hTl⟩ := taylor_lamFun 5
  obtain ⟨d00, d01, d02, d03, d10, d11, d12, d20, d21, d30⟩ := dCoeff_values_low
  obtain ⟨b0, b1, b2, b3, b4, -, -, -, -⟩ := betaQ_values_low
  set r := min ρ (min (min r0 r1) (min (min r2 r3) rl)) with hr
  have hrpos : 0 < r := lt_min hρ (lt_min (lt_min hr0 hr1) (lt_min (lt_min hr2 hr3) hrl))
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrr0 : r ≤ r0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr1 : r ≤ r1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr2 : r ≤ r2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrr3 : r ≤ r3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrrl : r ≤ rl := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set CF := M ^ 9 + L' + M4 + C0 * M ^ 4 + C1 * M ^ 3 + C2 * M ^ 2 + C3 * M with hCF
  have hCF0 : 0 ≤ CF := by positivity
  set CZ := Cl * M ^ 5 with hCZ
  have hCZ0 : 0 ≤ CZ := by positivity
  refine ⟨CF + CZ, M, max (max A₀ 1) ((M + 1) / r), hM0, by positivity, fun a ha x hx hQ => ?_⟩
  have haA : A₀ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have ha1 : 1 ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have har : (M + 1) / r ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨Y, hτM, hYS, hYe⟩ := hY a haA x hx hQ
  set t := x / a with ht
  have ht0 : 0 < t := div_pos hx ha0
  set η := etaR t with hη
  set τ := a * η with hτ
  set ε := a⁻¹ with hε
  have hε0 : 0 < ε := inv_pos.mpr ha0
  have hε4 : 0 < ε ^ 4 := by positivity
  have haε : a * ε = 1 := mul_inv_cancel₀ ha0.ne'
  have hητ : η = τ * ε := by rw [hτ, mul_right_comm, haε, one_mul]
  have hηM : |η| ≤ M * ε := by
    rw [hητ, abs_mul, abs_of_pos hε0]; gcongr
  have hηr : |η| < r := by
    refine lt_of_le_of_lt hηM ?_
    rw [div_le_iff₀ hrpos] at har
    rw [hε, mul_inv_lt_iff₀ ha0]
    linarith
  obtain ⟨hlam, hc⟩ := hsmall t ht0 (lt_of_lt_of_le hηr hrρ)
  have hnη : ‖(η : ℂ)‖ = |η| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hpow : ∀ j : ℕ, |η| ^ j ≤ M ^ j * ε ^ j := fun j => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hηM j
  have hεC : ((ε : ℝ) : ℂ) = (a : ℂ)⁻¹ := by rw [hε]; push_cast; rfl
  have hητC : (η : ℂ) = (τ : ℂ) * (ε : ℂ) := by rw [hητ]; push_cast; rfl
  -- the Taylor polynomials
  set T0 := ∑ n ∈ Finset.range 4, dCoeff 0 n * (η : ℂ) ^ n with hT0d
  set T1 := ∑ n ∈ Finset.range 3, dCoeff 1 n * (η : ℂ) ^ n with hT1d
  set T2 := ∑ n ∈ Finset.range 2, dCoeff 2 n * (η : ℂ) ^ n with hT2d
  set T3 := ∑ n ∈ Finset.range 1, dCoeff 3 n * (η : ℂ) ^ n with hT3d
  set Tl := ∑ n ∈ Finset.range 5, (betaQ n : ℂ) * (η : ℂ) ^ n with hTld
  have hT0v : T0 = -1 / 3 + 1 / 12 * (η : ℂ) - 2 / 135 * (η : ℂ) ^ 2 + 1 / 864 * (η : ℂ) ^ 3 := by
    rw [hT0d]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, d00, d01, d02, d03]; ring
  have hT1v : T1 = -1 / 540 - 1 / 288 * (η : ℂ) + 1 / 378 * (η : ℂ) ^ 2 := by
    rw [hT1d]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, d10, d11, d12]; ring
  have hT2v : T2 = 25 / 6048 - 139 / 51840 * (η : ℂ) := by
    rw [hT2d]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, d20, d21]; ring
  have hT3v : T3 = 101 / 155520 := by
    rw [hT3d]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, d30]; ring
  have hTlv : Tl = 1 + (η : ℂ) + (η : ℂ) ^ 2 / 3 + (η : ℂ) ^ 3 / 36 - (η : ℂ) ^ 4 / 270 := by
    rw [hTld]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, b3, b4]
    push_cast; ring
  have h0 := hT0 (η : ℂ) (by rw [hnη]; exact lt_of_lt_of_le hηr hrr0)
  have h1 := hT1 (η : ℂ) (by rw [hnη]; exact lt_of_lt_of_le hηr hrr1)
  have h2 := hT2 (η : ℂ) (by rw [hnη]; exact lt_of_lt_of_le hηr hrr2)
  have h3 := hT3 (η : ℂ) (by rw [hnη]; exact lt_of_lt_of_le hηr hrr3)
  have hl := hTl (η : ℂ) (by rw [hnη]; exact lt_of_lt_of_le hηr hrrl)
  rw [hnη] at h0 h1 h2 h3 hl
  refine ⟨hτM, ?_, ?_⟩
  · -- `medF τ ε = O(ε⁴)`
    set Sg := ∑ k ∈ Finset.range 5, etaC k (t : ℂ) * (a : ℂ)⁻¹ ^ k with hSg
    have hSgv : Sg = cEta 0 (η : ℂ) + cEta 1 (η : ℂ) * (ε : ℂ) + cEta 2 (η : ℂ) * (ε : ℂ) ^ 2 +
        cEta 3 (η : ℂ) * (ε : ℂ) ^ 3 + etaC 4 (t : ℂ) * (ε : ℂ) ^ 4 := by
      rw [hSg, hεC]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hc 0, hc 1, hc 2, hc 3]
      ring
    have hident : ((medF τ ε : ℝ) : ℂ) = ((medY τ ε - Y : ℝ) : ℂ) + ((Y : ℂ) - Sg) +
        etaC 4 (t : ℂ) * (ε : ℂ) ^ 4 + (cEta 0 (η : ℂ) - T0) + (ε : ℂ) * (cEta 1 (η : ℂ) - T1) +
        (ε : ℂ) ^ 2 * (cEta 2 (η : ℂ) - T2) + (ε : ℂ) ^ 3 * (cEta 3 (η : ℂ) - T3) := by
      rw [hSgv, hT0v, hT1v, hT2v, hT3v, medF, medY]
      push_cast
      rw [hητC]
      ring
    have hn1 : ‖((medY τ ε - Y : ℝ) : ℂ)‖ ≤ M ^ 9 * ε ^ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hYe
    have hn3 : ‖etaC 4 (t : ℂ) * (ε : ℂ) ^ 4‖ ≤ M4 * ε ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_right (hM4 t ht0) hε4.le
    have hn4 : ‖cEta 0 (η : ℂ) - T0‖ ≤ C0 * M ^ 4 * ε ^ 4 := by
      refine h0.trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow 4) hC0
    have hn5 : ‖(ε : ℂ) * (cEta 1 (η : ℂ) - T1)‖ ≤ C1 * M ^ 3 * ε ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      calc ε * ‖cEta 1 (η : ℂ) - T1‖ ≤ ε * (C1 * (M ^ 3 * ε ^ 3)) := by
            gcongr; exact h1.trans (mul_le_mul_of_nonneg_left (hpow 3) hC1)
        _ = C1 * M ^ 3 * ε ^ 4 := by ring
    have hn6 : ‖(ε : ℂ) ^ 2 * (cEta 2 (η : ℂ) - T2)‖ ≤ C2 * M ^ 2 * ε ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      calc ε ^ 2 * ‖cEta 2 (η : ℂ) - T2‖ ≤ ε ^ 2 * (C2 * (M ^ 2 * ε ^ 2)) := by
            gcongr; exact h2.trans (mul_le_mul_of_nonneg_left (hpow 2) hC2)
        _ = C2 * M ^ 2 * ε ^ 4 := by ring
    have hn7 : ‖(ε : ℂ) ^ 3 * (cEta 3 (η : ℂ) - T3)‖ ≤ C3 * M * ε ^ 4 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      calc ε ^ 3 * ‖cEta 3 (η : ℂ) - T3‖ ≤ ε ^ 3 * (C3 * (M ^ 1 * ε ^ 1)) := by
            gcongr; exact h3.trans (mul_le_mul_of_nonneg_left (hpow 1) hC3)
        _ = C3 * M * ε ^ 4 := by ring
    have hF : |medF τ ε| ≤ CF * ε ^ 4 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hident]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add_left (norm_add_le _ _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left
        (add_le_add_left (norm_add_le _ _) _) _) _) _).trans ?_
      refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
        (add_le_add_left (norm_add_le _ _) _) _) _) _) _).trans ?_
      rw [hCF]
      linarith
    exact hF.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCZ0) hε4.le)
  · -- `x − a = medZ τ ε + O(ε⁴)`
    rw [hlam] at hl
    have hxz : ((x - a - medZ τ ε : ℝ) : ℂ) = (a : ℂ) * ((t : ℂ) - Tl) := by
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      rw [hTlv, medZ, ht, hτ, hε]
      push_cast
      field_simp
      ring
    have hZ : |x - a - medZ τ ε| ≤ CZ * ε ^ 4 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hxz, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha0]
      calc a * ‖(t : ℂ) - Tl‖ ≤ a * (Cl * (M ^ 5 * ε ^ 5)) := by
            gcongr; exact hl.trans (mul_le_mul_of_nonneg_left (hpow 5) hCl)
        _ = Cl * M ^ 5 * ε ^ 4 * (a * ε) := by ring
        _ = CZ * ε ^ 4 := by rw [haε, mul_one]
    exact hZ.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCF0) hε4.le)

/-- **DLMF 8.12.22**: the median of the gamma distribution. As `a → ∞`, the solution
`x = x(a, ½)` of `Q(a, x) = ½` is
`a − 1/3 + 8/(405a) + 184/(25515a²) + 2248/(3444525a³) + O(a^{−4})`. -/
theorem dlmf_8_12_22 :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ x : ℝ, 0 < x → incGammaQ a x = 1 / 2 →
      |x - (a - 1 / 3 + 8 / 405 * a⁻¹ + 184 / 25515 * a⁻¹ ^ 2 + 2248 / 3444525 * a⁻¹ ^ 3)| ≤
        C * a⁻¹ ^ 4 := by
  obtain ⟨C, M, A, -, hA, h⟩ := med_equation
  obtain ⟨C', ε₀, hε₀, halg⟩ := med_algebra M C
  refine ⟨C + C', max A ε₀⁻¹, lt_max_of_lt_left hA, fun a ha x hx hQ => ?_⟩
  have haA : A ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : 0 < a := lt_of_lt_of_le hA haA
  obtain ⟨hτ, hF, hZ⟩ := h a haA x hx hQ
  have hε : a⁻¹ ≤ ε₀ := (inv_le_comm₀ ha0 hε₀).mpr (le_trans (le_max_right _ _) ha)
  have hT := halg _ _ hτ (inv_pos.mpr ha0) hε hF
  have hsplit : x - (a - 1 / 3 + 8 / 405 * a⁻¹ + 184 / 25515 * a⁻¹ ^ 2 +
      2248 / 3444525 * a⁻¹ ^ 3) = (x - a - medZ (a * etaR (x / a)) a⁻¹) +
      (medZ (a * etaR (x / a)) a⁻¹ - medT a⁻¹) := by
    rw [medT]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **DLMF 8.12.22** for the function `x(a, ½)` of 8.12.21: any choice `x a` of the solution of
`Q(a, x) = ½` has the expansion. -/
theorem dlmf_8_12_22_isBigO {x : ℝ → ℝ} (hx : ∀ᶠ a in atTop, 0 < x a ∧ incGammaQ a (x a) = 1 / 2) :
    (fun a : ℝ => x a - (a - 1 / 3 + 8 / 405 * a⁻¹ + 184 / 25515 * a⁻¹ ^ 2 +
      2248 / 3444525 * a⁻¹ ^ 3)) =O[atTop] fun a : ℝ => a⁻¹ ^ 4 := by
  obtain ⟨C, A, -, h⟩ := dlmf_8_12_22
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hx, eventually_ge_atTop A] with a ⟨hx0, hQ⟩ ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a⁻¹ ^ 4)]
  exact h a ha (x a) hx0 hQ

end Azurite.DLMF
