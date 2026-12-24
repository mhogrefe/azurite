/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransDeriv
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs

@[expose] public section

/-!
# 10.19.12–10.19.13: derivatives in the transition region

`H′_ν = (H_{ν−1} − H_{ν+1})/2` (10.6.1, `deriv_hankelH1_half`); `H⁽²⁾′` by reflection
(10.11.9 at the indices `ν ∓ 1`); `J′`, `Y′` from `H⁽¹⁾′ ± H⁽²⁾′`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem deriv_hankelH1_half {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = (hankelH1 (ν - 1) z - hankelH1 (ν + 1) z) / 2 := by
  have h := (dlmf_10_6_1 1 I ν hz).2
  rw [← hankelH1_eq_cyl, ← hankelH1_eq_cyl, ← hankelH1_eq_cyl] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem deriv_hankelH2_half {ν z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = (hankelH2 (ν - 1) z - hankelH2 (ν + 1) z) / 2 := by
  have h := (dlmf_10_6_1 1 (-I) ν hz).2
  rw [← hankelH2_eq_cyl, ← hankelH2_eq_cyl, ← hankelH2_eq_cyl] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- **The reflection at any index**: `H⁽²⁾_μ(ν + aν^{1/3}) = conj H⁽¹⁾_{μ̄}(ν̄ + āν̄^{1/3})`. -/
theorem hankelH2_trans_eq_conj_idx_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → ∀ μ : ℂ,
      hankelH2 μ (transX ν a) = conj (hankelH1 (conj μ) (transX (conj ν) (conj a))) := by
  obtain ⟨R, hR⟩ := re_transX_pos_unif hδ0 hδ hA
  refine ⟨R, fun a ha ν hφ hn μ => ?_⟩
  have hπ := arg_ne_pi_of_abs_le hδ0 hφ
  have hφ' : |arg (conj ν)| ≤ π / 2 - δ := by rw [arg_conj_of_ne_pi hπ, abs_neg]; exact hφ
  have hx := hR (conj a) (by rwa [Complex.norm_conj]) (conj ν) hφ' (by rwa [Complex.norm_conj])
  set z := transX (conj ν) (conj a)
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hx; exact lt_irrefl 0 hx
  have hzπ : arg z ≠ π := fun h => by
    have := Complex.cos_arg hz0; rw [h, Real.cos_pi] at this
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [eq_div_iff hn.ne'] at this; linarith
  rw [← conj_transX hπ a, (dlmf_10_11_9_complex μ hzπ hz0).2.2.2]

theorem hankelH2_trans_eq_conj_idx {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) :
    ∃ R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → ∀ μ : ℂ,
      hankelH2 μ (transX ν a) = conj (hankelH1 (conj μ) (transX (conj ν) (conj a))) := by
  obtain ⟨R, h⟩ := hankelH2_trans_eq_conj_idx_unif hδ0 hδ (norm_nonneg a)
  exact ⟨R, h a le_rfl⟩

/-- **`H⁽²⁾′` in the transition region, Airy form** (`|ph ν| ≤ ½π − δ`). -/
theorem transH2D_airy_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖(hankelH2 (ν - 1) (transX ν a) - hankelH2 (ν + 1) (transX ν a)) / 2 -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
              (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 *
              (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C, R, h⟩ := transH1D_airy_unif hδ0 hδ hA n
  obtain ⟨R₂, h₂⟩ := hankelH2_trans_eq_conj_idx_unif hδ0 hδ hA
  refine ⟨C, max R R₂, fun a ha ν hφ hn => ?_⟩
  have hπ := arg_ne_pi_of_abs_le hδ0 hφ
  have hφ' : |arg (conj ν)| ≤ π / 2 - δ := by rw [arg_conj_of_ne_pi hπ, abs_neg]; exact hφ
  have e := h (conj a) (by rwa [Complex.norm_conj]) (conj ν) hφ' (by rw [Complex.norm_conj]; exact (le_max_left _ _).trans hn)
  have hm : ‖(conj ν) ^ (1 / 3 : ℂ)‖ = ‖ν ^ (1 / 3 : ℂ)‖ := by
    rw [norm_cbrt, norm_cbrt, Complex.norm_conj]
  rw [hm] at e
  have hw : conj ((conj ν) ^ (1 / 3 : ℂ)) = ν ^ (1 / 3 : ℂ) :=
    conj_cpow_conj hπ (by rw [map_div₀, map_one, map_ofNat])
  have hw' : conj (ν ^ (1 / 3 : ℂ)) = (conj ν) ^ (1 / 3 : ℂ) := by rw [← hw, conj_conj]
  have hn₂ := (le_max_right _ _).trans hn
  rw [h₂ a ha ν hφ hn₂ (ν - 1), h₂ a ha ν hφ hn₂ (ν + 1)]
  refine le_of_eq_of_le ?_ e
  rw [← Complex.norm_conj]
  congr 1
  simp only [map_sub, map_add, map_mul, map_div₀, map_neg, map_sum, map_inv₀, map_pow, map_one,
    map_ofNat, conj_ofReal, conj_I, conj_conj, hw', ← airyAi_conj, ← airyBi_conj, ← airyAiD_conj,
    ← airyBiD_conj, ← tlEval_conj]
  ring_nf

theorem transH2D_airy {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖(hankelH2 (ν - 1) (transX ν a) - hankelH2 (ν + 1) (transX ν a)) / 2 -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 *
              (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 *
              (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C, R, h⟩ := transH2D_airy_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

/-! ### The DLMF forms -/

theorem cpow_two_thirds (ν : ℂ) : ν ^ (2 / 3 : ℂ) = (ν ^ (1 / 3 : ℂ)) ^ 2 := by
  rw [show (2 / 3 : ℂ) = ((2 : ℕ) : ℂ) * (1 / 3) by push_cast; ring, cpow_nat_mul]

theorem cpow_four_thirds (ν : ℂ) : ν ^ (4 / 3 : ℂ) = (ν ^ (1 / 3 : ℂ)) ^ 4 := by
  rw [show (4 / 3 : ℂ) = ((4 : ℕ) : ℂ) * (1 / 3) by push_cast; ring, cpow_nat_mul]

theorem trans_err_eq_nat (ν : ℂ) (j : ℕ) :
    ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ j = ‖ν‖ ^ (-(j : ℝ) / 3) := by
  rw [norm_cbrt, show (-(j : ℝ) / 3) = (1 / 3) * (-(j : ℝ)) by ring,
    Real.rpow_mul (norm_nonneg _), Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem slitPlane_transX_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ν + a * ν ^ (1 / 3 : ℂ) ∈ slitPlane := by
  obtain ⟨R, hR⟩ := re_transX_pos_unif hδ0 hδ hA
  exact ⟨R, fun a ha ν hφ hn => Complex.mem_slitPlane_iff.2 (Or.inl (hR a ha ν hφ hn))⟩

theorem slitPlane_transX {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) :
    ∃ R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → ν + a * ν ^ (1 / 3 : ℂ) ∈ slitPlane := by
  obtain ⟨R, h⟩ := slitPlane_transX_unif hδ0 hδ (norm_nonneg a)
  exact ⟨R, h a le_rfl⟩

/-- **DLMF 10.19.13 (`H⁽¹⁾′`, `|ph ν| ≤ ½π − δ`)**:
`H⁽¹⁾′_ν(ν + aν^{1/3}) = −(2^{5/3}e^{πi/3}/ν^{2/3}) Ai′(e^{−πi/3}2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  + (2^{4/3}e^{−πi/3}/ν^{4/3}) Ai(e^{−πi/3}2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`;
`R_k = transRq k`, `S_k = transSq k` (printed values: `transRq_vals`, `transSq_vals`). -/
theorem dlmf_10_19_13_H1_sector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (hankelH1 ν) (ν + a * ν ^ (1 / 3 : ℂ)) -
          (-(((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / ν ^ (2 / 3 : ℂ) *
              airyAiD (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / ν ^ (2 * k / 3 : ℂ)) +
            ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / ν ^ (4 / 3 : ℂ) *
              airyAi (cexp (-(π * I / 3)) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transH1D_airy hδ0 hδ a n
  obtain ⟨Rs, hs⟩ := slitPlane_transX hδ0 hδ a
  refine ⟨C, max R Rs, fun ν hφ hR => ?_⟩
  have e := h ν hφ ((le_max_left _ _).trans hR)
  rw [deriv_hankelH1_half (hs ν hφ ((le_max_right _ _).trans hR)), trans_sum_eq, trans_sum_eq,
    show (-(2 * n + 2 : ℝ) / 3) = -((2 * n + 2 : ℕ) : ℝ) / 3 by push_cast; ring,
    ← trans_err_eq_nat, two_rpow_four_thirds, two_rpow_five_thirds, ← cbrt2, cpow_two_thirds,
    cpow_four_thirds]
  rw [airy_H1_comb, airy_H1_comb_deriv, transX] at e
  convert e using 3
  push_cast
  ring_nf

/-- **DLMF 10.19.13 (`H⁽²⁾′`, `|ph ν| ≤ ½π − δ`)**:
`H⁽²⁾′_ν(ν + aν^{1/3}) = −(2^{5/3}e^{−πi/3}/ν^{2/3}) Ai′(e^{πi/3}2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  + (2^{4/3}e^{πi/3}/ν^{4/3}) Ai(e^{πi/3}2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`. -/
theorem dlmf_10_19_13_H2_sector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (hankelH2 ν) (ν + a * ν ^ (1 / 3 : ℂ)) -
          (-(((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / ν ^ (2 / 3 : ℂ) *
              airyAiD (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / ν ^ (2 * k / 3 : ℂ)) +
            ((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / ν ^ (4 / 3 : ℂ) *
              airyAi (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transH2D_airy hδ0 hδ a n
  obtain ⟨Rs, hs⟩ := slitPlane_transX hδ0 hδ a
  refine ⟨C, max R Rs, fun ν hφ hR => ?_⟩
  have e := h ν hφ ((le_max_left _ _).trans hR)
  rw [deriv_hankelH2_half (hs ν hφ ((le_max_right _ _).trans hR)), trans_sum_eq, trans_sum_eq,
    show (-(2 * n + 2 : ℝ) / 3) = -((2 * n + 2 : ℕ) : ℝ) / 3 by push_cast; ring,
    ← trans_err_eq_nat, two_rpow_four_thirds, two_rpow_five_thirds, ← cbrt2, cpow_two_thirds,
    cpow_four_thirds]
  rw [airy_H2_comb, airy_H2_comb_deriv, transX] at e
  convert e using 3
  push_cast
  ring_nf

/-- **`J′` and `Y′`, Airy form** (`|ph ν| ≤ ½π − δ`, `ε = ν^{−2/3}`, `z = −2^{1/3}a`). -/
theorem transJYD_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (besselJ ν) (transX ν a) -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 * airyAiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 * airyAi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) ∧
      ‖deriv (besselY ν) (transX ν a) -
          ((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 * airyBiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k -
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 * airyBi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C₁, R₁, h₁⟩ := transH1D_airy_unif hδ0 hδ hA n
  obtain ⟨C₂, R₂, h₂⟩ := transH2D_airy_unif hδ0 hδ hA n
  obtain ⟨Rs, hs⟩ := slitPlane_transX_unif hδ0 hδ hA
  refine ⟨(C₁ + C₂) / 2, max (max R₁ R₂) Rs, fun a ha ν hφ hn => ?_⟩
  have e1 := h₁ a ha ν hφ ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have e2 := h₂ a ha ν hφ ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hsl : transX ν a ∈ slitPlane := hs a ha ν hφ ((le_max_right _ _).trans hn)
  rw [deriv_besselJ_eq_hankel hsl, deriv_besselY_eq_hankel hsl, deriv_hankelH1_half hsl,
    deriv_hankelH2_half hsl]
  set SR := ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k
  set SS := ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k
  set ε := (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2
  set H1 := (hankelH1 (ν - 1) (transX ν a) - hankelH1 (ν + 1) (transX ν a)) / 2
  set H2 := (hankelH2 (ν - 1) (transX ν a) - hankelH2 (ν + 1) (transX ν a)) / 2
  set T1 := -((cbrt2 : ℂ) ^ 2 * ε * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) * SR) +
    (cbrt2 : ℂ) * ε ^ 2 * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) * SS
  set T2 := -((cbrt2 : ℂ) ^ 2 * ε * (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) * SR) +
    (cbrt2 : ℂ) * ε ^ 2 * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) * SS
  have h2I : ‖(2 * I : ℂ)‖ = 2 := by rw [norm_mul, Complex.norm_I]; norm_num
  constructor
  · calc _ = ‖((H1 - T1) + (H2 - T2)) / 2‖ := by congr 1; simp only [T1, T2]; ring
      _ = ‖(H1 - T1) + (H2 - T2)‖ / 2 := by rw [norm_div]; norm_num
      _ ≤ (C₁ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) + C₂ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2)) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add e1 e2)
      _ = _ := by ring
  · calc _ = ‖((H1 - T1) - (H2 - T2)) / (2 * I)‖ := by
          congr 1; simp only [T1, T2]; field_simp; ring
      _ = ‖(H1 - T1) - (H2 - T2)‖ / 2 := by rw [norm_div, h2I]
      _ ≤ (C₁ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) + C₂ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2)) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add e1 e2)
      _ = _ := by ring

theorem transJYD {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (besselJ ν) (transX ν a) -
          (-((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 * airyAiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k) +
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 * airyAi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) ∧
      ‖deriv (besselY ν) (transX ν a) -
          ((cbrt2 : ℂ) ^ 2 * (ν ^ (1 / 3 : ℂ))⁻¹ ^ 2 * airyBiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k -
            (cbrt2 : ℂ) * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ 2 * airyBi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 2) := by
  obtain ⟨C, R, h⟩ := transJYD_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

/-- **DLMF 10.19.12 (`J′`)**, `|ph ν| ≤ ½π − δ`:
`J′_ν(ν + aν^{1/3}) = −(2^{2/3}/ν^{2/3}) Ai′(−2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  + (2^{1/3}/ν^{4/3}) Ai(−2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`. -/
theorem dlmf_10_19_12_J {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (besselJ ν) (ν + a * ν ^ (1 / 3 : ℂ)) -
          (-(((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν ^ (2 / 3 : ℂ) *
              airyAiD (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / ν ^ (2 * k / 3 : ℂ)) +
            ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / ν ^ (4 / 3 : ℂ) *
              airyAi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transJYD hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := (h ν hφ hR).1
  rw [trans_sum_eq, trans_sum_eq,
    show (-(2 * n + 2 : ℝ) / 3) = -((2 * n + 2 : ℕ) : ℝ) / 3 by push_cast; ring,
    ← trans_err_eq_nat, two_rpow_two_thirds, ← cbrt2, cpow_two_thirds, cpow_four_thirds]
  rw [transX] at e
  convert e using 3
  push_cast
  ring_nf

/-- **DLMF 10.19.12 (`Y′`)**, `|ph ν| ≤ ½π − δ`:
`Y′_ν(ν + aν^{1/3}) = (2^{2/3}/ν^{2/3}) Bi′(−2^{1/3}a) ∑_{k<n} R_k(a)/ν^{2k/3}
  − (2^{1/3}/ν^{4/3}) Bi(−2^{1/3}a) ∑_{k<n} S_k(a)/ν^{2k/3} + O(|ν|^{−(2n+2)/3})`. -/
theorem dlmf_10_19_12_Y {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖deriv (besselY ν) (ν + a * ν ^ (1 / 3 : ℂ)) -
          (((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν ^ (2 / 3 : ℂ) *
              airyBiD (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transRq k) a / ν ^ (2 * k / 3 : ℂ) -
            ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / ν ^ (4 / 3 : ℂ) *
              airyBi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transSq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 2 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transJYD hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := (h ν hφ hR).2
  rw [trans_sum_eq, trans_sum_eq,
    show (-(2 * n + 2 : ℝ) / 3) = -((2 * n + 2 : ℕ) : ℝ) / 3 by push_cast; ring,
    ← trans_err_eq_nat, two_rpow_two_thirds, ← cbrt2, cpow_two_thirds, cpow_four_thirds]
  rw [transX] at e
  convert e using 3
  push_cast
  ring_nf

end Azurite.DLMF
