/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransH1
public import Azurite.Texts.DLMF.Chapter10.Section11
public import Azurite.Texts.DLMF.Chapter9.Section3

@[expose] public section

/-!
# `H⁽²⁾`, `J`, `Y` in the transition region (10.19.8, 10.19.9 lower signs)

By 10.11.9 (complex `ν`), `H⁽²⁾_ν(ν + aν^{1/3}) = conj H⁽¹⁾_{ν̄}(ν̄ + āν̄^{1/3})` once
`ℜ(ν̄ + āν̄^{1/3}) > 0` (`hankelH2_trans_eq_conj`); conjugating `transH1_airy` gives
`transH2_airy`, and `J = (H⁽¹⁾ + H⁽²⁾)/2`, `Y = (H⁽¹⁾ − H⁽²⁾)/(2i)` give 10.19.8.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### Conjugation -/

theorem tlEval_conj (p : QPoly) (z : ℂ) : tlEval p (conj z) = conj (tlEval p z) := by
  induction p with
  | nil => simp
  | cons c p ih =>
    rw [tlEval_cons, tlEval_cons, ih, map_add, map_mul, map_ratCast]

theorem arg_ne_pi_of_abs_le {ν : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hφ : |arg ν| ≤ π / 2 - δ) :
    arg ν ≠ π := by
  intro h; rw [h, abs_of_pos Real.pi_pos] at hφ; linarith [Real.pi_pos]

theorem arg_conj_of_ne_pi {ν : ℂ} (h : arg ν ≠ π) : arg (conj ν) = -arg ν := by
  rw [arg_conj, ite_eq_right_iff.2 (fun h' => absurd h' h)]

/-- `conj (ν̄^s) = ν^s` for `conj s = s`, off the cut. -/
theorem conj_cpow_conj {ν s : ℂ} (h : arg ν ≠ π) (hs : conj s = s) :
    conj (conj ν ^ s) = ν ^ s := by
  rw [← cpow_conj ν s h, hs]

theorem conj_transX {ν : ℂ} (h : arg ν ≠ π) (a : ℂ) :
    conj (transX (conj ν) (conj a)) = transX ν a := by
  rw [transX, transX, map_add, map_mul, conj_conj, conj_conj,
    conj_cpow_conj h (by rw [map_div₀, map_one, map_ofNat])]

/-- `ℜ(ν + aν^{1/3}) > 0` for `|ph ν| ≤ ½π − δ`, `|ν|` large. -/
theorem re_transX_pos_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → 0 < (transX ν a).re := by
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  refine ⟨max 1 ((A / (Real.sin δ / 2)) ^ 3), fun a ha ν hφ hR => ?_⟩
  have hn : 1 ≤ ‖ν‖ := (le_max_left _ _).trans hR
  have hν0 : ν ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
  have hφ1 : -(π / 2 - δ) ≤ arg ν := by linarith [neg_abs_le (arg ν)]
  have hφ2 : arg ν ≤ π / 2 - δ := (le_abs_self _).trans hφ
  have h1 : ‖ν‖ * Real.sin δ ≤ ν.re := by
    have hc := cos_ge_sin_delta hδ0.le hδ hφ1 hφ2
    rw [Complex.cos_arg hν0] at hc
    have : 0 < ‖ν‖ := by linarith
    rw [le_div_iff₀ this] at hc; linarith
  have h2A : A * ‖ν‖ ^ (1 / 3 : ℝ) ≤ Real.sin δ / 2 * ‖ν‖ :=
    cbrt_small (by positivity) hA hn ((le_max_right _ _).trans hR)
  have h2 : ‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ) ≤ Real.sin δ / 2 * ‖ν‖ :=
    (mul_le_mul_of_nonneg_right ha (by positivity)).trans h2A
  have h3 : -(‖a‖ * ‖ν‖ ^ (1 / 3 : ℝ)) ≤ (a * ν ^ (1 / 3 : ℂ)).re := by
    have := Complex.abs_re_le_norm (a * ν ^ (1 / 3 : ℂ))
    rw [norm_mul, norm_cbrt] at this
    linarith [neg_abs_le (a * ν ^ (1 / 3 : ℂ)).re]
  rw [transX, add_re]
  nlinarith

theorem re_transX_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) :
    ∃ R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ → 0 < (transX ν a).re := by
  obtain ⟨R, h⟩ := re_transX_pos_unif hδ0 hδ (norm_nonneg a)
  exact ⟨R, h a le_rfl⟩

/-- **The reflection**: `H⁽²⁾_ν(ν + aν^{1/3}) = conj H⁽¹⁾_{ν̄}(ν̄ + āν̄^{1/3})`. -/
theorem hankelH2_trans_eq_conj_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) :
    ∃ R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      hankelH2 ν (transX ν a) = conj (hankelH1 (conj ν) (transX (conj ν) (conj a))) := by
  obtain ⟨R, hR⟩ := re_transX_pos_unif hδ0 hδ hA
  refine ⟨R, fun a ha ν hφ hn => ?_⟩
  have hπ := arg_ne_pi_of_abs_le hδ0 hφ
  have hφ' : |arg (conj ν)| ≤ π / 2 - δ := by rw [arg_conj_of_ne_pi hπ, abs_neg]; exact hφ
  have hx := hR (conj a) (by rwa [Complex.norm_conj]) (conj ν) hφ' (by rwa [Complex.norm_conj])
  set z := transX (conj ν) (conj a)
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hx; exact lt_irrefl 0 hx
  have hzπ : arg z ≠ π := fun h => by
    have := Complex.cos_arg hz0; rw [h, Real.cos_pi] at this
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [eq_div_iff hn.ne'] at this; linarith
  rw [← conj_transX hπ a, (dlmf_10_11_9_complex ν hzπ hz0).2.2.2]

theorem hankelH2_trans_eq_conj {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) :
    ∃ R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      hankelH2 ν (transX ν a) = conj (hankelH1 (conj ν) (transX (conj ν) (conj a))) := by
  obtain ⟨R, h⟩ := hankelH2_trans_eq_conj_unif hδ0 hδ (norm_nonneg a)
  exact ⟨R, h a le_rfl⟩

/-! ### `H⁽²⁾` -/

/-- **`H⁽²⁾` in the transition region, Airy form** (`|ph ν| ≤ ½π − δ`). -/
theorem transH2_airy_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH2 ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C, R, h⟩ := transH1_airy_unif hδ0 hδ hA n
  obtain ⟨R₂, h₂⟩ := hankelH2_trans_eq_conj_unif hδ0 hδ hA
  refine ⟨C, max R R₂, fun a ha ν hφ hn => ?_⟩
  have hπ := arg_ne_pi_of_abs_le hδ0 hφ
  have hφ' : |arg (conj ν)| ≤ π / 2 - δ := by rw [arg_conj_of_ne_pi hπ, abs_neg]; exact hφ
  have e := h (conj a) (by rwa [Complex.norm_conj]) (conj ν) hφ' (by rw [Complex.norm_conj]; exact (le_max_left _ _).trans hn)
  have hm : ‖(conj ν) ^ (1 / 3 : ℂ)‖ = ‖ν ^ (1 / 3 : ℂ)‖ := by
    rw [norm_cbrt, norm_cbrt, Complex.norm_conj]
  rw [hm] at e
  have hw : conj ((conj ν) ^ (1 / 3 : ℂ)) = ν ^ (1 / 3 : ℂ) :=
    conj_cpow_conj hπ (by rw [map_div₀, map_one, map_ofNat])
  rw [h₂ a ha ν hφ ((le_max_right _ _).trans hn), ← Complex.norm_conj] at *
  refine le_of_eq_of_le ?_ e
  rw [← Complex.norm_conj]
  congr 1
  simp only [map_sub, map_add, map_mul, map_sum, map_inv₀, map_pow, conj_ofReal, conj_I,
    conj_conj, hw, ← airyAi_conj, ← airyBi_conj, ← airyAiD_conj, ← airyBiD_conj,
    ← tlEval_conj, map_neg]
  ring_nf

theorem transH2_airy {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH2 ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C, R, h⟩ := transH2_airy_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

/-! ### `J`, `Y` -/

/-- **`J` and `Y` in the transition region** (`|ph ν| ≤ ½π − δ`), `z = −2^{1/3}a`. -/
theorem transJY_unif {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∃ C R : ℝ, ∀ a : ℂ, ‖a‖ ≤ A → ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖besselJ ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * airyAi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * airyAiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) ∧
      ‖besselY ν (transX ν a) +
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * airyBi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * airyBiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C₁, R₁, h₁⟩ := transH1_airy_unif hδ0 hδ hA n
  obtain ⟨C₂, R₂, h₂⟩ := transH2_airy_unif hδ0 hδ hA n
  refine ⟨(C₁ + C₂) / 2, max R₁ R₂, fun a ha ν hφ hn => ?_⟩
  have e1 := h₁ a ha ν hφ ((le_max_left _ _).trans hn)
  have e2 := h₂ a ha ν hφ ((le_max_right _ _).trans hn)
  have hJ : besselJ ν (transX ν a) =
      (hankelH1 ν (transX ν a) + hankelH2 ν (transX ν a)) / 2 := by
    rw [hankelH1, hankelH2]; ring
  have hY : besselY ν (transX ν a) =
      (hankelH1 ν (transX ν a) - hankelH2 ν (transX ν a)) / (2 * I) := by
    rw [hankelH1, hankelH2]; field_simp; ring
  have h2I : ‖(2 * I : ℂ)‖ = 2 := by rw [norm_mul, Complex.norm_I]; norm_num
  set SP := ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k
  set SQ := ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k
  constructor
  · rw [hJ]
    calc _ = ‖(hankelH1 ν (transX ν a) -
            ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              SP +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              SQ)) +
          (hankelH2 ν (transX ν a) -
            ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              SP +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              SQ))‖ / 2 := by
          rw [← RCLike.norm_ofNat (K := ℂ) 2, ← norm_div]; congr 1; ring
      _ ≤ (C₁ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) + C₂ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1)) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add e1 e2)
      _ = _ := by ring
  · rw [hY]
    calc _ = ‖(hankelH1 ν (transX ν a) -
            ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a))) *
              SP +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) - I * airyBiD (-(cbrt2 * a))) *
              SQ)) -
          (hankelH2 ν (transX ν a) -
            ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))) *
              SP +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * (airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a))) *
              SQ))‖ / 2 := by
          rw [← h2I, ← norm_div]; congr 1; field_simp; ring
      _ ≤ (C₁ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) + C₂ * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1)) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add e1 e2)
      _ = _ := by ring

theorem transJY {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖besselJ ν (transX ν a) -
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * airyAi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * airyAiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) ∧
      ‖besselY ν (transX ν a) +
          ((cbrt2 : ℂ) * (ν ^ (1 / 3 : ℂ))⁻¹ * airyBi (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k +
            (cbrt2 : ℂ) ^ 2 * ν⁻¹ * airyBiD (-(cbrt2 * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k)‖ ≤
        C * ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) := by
  obtain ⟨C, R, h⟩ := transJY_unif hδ0 hδ (norm_nonneg a) n
  exact ⟨C, R, h a le_rfl⟩

/-! ### The DLMF forms -/

theorem trans_sum_eq (ν a : ℂ) (q : ℕ → QPoly) (n : ℕ) :
    ∑ k ∈ Finset.range n, tlEval (q k) a / ν ^ (2 * k / 3 : ℂ) =
      ∑ k ∈ Finset.range n, tlEval (q k) a * ((ν ^ (1 / 3 : ℂ))⁻¹ ^ 2) ^ k :=
  Finset.sum_congr rfl fun k _ => by
    rw [cpow_two_mul_div_three, div_eq_mul_inv, ← pow_mul, inv_pow]

theorem trans_err_eq (ν : ℂ) (n : ℕ) :
    ‖ν ^ (1 / 3 : ℂ)‖⁻¹ ^ (2 * n + 1) = ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  rw [norm_cbrt, show (-(2 * n + 1 : ℝ) / 3) = (1 / 3) * (-((2 * n + 1 : ℕ) : ℝ)) by
    push_cast; ring, Real.rpow_mul (norm_nonneg _), Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow]

/-- **DLMF 10.19.8 (`J`)**, `|ph ν| ≤ ½π − δ`:
`J_ν(ν + aν^{1/3}) = (2^{1/3}/ν^{1/3}) Ai(−2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  + (2^{2/3}/ν) Ai′(−2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`. -/
theorem dlmf_10_19_8_J {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖besselJ ν (ν + a * ν ^ (1 / 3 : ℂ)) -
          (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / ν ^ (1 / 3 : ℂ) *
              airyAi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / ν ^ (2 * k / 3 : ℂ) +
            ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν * airyAiD (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transJY hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := (h ν hφ hR).1
  rw [trans_sum_eq, trans_sum_eq, ← trans_err_eq, two_rpow_two_thirds, ← cbrt2]
  rw [transX] at e
  convert e using 3
  push_cast
  ring

/-- **DLMF 10.19.8 (`Y`)**, `|ph ν| ≤ ½π − δ`:
`Y_ν(ν + aν^{1/3}) = −(2^{1/3}/ν^{1/3}) Bi(−2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  − (2^{2/3}/ν) Bi′(−2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`. -/
theorem dlmf_10_19_8_Y {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖besselY ν (ν + a * ν ^ (1 / 3 : ℂ)) -
          (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) / ν ^ (1 / 3 : ℂ) *
              airyBi (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / ν ^ (2 * k / 3 : ℂ)) -
            ((2 : ℝ) ^ (2 / 3 : ℝ) : ℝ) / ν * airyBiD (-(((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a)) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transJY hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := (h ν hφ hR).2
  rw [trans_sum_eq, trans_sum_eq, ← trans_err_eq, two_rpow_two_thirds, ← cbrt2]
  rw [transX] at e
  convert e using 2
  push_cast
  ring

/-- `(Ai + iBi)(−2^{1/3}a) = 2e^{πi/3} Ai(e^{πi/3}2^{1/3}a)` (9.2.11). -/
theorem airy_H2_comb (a : ℂ) :
    airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a)) =
      2 * cexp (π * I / 3) * airyAi (cexp (π * I / 3) * (cbrt2 * a)) := by
  have h := dlmf_9_2_11_upper (-(cbrt2 * a))
  have hc : -(cbrt2 * a : ℂ) * cexp (-(2 * π * I / 3)) = cexp (π * I / 3) * (cbrt2 * a) := by
    rw [show π * I / 3 = -(2 * π * I / 3) + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have he : cexp (π * I / 3) * cexp (-(π * I / 3)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hc] at h
  linear_combination (-(cexp (π * I / 3))) * h - (airyAi (-(cbrt2 * a)) +
    I * airyBi (-(cbrt2 * a))) * he

/-- `(Ai′ + iBi′)(−2^{1/3}a) = 2e^{−πi/3} Ai′(e^{πi/3}2^{1/3}a)` (9.2.11 differentiated). -/
theorem airy_H2_comb_deriv (a : ℂ) :
    airyAiD (-(cbrt2 * a)) + I * airyBiD (-(cbrt2 * a)) =
      2 * cexp (-(π * I / 3)) * airyAiD (cexp (π * I / 3) * (cbrt2 * a)) := by
  have h := dlmf_9_2_11_upper_deriv (-(cbrt2 * a))
  have hc : -(cbrt2 * a : ℂ) * cexp (-(2 * π * I / 3)) = cexp (π * I / 3) * (cbrt2 * a) := by
    rw [show π * I / 3 = -(2 * π * I / 3) + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have he : cexp (π * I / 3) * cexp (-(π * I / 3)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 : cexp (π * I / 3) * cexp (-(2 * π * I / 3)) = cexp (-(π * I / 3)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hc] at h
  linear_combination (-(cexp (π * I / 3))) * h - (airyAiD (-(cbrt2 * a)) +
    I * airyBiD (-(cbrt2 * a))) * he + 2 * airyAiD (cexp (π * I / 3) * (cbrt2 * a)) * he2

/-- **DLMF 10.19.9 (`H⁽²⁾`, `|ph ν| ≤ ½π − δ`)**:
`H⁽²⁾_ν(ν + aν^{1/3}) = (2^{4/3}e^{πi/3}/ν^{1/3}) Ai(e^{πi/3}2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  + (2^{5/3}e^{−πi/3}/ν) Ai′(e^{πi/3}2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`. -/
theorem dlmf_10_19_9_H2_sector {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ ν : ℂ, |arg ν| ≤ π / 2 - δ → R ≤ ‖ν‖ →
      ‖hankelH2 ν (ν + a * ν ^ (1 / 3 : ℂ)) -
          (((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / ν ^ (1 / 3 : ℂ) *
              airyAi (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / ν ^ (2 * k / 3 : ℂ) +
            ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / ν *
              airyAiD (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / ν ^ (2 * k / 3 : ℂ))‖ ≤
        C * ‖ν‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R, h⟩ := transH2_airy hδ0 hδ a n
  refine ⟨C, R, fun ν hφ hR => ?_⟩
  have e := h ν hφ hR
  rw [trans_sum_eq, trans_sum_eq, ← trans_err_eq, two_rpow_four_thirds, two_rpow_five_thirds,
    ← cbrt2]
  rw [airy_H2_comb, airy_H2_comb_deriv, transX] at e
  convert e using 3
  push_cast
  ring_nf

end Azurite.DLMF
