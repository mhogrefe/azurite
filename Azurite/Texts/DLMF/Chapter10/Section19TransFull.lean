/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransBand
public import Azurite.Texts.DLMF.Chapter10.Section19TransH2

@[expose] public section

/-!
# 10.19.9 for `H⁽²⁾` on the full sector `−3π/2 + δ ≤ ph ν ≤ ½π − δ`

By `hankelH2L_conj`, `H⁽²⁾_ν(e^{w̄}) = conj H⁽¹⁾_{ν̄}(e^{w})`, and `conj(w(L̄, ā)) = w(L, a)` once
`|ae^{−2L/3}| < 1` (`conj_transW`); conjugating `dlmf_10_19_9_H1` at `(L̄, ā)` gives the `H⁽²⁾`
statement.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem conj_transW {L a : ℂ} (ha : ‖a * cexp (-(2 * L / 3))‖ < 1) :
    conj (transW (conj L) (conj a)) = transW L a := by
  set u := a * cexp (-(2 * L / 3))
  have hre : 0 < (1 + u).re := by
    have := Complex.abs_re_le_norm u
    rw [add_re, one_re]; linarith [neg_abs_le u.re]
  have hπ : arg (1 + u) ≠ π := fun h => by
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  have hu : 1 + conj a * cexp (-(2 * conj L / 3)) = conj (1 + u) := by
    rw [map_add, map_one, map_mul, ← Complex.exp_conj]; congr 2
    rw [map_neg, map_div₀, map_mul, map_ofNat, map_ofNat]
  rw [transW, transW, hu, log_conj _ hπ, map_add, conj_conj, conj_conj]

/-- **DLMF 10.19.9 (`H⁽²⁾`), `−3π/2 + δ ≤ ph ν ≤ ½π − δ`**, on the log surface (`ν = e^L`):
`H⁽²⁾_ν(ν + aν^{1/3}) = (2^{4/3}e^{πi/3}/ν^{1/3}) Ai(e^{πi/3}2^{1/3}a) ∑_{k<n} P_k(a)/ν^{2k/3}
  + (2^{5/3}e^{−πi/3}/ν) Ai′(e^{πi/3}2^{1/3}a) ∑_{k<n} Q_k(a)/ν^{2k/3} + O(|ν|^{−(2n+1)/3})`. -/
theorem dlmf_10_19_9_H2 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (a : ℂ) (n : ℕ) :
    ∃ C R : ℝ, ∀ L : ℂ, -(3 * π / 2) + δ ≤ L.im → L.im ≤ π / 2 - δ → R ≤ ‖cexp L‖ →
      ‖hankelH2L (cexp L) (transW L a) -
          (((2 : ℝ) ^ (4 / 3 : ℝ) : ℝ) * cexp (π * I / 3) / cexp (L / 3) *
              airyAi (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transPq k) a / cexp (2 * k * L / 3) +
            ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * cexp (-(π * I / 3)) / cexp L *
              airyAiD (cexp (π * I / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) * a) *
              ∑ k ∈ Finset.range n, tlEval (transQq k) a / cexp (2 * k * L / 3))‖ ≤
        C * ‖cexp L‖ ^ (-(2 * n + 1 : ℝ) / 3) := by
  obtain ⟨C, R₀, h⟩ := dlmf_10_19_9_H1 hδ0 hδ (conj a) n
  set m0 := max 1 (2 * ‖a‖)
  refine ⟨C, max R₀ (m0 ^ 3), fun L h1 h2 hR => ?_⟩
  have hnorm : ‖cexp (conj L)‖ = ‖cexp L‖ := by rw [Complex.exp_conj, Complex.norm_conj]
  have e := h (conj L) (by rw [conj_im]; linarith) (by rw [conj_im]; linarith)
    (by rw [hnorm]; exact (le_max_left _ _).trans hR)
  rw [hnorm] at e
  -- the size condition
  set m := ‖cexp (L / 3)‖
  have hm0 : 0 < m := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hmm : m0 ≤ m := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hm0.le (by norm_num : (3 : ℕ) ≠ 0)
    rw [norm_cexp_div_three] at this; linarith [(le_max_right _ _).trans hR]
  have hsize : ‖a * cexp (-(2 * L / 3))‖ < 1 := by
    rw [norm_mul, norm_cexp_neg_two_thirds]
    have hm1 : 1 ≤ m := (le_max_left _ _).trans hmm
    have hma : 2 * ‖a‖ ≤ m := (le_max_right _ _).trans hmm
    have hi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have hi2 : m⁻¹ ^ 2 ≤ m⁻¹ := pow_le_of_le_one (inv_nonneg.2 hm0.le) hi two_ne_zero
    have : ‖a‖ * m⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hm0]; linarith
    nlinarith [norm_nonneg a]
  have hH : hankelH2L (cexp L) (transW L a) =
      conj (hankelH1L (cexp (conj L)) (transW (conj L) (conj a))) := by
    rw [← conj_transW hsize, hankelH2L_conj, Complex.exp_conj]
  rw [hH]
  refine le_of_eq_of_le ?_ e
  rw [← Complex.norm_conj]
  congr 1
  simp only [map_sub, map_add, map_mul, map_div₀, map_sum, conj_conj, conj_ofReal, ← Complex.exp_conj,
    map_neg, conj_I, ← airyAi_conj, ← airyAiD_conj, ← tlEval_conj, map_natCast, map_ofNat]
  ring_nf

end Azurite.DLMF
