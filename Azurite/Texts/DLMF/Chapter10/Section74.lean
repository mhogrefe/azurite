/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter3.Section6Miller
public import Azurite.Texts.DLMF.Chapter6.Section12Chi
public import Azurite.Texts.DLMF.Chapter10.Section8
public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter10.Section14
public import Azurite.Texts.DLMF.Chapter10.Section35
public import Azurite.Texts.DLMF.Chapter10.Section40Real

@[expose] public section

/-!
# DLMF §10.74: Methods of computation

§10.74 has no numbered equations. Proved here are the error bounds with computable constants which its methods need and which are not
in the earlier sections; the plan for an implementation is in `docs/azfloat_plan.md` ("Planned: the functions of DLMF Chapter 10").

* **(i) Power series.** The tail after `N` terms is at most `1/(1 − r)` times the first omitted term, with `r` the bound of the
  following ratios: `besselJ_series_tail`, `besselI_series_tail` (complex `ν`, `z`); for `J_ν(x)` with real `ν > −1` it is between `0` and
  the first omitted term (`besselJr_series_tail`). `digammaSeries_tail`: the series with `ψ(k + 1) + ψ(n + k + 1)` in 10.8.1 (`Y_n`) and
  10.31.1 (`K_n`).
* **(i) Asymptotic expansions.** For `J_ν`, `Y_ν` and `K_ν` the bounds by the first neglected term are §10.17(iii) and §10.40(ii).
  `besselIr_asymptotic`: an explicit bound for `I_ν(x)`, after moving the exponentially small `(sin(νπ)/π)K_ν(x)` to the left.
* **(iv) Recurrence relations.** Miller's algorithm with the normalizing condition 10.12.4 converges to `J_n(z)`, `n = 0, 1, 2, …`, for
  every complex `z ≠ 0` (`dlmf_10_74_iv_J`), and with 10.35.5 to `I_n(z)` (`dlmf_10_74_iv_I`). The proof uses only the recurrence
  relation, the Wronskian and `nJ_n(z) → 0`; `J_n`, `I_n` are the recessive solutions (`besselJ_isRecessive`, `besselI_isRecessive`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) Power series -/

/-- If the terms from `N` on decrease by a factor `r < 1`, the tail is at most `‖a_N‖/(1 − r)`. -/
theorem norm_tsum_sub_sum_le {a : ℕ → ℂ} {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ k, N ≤ k → ‖a (k + 1)‖ ≤ r * ‖a k‖) :
    Summable a ∧ ‖∑' k, a k - ∑ k ∈ Finset.range N, a k‖ ≤ ‖a N‖ / (1 - r) := by
  have hb : ∀ j, ‖a (j + N)‖ ≤ ‖a N‖ * r ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + N = j + N + 1 by ring, pow_succ]
      calc _ ≤ r * ‖a (j + N)‖ := h _ (by omega)
        _ ≤ r * (‖a N‖ * r ^ j) := by gcongr
        _ = _ := by ring
  have hg : HasSum (fun j => ‖a N‖ * r ^ j) (‖a N‖ * (1 - r)⁻¹) := (hasSum_geometric_of_lt_one hr0 hr).mul_left _
  have hs : Summable fun j => a (j + N) := Summable.of_norm_bounded hg.summable hb
  have hsa : Summable a := (summable_nat_add_iff N).1 hs
  refine ⟨hsa, ?_⟩
  rw [← hsa.sum_add_tsum_nat_add N, add_sub_cancel_left, div_eq_mul_inv]
  exact tsum_of_norm_bounded hg hb

/-- The ratio of the terms of 10.2.2: `c_{k+1}(ν) = −c_k(ν)/((k + 1)(ν + k + 1))`. -/
theorem norm_besselC_succ_mul (ν u : ℂ) {N k : ℕ} (hk : N ≤ k) (hN : 0 < ν.re + N + 1) :
    ‖besselC ν (k + 1) * u ^ (k + 1)‖ ≤ ‖u‖ / ((N + 1) * (ν.re + N + 1)) * ‖besselC ν k * u ^ k‖ := by
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hre : ν.re + N + 1 ≤ ‖ν + k + 1‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, natCast_re, one_re]; linarith
  have hne : ν + k + 1 ≠ 0 := norm_pos_iff.1 (hN.trans_le hre)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have e : besselC ν (k + 1) * u ^ (k + 1) = -(u / ((k + 1) * (ν + k + 1))) * (besselC ν k * u ^ k) := by
    have h := besselC_rec ν (k + 1)
    have h' : besselC ν (k + 1) * (((k : ℂ) + 1) * (ν + k + 1)) = -besselC ν k := by
      simp only [besselC]
      rw [show ν + ((k + 1 : ℕ) : ℂ) + 1 = (ν + k + 1) + 1 by push_cast; ring, Complex.Gamma_add_one _ hne, Nat.factorial_succ]
      push_cast
      rcases eq_or_ne (Gamma (ν + k + 1)) 0 with hG | hG
      · rw [hG]; simp
      · have hf : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
        field_simp; ring
    rw [pow_succ]
    field_simp
    linear_combination u ^ k * u * h'
  rw [e, norm_mul, norm_neg, norm_div, norm_mul]
  have hk2 : ‖((k : ℂ) + 1)‖ = k + 1 := by
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hk2]
  gcongr

/-- `J_ν(z)`, tail of the power series 10.2.2 after `N` terms. -/
theorem besselJ_series_tail (ν z : ℂ) {N : ℕ} (hN : 0 < ν.re + N + 1) (hr : ‖1 / 4 * z ^ 2‖ / ((N + 1) * (ν.re + N + 1)) < 1) :
    ‖besselJ ν z - (1 / 2 * z) ^ ν * ∑ k ∈ Finset.range N, besselC ν k * (1 / 4 * z ^ 2) ^ k‖ ≤
      ‖(1 / 2 * z) ^ ν‖ * (‖besselC ν N * (1 / 4 * z ^ 2) ^ N‖ / (1 - ‖1 / 4 * z ^ 2‖ / ((N + 1) * (ν.re + N + 1)))) := by
  have h := (norm_tsum_sub_sum_le (a := fun k => besselC ν k * (1 / 4 * z ^ 2) ^ k) (N := N) (by positivity) hr
    fun k hk => norm_besselC_succ_mul ν _ hk hN).2
  rw [besselJ_eq_mul_besselE, besselE, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- `I_ν(z)`, tail of the power series 10.25.2 after `N` terms. -/
theorem besselI_series_tail (ν z : ℂ) {N : ℕ} (hN : 0 < ν.re + N + 1) (hr : ‖1 / 4 * z ^ 2‖ / ((N + 1) * (ν.re + N + 1)) < 1) :
    ‖besselI ν z - (1 / 2 * z) ^ ν * ∑ k ∈ Finset.range N, (1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1))‖ ≤
      ‖(1 / 2 * z) ^ ν‖ * (‖(1 / 4 * z ^ 2) ^ N / (N ! * Gamma (ν + N + 1))‖ /
        (1 - ‖1 / 4 * z ^ 2‖ / ((N + 1) * (ν.re + N + 1)))) := by
  have e (k : ℕ) : (1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1)) = besselC ν k * (-(1 / 4 * z ^ 2)) ^ k := by
    rw [besselC, neg_pow (1 / 4 * z ^ 2)]
    have : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination -((1 / 4 * z ^ 2) ^ k / (k ! * Gamma (ν + k + 1))) * this
  have h := (norm_tsum_sub_sum_le (a := fun k => besselC ν k * (-(1 / 4 * z ^ 2)) ^ k) (N := N) (by positivity) hr
    fun k hk => by have := norm_besselC_succ_mul ν (-(1 / 4 * z ^ 2)) hk hN; rwa [norm_neg] at this).2
  simp only [besselI, e]
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- An alternating tail lies between `0` and its first term. -/
theorem alternating_tail_mem {b : ℕ → ℝ} (h0 : ∀ k, 0 ≤ b k) (hb : Antitone b) {s : ℝ} (hs : HasSum (fun k => (-1) ^ k * b k) s) :
    0 ≤ s ∧ s ≤ b 0 := by
  have ht := hs.tendsto_sum_nat
  have key : ∀ n, 0 ≤ ∑ k ∈ Finset.range (2 * n), (-1) ^ k * b k ∧ ∑ k ∈ Finset.range (2 * n), (-1) ^ k * b k ≤ b 0 - b (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, pow_mul]
      have h1 := hb (Nat.le_succ (2 * n))
      have h2 := hb (Nat.le_succ (2 * n + 1))
      simp only [Nat.succ_eq_add_one] at h1 h2
      constructor <;> norm_num <;> linarith [ih.1, ih.2]
  have ht2 := ht.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num) : Tendsto (fun n : ℕ => 2 * n) atTop atTop)
  exact ⟨ge_of_tendsto ht2 (Eventually.of_forall fun n => (key n).1),
    le_of_tendsto ht2 (Eventually.of_forall fun n => (key n).2.trans (by linarith [h0 (2 * n)]))⟩

/-- `J_ν(x)`, real `ν > −1`, `x > 0`: from the term where `¼x² ≤ (N + 1)(ν + N + 1)` on, the partial sums of 10.2.2 bracket the value. -/
theorem besselJr_series_tail {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : x ^ 2 / 4 ≤ (N + 1) * (ν + N + 1)) :
    ∃ θ ∈ Icc (0 : ℝ) 1, besselJ ν x = (((1 / 2 * x) ^ ν * (∑ k ∈ Finset.range N, (-1) ^ k * ((x ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1))) +
      θ * ((-1) ^ N * ((x ^ 2 / 4) ^ N / (N ! * Real.Gamma (ν + N + 1))))) : ℝ) : ℂ) := by
  set t : ℕ → ℝ := fun k => (x ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) with ht
  have hG (k : ℕ) : 0 < Real.Gamma (ν + k + 1) := Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  have hpos (k : ℕ) : 0 < t k := by have := hG k; positivity
  have hanti : Antitone fun j => t (j + N) := antitone_nat_of_succ_le fun j => by
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    set k := j + N with hk
    have hkr : (k : ℝ) = j + N := by rw [hk]; push_cast; rfl
    have hp : 0 < ν + k + 1 := by linarith
    have e : t (k + 1) = x ^ 2 / 4 / ((k + 1) * (ν + k + 1)) * t k := by
      have := (hG k).ne'
      simp only [ht]
      rw [show ν + ((k + 1 : ℕ) : ℝ) + 1 = (ν + k + 1) + 1 by push_cast; ring, Real.Gamma_add_one hp.ne', Nat.factorial_succ, pow_succ]
      push_cast; field_simp
    rw [show j + 1 + N = k + 1 by omega, e]
    refine mul_le_of_le_one_left (hpos k).le ?_
    rw [div_le_one (by positivity)]
    refine hN.trans ?_
    gcongr <;> linarith
  -- the series as a real series
  have hc (k : ℕ) : besselC ν k * (1 / 4 * (x : ℂ) ^ 2) ^ k = (((-1) ^ k * t k : ℝ) : ℂ) := by
    rw [besselC, show (ν : ℂ) + k + 1 = ((ν + k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    simp only [ht]; push_cast; ring
  have hs : HasSum (fun k => ((-1) ^ k * t k : ℝ)) (besselE ν x).re := by
    have h := ((besselC_entire ν).summable (1 / 4 * (x : ℂ) ^ 2)).hasSum
    have h2 := Complex.hasSum_re h
    rw [show besselE ν x = ∑' k, besselC ν k * (1 / 4 * (x : ℂ) ^ 2) ^ k from rfl]
    refine h2.congr_fun fun k => ?_
    rw [hc, ofReal_re]
  have him : besselE ν x = ((besselE ν x).re : ℂ) := by
    rw [besselE]; simp only [hc]; rw [← ofReal_tsum, ofReal_re]
  have htail : HasSum (fun j => (-1) ^ j * t (j + N)) ((-1) ^ N * ((besselE ν x).re - ∑ k ∈ Finset.range N, (-1) ^ k * t k)) := by
    have h := ((hasSum_nat_add_iff' N).2 hs).mul_left ((-1) ^ N)
    refine h.congr_fun fun j => ?_
    have : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    rw [pow_add]; linear_combination -((-1) ^ j * t (j + N)) * this
  obtain ⟨h1, h2⟩ := alternating_tail_mem (fun j => (hpos _).le) hanti htail
  rw [zero_add] at h2
  refine ⟨(-1) ^ N * ((besselE ν x).re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) / t N, ⟨div_nonneg h1 (hpos N).le, (div_le_one (hpos N)).2 h2⟩, ?_⟩
  have hsq : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  have hE : ∑ k ∈ Finset.range N, (-1) ^ k * t k + (-1) ^ N * ((besselE ν x).re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) / t N *
      ((-1) ^ N * t N) = (besselE ν x).re := by
    have := (hpos N).ne'
    field_simp
    linear_combination ((besselE ν x).re - ∑ k ∈ Finset.range N, (-1) ^ k * t k) * hsq
  rw [hE, besselJ_eq_mul_besselE, him, ofReal_mul, ofReal_cpow (by positivity)]
  push_cast; rfl

/-- `ψ(k + 1) + ψ(n + k + 1) = H_k + H_{n+k} − 2γ`. -/
noncomputable def digammaPair (n k : ℕ) : ℝ := harmonic k + harmonic (n + k) - 2 * Real.eulerMascheroniConstant

theorem digamma_add_digamma (n k : ℕ) : digamma (k + 1) + digamma ((n + k : ℕ) + 1) = (digammaPair n k : ℂ) := by
  rw [Complex.digamma_nat_add_one, Complex.digamma_nat_add_one, digammaPair]; push_cast; ring

theorem digammaPair_bounds (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 < digammaPair n k ∧ digammaPair n (k + 1) ≤ 5 / 2 * digammaPair n k ∧
    0 ≤ digammaPair n (k + 1) := by
  have h1 (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) ≤ harmonic m := by
    have h : harmonic 1 ≤ harmonic m := by
      unfold harmonic
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hm) fun _ _ _ => by positivity
    have h' : (harmonic 1 : ℚ) = 1 := by simp [harmonic]
    rw [h'] at h; exact_mod_cast h
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hs (m : ℕ) (hm : 1 ≤ m) : (harmonic (m + 1) : ℝ) ≤ harmonic m + 1 / 2 := by
    rw [harmonic_succ]; push_cast
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : ((m : ℝ) + 1)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have a := h1 k hk
  have b := h1 (n + k) (by omega)
  have c := hs k hk
  have d := hs (n + k) (by omega)
  have a' := h1 (k + 1) (by omega)
  have b' := h1 (n + (k + 1)) (by omega)
  simp only [digammaPair]
  rw [← add_assoc] at *
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The series in 10.8.1 (`u = −¼z²`) and 10.31.1 (`u = ¼z²`): tail after `N ≥ 1` terms. -/
theorem digammaSeries_tail (n : ℕ) (u : ℂ) {N : ℕ} (hN : 1 ≤ N) (hr : 5 / 2 * (‖u‖ / ((N + 1) * (n + N + 1))) < 1) :
    ‖∑' k : ℕ, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * u ^ k / (k ! * (n + k) !) -
        ∑ k ∈ Finset.range N, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * u ^ k / (k ! * (n + k) !)‖ ≤
      digammaPair n N * ‖u‖ ^ N / (N ! * (n + N) !) / (1 - 5 / 2 * (‖u‖ / ((N + 1) * (n + N + 1)))) := by
  have hnorm (k : ℕ) (hk : 1 ≤ k) : ‖(digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * u ^ k / (k ! * (n + k) !)‖ =
      digammaPair n k * ‖u‖ ^ k / (k ! * (n + k) !) := by
    rw [digamma_add_digamma, norm_div, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (digammaPair_bounds n hk).1.le,
      norm_natCast, norm_natCast]
  have h := (norm_tsum_sub_sum_le (a := fun k : ℕ => (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * u ^ k / (k ! * (n + k) !)) (N := N)
    (by positivity) hr fun k hk => ?_).2
  · rwa [hnorm N hN] at h
  · have hk1 := hN.trans hk
    obtain ⟨p0, p1, -⟩ := digammaPair_bounds n hk1
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    rw [hnorm k hk1, hnorm (k + 1) (by omega), show n + (k + 1) = n + k + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (n + k)]
    push_cast
    calc digammaPair n (k + 1) * ‖u‖ ^ (k + 1) / ((k + 1) * k ! * ((n + k + 1) * (n + k) !))
        ≤ 5 / 2 * digammaPair n k * ‖u‖ ^ (k + 1) / ((k + 1) * k ! * ((n + k + 1) * (n + k) !)) := by gcongr
      _ = 5 / 2 * (‖u‖ / ((k + 1) * (n + k + 1))) * (digammaPair n k * ‖u‖ ^ k / (k ! * (n + k) !)) := by
          rw [pow_succ]; field_simp
      _ ≤ 5 / 2 * (‖u‖ / ((N + 1) * (n + N + 1))) * (digammaPair n k * ‖u‖ ^ k / (k ! * (n + k) !)) := by gcongr

/-! ### (i) `I_ν(x)` for large `x` -/

/-- `I_ν(x) + (sin(νπ)/π)K_ν(x) = e^x/(2πx)^{½}(∑_{k<ℓ}(−1)^ka_k(ν)/x^k + ρ)`, `|ρ| ≤ 2|a_ℓ(ν)|χ(ℓ)x^{−ℓ}e^{|ν²−¼|χ(1)/x}`, every real `ν`, `x > 0`. -/
theorem besselIr_asymptotic (ν : ℝ) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ ρ : ℝ,
    |ρ| ≤ 2 * |hankelAr ν ℓ| * (olverChi ℓ / x ^ ℓ) * Real.exp (|ν ^ 2 - 1 / 4| * (olverChi 1 / x)) ∧
    besselIr ν x + Real.sin (ν * π) / π * besselKr ν x =
      Real.exp x / √(2 * π * x) * (∑ k ∈ Finset.range ℓ, (-1) ^ k * hankelAr ν k / x ^ k + ρ) := by
  have hp := Real.pi_pos
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set w : ℂ := (Real.log x : ℂ) with hw
  have hew : cexp w = x := by rw [hw, ← ofReal_exp, Real.exp_log hx]
  have hwlog : w = log x := by rw [hw, ofReal_log hx.le]
  set B := 2 * |hankelAr ν ℓ| * (olverChi ℓ / x ^ ℓ) * Real.exp (|ν ^ 2 - 1 / 4| * (olverChi 1 / x))
  -- the remainder at `ph = ±π`
  have hR (s : ℝ) (hs : |s| = π) : ‖besselKRem ν ℓ (w + s * I)‖ ≤ B := by
    have him : (w + s * I).im = s := by rw [add_im, hw, ofReal_im, im_ofReal_mul, I_im]; ring
    have hn : ‖cexp (w + s * I)‖ = x := by
      rw [Complex.exp_add, norm_mul, hew, norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_of_nonneg hx.le]
    obtain ⟨P, hP⟩ := (dlmf_10_40_12 (w + s * I)).2.1 (by rw [him, hs]; linarith) (by rw [him, hs])
    have hP' (m : ℕ) (hm : 1 ≤ m) : olverVar P.γ m ≤ olverChi m / x ^ m := by
      have := hP m hm
      rwa [hn, Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv] at this
    have h1 := hP' 1 le_rfl
    rw [Nat.cast_one, pow_one] at h1
    refine (dlmf_10_40_11 (ν : ℂ) hℓ P).trans ?_
    have e1 : ‖hankelA (ν : ℂ) ℓ‖ = |hankelAr ν ℓ| := by rw [← hankelAr_ofReal, norm_real, Real.norm_eq_abs]
    have e2 : ‖(ν : ℂ) ^ 2 - 1 / 4‖ = |ν ^ 2 - 1 / 4| := by
      rw [show (ν : ℂ) ^ 2 - 1 / 4 = ((ν ^ 2 - 1 / 4 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs]
    rw [e1, e2]
    have h0 := olverVar_nonneg P.γ ℓ
    have h2 := hP' ℓ hℓ
    have h3 := h0.trans h2
    change _ ≤ 2 * |hankelAr ν ℓ| * (olverChi ℓ / x ^ ℓ) * Real.exp (|ν ^ 2 - 1 / 4| * (olverChi 1 / x))
    gcongr
  obtain ⟨h1, h2⟩ := dlmf_10_40_iii_I ν ℓ w
  set S : ℂ := ∑ k ∈ Finset.range ℓ, (-1) ^ k * hankelA ν k * cexp (-(k : ℂ) * w)
  set Rm := besselKRem ν ℓ (w - π * I)
  set Rp := besselKRem ν ℓ (w + π * I)
  have hRp : ‖Rp‖ ≤ B := hR π (abs_of_pos hp)
  have hRm : ‖Rm‖ ≤ B := by
    have := hR (-π) (by rw [abs_neg, abs_of_pos hp])
    rwa [show w + ((-π : ℝ) : ℂ) * I = w - π * I by push_cast; ring] at this
  have hK := dlmf_10_40_10 (ν : ℂ) ℓ w
  -- the average of the two forms
  have hpre : ((1 / √(2 * π) : ℝ) : ℂ) * cexp (-(w / 2)) * cexp (-cexp w) *
      (∑ k ∈ Finset.range ℓ, hankelA ν k * cexp (-(k : ℂ) * w) + besselKRem ν ℓ w) = besselKL ν w / π := by
    rw [hK, besselKPre, ← sqrt_pi_div_two_div_pi]; ring
  have hsin : cexp (ν * π * I) - cexp (-(ν * π * I)) = 2 * I * Complex.sin (ν * π) := by
    rw [Complex.sin, show -(ν * π : ℂ) * I = -(ν * π * I) by ring]
    linear_combination (cexp (ν * π * I) - cexp (-(ν * π * I))) * I_sq
  have hc : besselIL ν w + Complex.sin (ν * π) / π * besselKL ν w = besselIPre w * (S + (Rm + Rp) / 2) := by
    rw [mul_assoc (I * cexp (ν * π * I)), hpre] at h1
    rw [mul_assoc (I * cexp (-(ν * π * I))), hpre] at h2
    linear_combination (h1 + h2) / 2 + I * besselKL ν w / (2 * π) * hsin + Complex.sin (ν * π) / π * besselKL ν w * I_sq
  have hI : besselIPre w = ((Real.exp x / √(2 * π * x) : ℝ) : ℂ) := by
    have e : cexp (-(w / 2)) = (((√x)⁻¹ : ℝ) : ℂ) := by
      rw [show -(w / 2) = ((Real.log x * -(1 / 2) : ℝ) : ℂ) by rw [hw]; push_cast; ring, ← ofReal_exp, ← Real.rpow_def_of_pos hx,
        Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
    rw [besselIPre, hew, e, ← ofReal_exp, Real.sqrt_mul (by positivity) x]
    push_cast; field_simp
  have hS : S = ((∑ k ∈ Finset.range ℓ, (-1) ^ k * hankelAr ν k / x ^ k : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hankelAr_ofReal, neg_mul, Complex.exp_neg, Complex.exp_natCast_mul, hew]; push_cast; ring
  rw [hwlog, besselIL_log _ hxc, besselKL_log _ hxc, ← besselIr_eq ν hx, ← besselKr_eq ν hx, ← hwlog, hI, hS] at hc
  refine ⟨((Rm + Rp) / 2).re, ?_, ?_⟩
  · refine (abs_re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    exact (norm_add_le _ _).trans (by linarith)
  · have h := congrArg re hc
    rw [show Complex.sin (ν * π) / π * (besselKr ν x : ℂ) = ((Real.sin (ν * π) / π * besselKr ν x : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_add, ofReal_re, re_ofReal_mul, add_re, ofReal_re] at h
    exact h

/-! ### (iv) Miller's algorithm -/

/-- Two solutions of `y_{n+1} = (2n/z)y_n ∓ y_{n−1}` with a constant nonzero cross product, `nw_n → 0`: then `g` dominates its past, and
`w` is recessive. The weights `b` of the normalizing condition may grow, as long as `w_{N+1}∑_{k≤N}|b_k| → 0`. -/
theorem miller_conditions_weights {w g b : ℕ → ℂ} {z δ : ℂ} (hg : ∀ n, 1 ≤ n → ‖g (n + 1)‖ ≥ 2 * n / ‖z‖ * ‖g n‖ - ‖g (n - 1)‖) (hz : z ≠ 0) (hδ : δ ≠ 0)
    (hcr : ∀ n, ‖w (n + 1) * g n - w n * g (n + 1)‖ = ‖δ‖) (hw0 : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 0))
    (hb : Tendsto (fun N : ℕ => ‖w (N + 1)‖ * ∑ k ∈ Finset.range (N + 1), ‖b k‖) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, g n ≠ 0) ∧ Tendsto (fun n => w n / g n) atTop (𝓝 0) ∧
      Tendsto (fun N => w (N + 1) / g (N + 1) * ∑ k ∈ Finset.range (N + 1), b k * g k) atTop (𝓝 0) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hδ' : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (3 / 2 * ‖z‖)
  have hstep (n : ℕ) (hn : n₀ + 1 ≤ n) : 3 * ‖g n‖ - ‖g (n - 1)‖ ≤ ‖g (n + 1)‖ := by
    refine le_trans ?_ (hg n (by omega))
    have h1 : (3 : ℝ) ≤ 2 * n / ‖z‖ := by
      rw [le_div_iff₀ hz']
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ ≤ n)
      linarith
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (g n))
    linarith
  -- some step does not decrease, otherwise `g` is bounded
  obtain ⟨m, hm, hmg⟩ : ∃ m, n₀ + 1 ≤ m ∧ ‖g (m - 1)‖ ≤ ‖g m‖ := by
    by_contra hcon
    push Not at hcon
    have hbd (j : ℕ) : ‖g (n₀ + j)‖ ≤ ‖g n₀‖ := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ((hcon (n₀ + (j + 1)) (by omega)).le).trans (by rwa [show n₀ + (j + 1) - 1 = n₀ + j by omega])
    have hlim : Tendsto (fun j : ℕ => (‖w (n₀ + j + 1)‖ + ‖w (n₀ + j)‖) * ‖g n₀‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => n₀ + j) atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_left j n₀) tendsto_id
      have h2 : Tendsto (fun j : ℕ => n₀ + j + 1) atTop atTop := tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
      simpa using ((hw0.comp h2).add (hw0.comp h1)).mul_const ‖g n₀‖
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hδ')).exists
    refine absurd hj (not_lt.2 ?_)
    rw [← hcr (n₀ + j)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbd j) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hbd (j + 1)) (norm_nonneg _))
  -- from there on it doubles
  have hdbl (j : ℕ) : ‖g (m + j - 1)‖ ≤ ‖g (m + j)‖ ∧ 2 * ‖g (m + j)‖ ≤ ‖g (m + j + 1)‖ := by
    induction j with
    | zero => exact ⟨hmg, by have := hstep m hm; simp only [add_zero]; linarith⟩
    | succ j ih =>
      have h1 : ‖g (m + (j + 1) - 1)‖ ≤ ‖g (m + (j + 1))‖ := by
        rw [show m + (j + 1) - 1 = m + j by omega, ← add_assoc]; linarith [ih.2, norm_nonneg (g (m + j))]
      exact ⟨h1, by have := hstep (m + (j + 1)) (by omega); linarith⟩
  have hgm1 : 0 < ‖g (m + 1)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h1 := (hdbl 0).2
    simp only [add_zero] at h1
    have h2 : ‖g m‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    have h3 := hcr m
    rw [norm_eq_zero.1 h2, norm_eq_zero.1 h.symm] at h3
    simp only [mul_zero, sub_zero, norm_zero] at h3
    exact hδ'.ne h3
  have hgrow (j : ℕ) : 2 ^ j * ‖g (m + 1)‖ ≤ ‖g (m + 1 + j)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hdbl (j + 1)).2
      rw [show m + (j + 1) + 1 = m + 1 + (j + 1) by ring, show m + (j + 1) = m + 1 + j by ring] at this
      rw [pow_succ]; linarith
  have hmono (j k : ℕ) (hjk : j ≤ k) : ‖g (m + 1 + j)‖ ≤ ‖g (m + 1 + k)‖ := by
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      refine ih.trans ?_
      have := (hdbl (k + 1)).2
      rw [show m + (k + 1) + 1 = m + 1 + (k + 1) by ring, show m + (k + 1) = m + 1 + k by ring] at this
      linarith [norm_nonneg (g (m + 1 + k))]
  have hpos (n : ℕ) (hn : m + 1 ≤ n) : ‖g (m + 1)‖ ≤ ‖g n‖ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hmono 0 j (Nat.zero_le _)
  -- `‖g k‖ ≤ C‖g n‖`, `k ≤ n`, `n > m`
  set C : ℝ := 1 + (∑ k ∈ Finset.range (m + 1), ‖g k‖) / ‖g (m + 1)‖
  have hC (n k : ℕ) (hn : m + 1 ≤ n) (hk : k ≤ n) : ‖g k‖ ≤ C * ‖g n‖ := by
    have hS : 0 ≤ (∑ k ∈ Finset.range (m + 1), ‖g k‖) / ‖g (m + 1)‖ := div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hgm1.le
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · have h1 : ‖g k‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖g k‖ :=
        Finset.single_le_sum (f := fun k => ‖g k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 h)
      calc ‖g k‖ ≤ (∑ k ∈ Finset.range (m + 1), ‖g k‖) / ‖g (m + 1)‖ * ‖g (m + 1)‖ := by rwa [div_mul_cancel₀ _ hgm1.ne']
        _ ≤ C * ‖g n‖ := by
          refine mul_le_mul (by simp only [C]; linarith) (hpos n hn) hgm1.le (by simp only [C]; linarith)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact (hmono j l (by omega)).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp only [C]; linarith))
  refine ⟨eventually_atTop.2 ⟨m + 1, fun n hn => norm_pos_iff.1 (hgm1.trans_le (hpos n hn))⟩, ?_, ?_⟩
  · refine squeeze_zero_norm' ?_ (by simpa using hw0.div_const ‖g (m + 1)‖)
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hgm1 (hpos n hn)
  · have hlim : Tendsto (fun N : ℕ => C * (‖w (N + 1)‖ * ∑ k ∈ Finset.range (N + 1), ‖b k‖)) atTop (𝓝 0) := by
      simpa using hb.const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    have hgN : 0 < ‖g (N + 1)‖ := hgm1.trans_le (hpos _ (by omega))
    have hsum : ‖∑ k ∈ Finset.range (N + 1), b k * g k‖ ≤ (∑ k ∈ Finset.range (N + 1), ‖b k‖) * (C * ‖g (N + 1)‖) := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun k hk => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _ _ (by omega) (by have := Finset.mem_range.1 hk; omega)) (norm_nonneg _)
    rw [norm_mul, norm_div]
    calc _ ≤ ‖w (N + 1)‖ / ‖g (N + 1)‖ * ((∑ k ∈ Finset.range (N + 1), ‖b k‖) * (C * ‖g (N + 1)‖)) := by gcongr
      _ = _ := by field_simp

/-- The case of bounded weights. -/
theorem miller_conditions {w g b : ℕ → ℂ} {z δ : ℂ} (hg : ∀ n, 1 ≤ n → ‖g (n + 1)‖ ≥ 2 * n / ‖z‖ * ‖g n‖ - ‖g (n - 1)‖) (hz : z ≠ 0) (hδ : δ ≠ 0)
    (hcr : ∀ n, ‖w (n + 1) * g n - w n * g (n + 1)‖ = ‖δ‖) (hw : Tendsto (fun n : ℕ => (n : ℝ) * ‖w n‖) atTop (𝓝 0)) (hb : ∀ n, ‖b n‖ ≤ 2) :
    (∀ᶠ n in atTop, g n ≠ 0) ∧ Tendsto (fun n => w n / g n) atTop (𝓝 0) ∧
      Tendsto (fun N => w (N + 1) / g (N + 1) * ∑ k ∈ Finset.range (N + 1), b k * g k) atTop (𝓝 0) := by
  refine miller_conditions_weights hg hz hδ hcr ?_ ?_
  · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn)
  · have hlim : Tendsto (fun N : ℕ => 2 * (((N + 1 : ℕ) : ℝ) * ‖w (N + 1)‖)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 hw).const_mul 2
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) hlim
    have : ∑ k ∈ Finset.range (N + 1), ‖b k‖ ≤ ((N + 1 : ℕ) : ℝ) * 2 :=
      (Finset.sum_le_card_nsmul _ _ 2 fun k _ => hb k).trans (by rw [Finset.card_range, nsmul_eq_mul])
    calc _ ≤ ‖w (N + 1)‖ * (((N + 1 : ℕ) : ℝ) * 2) := by gcongr
      _ = _ := by ring

/-- `nJ_n(z) → 0`. -/
theorem tendsto_natCast_mul_besselJ (z : ℂ) : Tendsto (fun n : ℕ => (n : ℝ) * ‖besselJ n z‖) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (‖1 / 2 * z‖)).const_mul (‖1 / 2 * z‖ * Real.exp |z.im|)
  rw [mul_zero] at h
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero (fun _ => by positivity) (fun n => ?_) h)
  have h1 := dlmf_10_14_4 (ν := ((n + 1 : ℕ) : ℝ)) (by have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) z
  rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial, ofReal_natCast] at h1
  have hf : (((n + 1)! : ℕ) : ℝ) = (n + 1) * n ! := by rw [Nat.factorial_succ]; push_cast; ring
  calc _ ≤ ((n + 1 : ℕ) : ℝ) * (‖1 / 2 * z‖ ^ (n + 1) * Real.exp |z.im| / (n + 1)!) := by gcongr
    _ = _ := by rw [hf, pow_succ]; push_cast; field_simp

/-- The coefficients of 10.6.1 (`σ = 1`) and 10.29.1 (`σ = −1`) in the form 3.6.3. -/
noncomputable def besselRecB (z : ℂ) (n : ℕ) : ℂ := 2 * n / z

theorem besselJ_isRec3 {z : ℂ} (hz : z ≠ 0) : IsRec3 (fun _ => 1) (besselRecB z) (fun _ => 1) (fun n => besselJ n z) ∧
    IsRec3 (fun _ => 1) (besselRecB z) (fun _ => 1) (fun n => besselY n z) := by
  constructor <;> intro n hn <;> simp only [besselRecB]
  · have h := besselJ_rec n hz
    rw [show ((n + 1 : ℕ) : ℂ) = n + 1 by push_cast; rfl, show ((n - 1 : ℕ) : ℂ) = n - 1 by push_cast [Nat.cast_sub hn]; rfl]
    linear_combination h
  · have h := besselY_rec n hz
    rw [show ((n + 1 : ℕ) : ℂ) = n + 1 by push_cast; rfl, show ((n - 1 : ℕ) : ℂ) = n - 1 by push_cast [Nat.cast_sub hn]; rfl]
    linear_combination h

/-- From the recurrence relation: `‖g_{n+1}‖ ≥ (2n/‖z‖)‖g_n‖ − ‖g_{n−1}‖`. -/
theorem norm_rec_ge {g c : ℕ → ℂ} {z : ℂ} (hc : ∀ n, ‖c n‖ = 1) (h : IsRec3 (fun _ => 1) (besselRecB z) c g) (n : ℕ) (hn : 1 ≤ n) :
    ‖g (n + 1)‖ ≥ 2 * n / ‖z‖ * ‖g n‖ - ‖g (n - 1)‖ := by
  have h1 := h n hn
  have e : besselRecB z n * g n = g (n + 1) + c n * g (n - 1) := by linear_combination -h1
  have h2 : ‖besselRecB z n * g n‖ = 2 * n / ‖z‖ * ‖g n‖ := by
    rw [norm_mul, besselRecB, norm_div, norm_mul, Complex.norm_ofNat, norm_natCast]
  have h3 := norm_add_le (g (n + 1)) (c n * g (n - 1))
  rw [← e, h2, norm_mul, hc, one_mul] at h3
  linarith

/-- The weights of 10.12.4: `J_0 + 2J_2 + 2J_4 + ⋯ = 1`. -/
def besselJWeight (n : ℕ) : ℂ := if n = 0 then 1 else if Even n then 2 else 0

theorem hasSum_besselJWeight (z : ℂ) : HasSum (fun n => besselJWeight n * besselJ n z) 1 := by
  set f : ℕ → ℂ := fun n => besselJWeight n * besselJ n z with hf
  have f0 : f 0 = besselJ 0 z := by simp [hf, besselJWeight]
  have fe (k : ℕ) : f (2 * (k + 1)) = 2 * besselJ (2 * (k + 1)) z := by
    have h1 : besselJWeight (2 * (k + 1)) = 2 := by
      rw [besselJWeight, ite_eq_right (by omega), ite_eq_left (even_two_mul _)]
    rw [hf]; dsimp only; rw [h1]; push_cast; rfl
  have fo (k : ℕ) : f (2 * k + 1) = 0 := by
    have h1 : besselJWeight (2 * k + 1) = 0 := by
      rw [besselJWeight, ite_eq_right (by omega), ite_eq_right (Nat.not_even_two_mul_add_one k)]
    rw [hf]; dsimp only; rw [h1, zero_mul]
  have h1 : HasSum (fun k : ℕ => f (2 * k)) 1 := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, mul_zero, f0]
    exact (dlmf_10_12_4 z).congr_fun fe
  have h2 : HasSum (fun k : ℕ => f (2 * k + 1)) 0 := hasSum_zero.congr_fun fo
  have h3 := h1.even_add_odd h2
  rwa [add_zero] at h3

theorem besselJ_isRecessive {z : ℂ} (hz : z ≠ 0) : IsRecessiveWrt (fun n : ℕ => besselJ n z) (fun n : ℕ => besselY n z) ∧
    Tendsto (fun N : ℕ => besselJ (N + 1 : ℕ) z / besselY (N + 1 : ℕ) z *
      ∑ k ∈ Finset.range (N + 1), besselJWeight k * besselY k z) atTop (𝓝 0) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨a, b, c⟩ := miller_conditions (w := fun n : ℕ => besselJ n z) (g := fun n : ℕ => besselY n z) (b := besselJWeight) (δ := 2 / (π * z))
    (norm_rec_ge (fun _ => norm_one) (besselJ_isRec3 hz).2) hz (div_ne_zero two_ne_zero (mul_ne_zero hπ hz))
    (fun n => by
      have h := dlmf_10_5_2_cross n hz
      push_cast
      rw [h]) (tendsto_natCast_mul_besselJ z)
    (fun n => by unfold besselJWeight; split_ifs <;> simp)
  exact ⟨⟨a, b⟩, c⟩

/-- **§10.74(iv)**: Miller's algorithm (backward recurrence from `y_{N+1} = 0`, `y_N = 1`) with the normalizing condition 10.12.4 converges to
`J_n(z)`, for every `n = 0, 1, 2, …` and every complex `z ≠ 0`. -/
theorem dlmf_10_74_iv_J {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    Tendsto (fun N => millerSumNorm (fun _ => 1) (besselRecB z) (fun _ => 1) besselJWeight N n) atTop (𝓝 (besselJ n z)) := by
  obtain ⟨h1, h2⟩ := besselJ_isRecessive hz
  refine dlmf_3_6_iii_miller_sum (fun _ _ => one_ne_zero) (fun _ _ => one_ne_zero) (besselJ_isRec3 hz).1 (fun h => ?_)
    (besselJ_isRec3 hz).2 h1 (hasSum_besselJWeight z) h2 n
  have hs := hasSum_besselJWeight z
  simp only [show ∀ n : ℕ, besselJ n z = 0 from fun n => congrFun h n, mul_zero] at hs
  exact one_ne_zero (hs.unique hasSum_zero)

theorem besselI_isRec3 {z : ℂ} (hz : z ≠ 0) : IsRec3 (fun _ => 1) (fun n => -besselRecB z n) (fun _ => -1) (fun n => besselI n z) ∧
    IsRec3 (fun _ => 1) (fun n => -besselRecB z n) (fun _ => -1) (fun n => (-1) ^ n * besselK n z) := by
  constructor <;> intro n hn <;> simp only [besselRecB]
  · have h := besselI_rec n hz
    rw [show ((n + 1 : ℕ) : ℂ) = n + 1 by push_cast; rfl, show ((n - 1 : ℕ) : ℂ) = n - 1 by push_cast [Nat.cast_sub hn]; rfl]
    linear_combination -h
  · have h := besselK_rec n hz
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show ((m + 1 + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) + 1 by push_cast; rfl, Nat.add_sub_cancel,
      show (m : ℂ) = ((m + 1 : ℕ) : ℂ) - 1 by push_cast; ring, pow_succ, pow_succ]
    linear_combination -(-1) ^ m * h

/-- The weights of 10.35.5: `e^{−z}(I_0 + 2I_1 + 2I_2 + ⋯) = 1`; without the factor `e^{−z}`. -/
def besselIWeight (n : ℕ) : ℂ := if n = 0 then 1 else 2

theorem hasSum_besselIWeight (z : ℂ) : HasSum (fun n => besselIWeight n * besselI n z) (cexp z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, besselIWeight, ite_true, one_mul, Nat.cast_zero]
  refine (dlmf_10_35_5 z).1.congr_fun fun k => ?_
  simp

theorem tendsto_natCast_mul_besselI (z : ℂ) : Tendsto (fun n : ℕ => (n : ℝ) * ‖besselI n z‖) atTop (𝓝 0) := by
  refine (tendsto_natCast_mul_besselJ (I * z)).congr fun n => ?_
  have : ‖besselJ n (I * z)‖ = ‖besselI n z‖ := by
    rw [besselJ_nat_eq, besselI_eq_mul_besselE, cpow_natCast, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, norm_mul, norm_mul, norm_I,
      one_mul]
  rw [this]

theorem besselI_isRecessive {z : ℂ} (hz : z ≠ 0) : IsRecessiveWrt (fun n : ℕ => besselI n z) (fun n : ℕ => (-1) ^ n * besselK n z) ∧
    Tendsto (fun N : ℕ => besselI (N + 1 : ℕ) z / ((-1) ^ (N + 1) * besselK (N + 1 : ℕ) z) *
      ∑ k ∈ Finset.range (N + 1), besselIWeight k * ((-1) ^ k * besselK k z)) atTop (𝓝 0) := by
  have hrec := norm_rec_ge (c := fun _ => 1) (z := -z) (g := fun n : ℕ => (-1) ^ n * besselK n z)
  obtain ⟨a, b, c⟩ := miller_conditions (w := fun n : ℕ => besselI n z) (g := fun n : ℕ => (-1) ^ n * besselK n z) (b := besselIWeight)
    (δ := 1 / z) (fun n hn => by
      have h1 := (besselI_isRec3 hz).2 n hn
      have e : besselRecB z n * ((-1) ^ n * besselK n z) = -((-1) ^ (n + 1) * besselK (n + 1 : ℕ) z) + (-1) ^ (n - 1) * besselK (n - 1 : ℕ) z := by
        linear_combination h1
      have h2 : ‖besselRecB z n * ((-1) ^ n * besselK n z)‖ = 2 * n / ‖z‖ * ‖(-1) ^ n * besselK n z‖ := by
        rw [norm_mul, besselRecB, norm_div, norm_mul, Complex.norm_ofNat, norm_natCast]
      have h3 := norm_add_le (-((-1) ^ (n + 1) * besselK (n + 1 : ℕ) z)) ((-1) ^ (n - 1) * besselK (n - 1 : ℕ) z)
      rw [← e, h2, norm_neg] at h3
      show ‖(-1) ^ (n + 1) * besselK (n + 1 : ℕ) z‖ ≥ _
      linarith) hz (one_div_ne_zero hz)
    (fun n => by
      have h := dlmf_10_28_2_cross n hz
      rw [← h, ← norm_neg]
      have e : -(besselI (n + 1 : ℕ) z * ((-1) ^ n * besselK n z) - besselI n z * ((-1) ^ (n + 1) * besselK (n + 1 : ℕ) z)) =
          -(-1) ^ n * (besselI n z * besselK (n + 1) z + besselI (n + 1) z * besselK n z) := by push_cast; ring
      rw [e, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]) (tendsto_natCast_mul_besselI z)
    (fun n => by unfold besselIWeight; split_ifs <;> simp)
  exact ⟨⟨a, b⟩, c⟩

/-- **§10.74(iv)** for `I_n(z)`: Miller's algorithm with the normalizing condition 10.35.5, for every `n = 0, 1, 2, …` and every complex
`z ≠ 0`. -/
theorem dlmf_10_74_iv_I {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    Tendsto (fun N => millerSumNorm (fun _ => 1) (fun n => -besselRecB z n) (fun _ => -1) (fun k => cexp (-z) * besselIWeight k) N n) atTop
      (𝓝 (besselI n z)) := by
  obtain ⟨h1, h2⟩ := besselI_isRecessive hz
  have hs : HasSum (fun k => cexp (-z) * besselIWeight k * besselI k z) 1 := by
    have h := (hasSum_besselIWeight z).mul_left (cexp (-z))
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h
    exact h.congr_fun fun k => by ring
  refine dlmf_3_6_iii_miller_sum (fun _ _ => one_ne_zero) (fun _ _ => neg_ne_zero.2 one_ne_zero) (besselI_isRec3 hz).1 (fun h => ?_)
    (besselI_isRec3 hz).2 h1 hs ?_ n
  · simp only [show ∀ n : ℕ, besselI n z = 0 from fun n => congrFun h n, mul_zero] at hs
    exact one_ne_zero (hs.unique hasSum_zero)
  · have h := h2.const_mul (cexp (-z))
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    simp only [mul_assoc (cexp (-z)), ← Finset.mul_sum]
    ring

end Azurite.DLMF
