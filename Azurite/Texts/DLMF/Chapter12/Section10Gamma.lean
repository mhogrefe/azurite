/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Upper
public import Azurite.Texts.DLMF.Chapter5.Section11RatioExp
public import Azurite.Texts.DLMF.Chapter5.Section11Shift

@[expose] public section

/-!
# DLMF 12.10.14–12.10.17, 12.10.28: the coefficients `γₛ` and the expansions of `g(μ)`, `ḡ(μ)`

* `pcfγ s` are the coefficients of `exp(∑ₖaₖx^k)`, `aₖ` those of 5.11.8 with `h = ½`; so 12.10.16 is the exponential of 5.11.8 (`dlmf_12_10_16`, `|ph z| ≤ π − δ`).
* `g = ½h(1 + pcfGr)` and `pcfGr μ ~ ∑γₛ/(½μ²)ˢ` give 12.10.14. Since `Bₖ(½) = 0` for odd `k`, `aₖ = 0` for even `k`, `1/pcfGr ~ ∑(−1)ˢγₛ/(½μ²)ˢ`, which gives 12.10.28.
-/

open Complex Set Filter Topology PowerSeries Asymptotics
open scoped Real

namespace Azurite.DLMF

theorem lnGammaShiftCoeff_half (n : ℕ) : ∃ q : ℚ, lnGammaShiftCoeff (1 / 2) n = q ∧ (Even n → q = 0) ∧
    (n ≠ 0 → q = (-1) ^ (n + 1) * (Polynomial.bernoulli (n + 1)).eval (1 / 2) / ((n + 1) * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [lnGammaShiftCoeff], fun _ => rfl, fun h => absurd rfl h⟩
  refine ⟨(-1) ^ (n + 1) * (Polynomial.bernoulli (n + 1)).eval (1 / 2) / ((n + 1) * n), ?_, fun he => ?_, fun _ => rfl⟩
  · rw [lnGammaShiftCoeff, ite_eq_right hn.ne', show (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2) by simp, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, eq_ratCast]
    push_cast; rfl
  · have h := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2)
    rw [show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num, (he.add_one).neg_one_pow] at h
    rw [show (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 by linarith]; simp

/-- **`γₛ`** of DLMF 12.10.16. -/
noncomputable def pcfγ (s : ℕ) : ℝ := (cSeriesExp (lnGammaShiftCoeff (1 / 2)) s).re

theorem pcfγ_eq (s : ℕ) : ((pcfγ s : ℝ) : ℂ) = cSeriesExp (lnGammaShiftCoeff (1 / 2)) s := by
  have h : ∀ s, ∃ x : ℝ, cSeriesExp (lnGammaShiftCoeff (1 / 2)) s = x := fun s => by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      rcases s with _ | s
      · exact ⟨1, by rw [cSeriesExp_zero, ofReal_one]⟩
      · choose! x hx using ih
        choose q hq _ _ using lnGammaShiftCoeff_half
        refine ⟨(∑ i ∈ Finset.range (s + 1), ((i + 1 : ℕ) : ℝ) * (q (i + 1) : ℝ) * x (s - i)) / (s + 1), ?_⟩
        rw [cSeriesExp_succ]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx (s - i) (by omega), hq]
  obtain ⟨x, hx⟩ := h s
  rw [pcfγ, hx, ofReal_re]

/-- **DLMF 12.10.16**: `Γ(½ + z) ~ √(2π)e^{−z}z^z∑γₛ/zˢ`, `|ph z| ≤ π − δ`; the factor `z^z = e^{z ln z}`. -/
theorem dlmf_12_10_16 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    IsAsympExpansionDLMF (closedSectorDLMF 0 (π - δ)) (fun z => Gamma (1 / 2 + z) / (√(2 * π) * cexp (-z) * z ^ z)) (fun s => ((pcfγ s : ℝ) : ℂ)) := by
  obtain ⟨h1, h2⟩ := dlmf_5_11_8 (1 / 2) hδ hδπ
  have h3 := (isAsympExpansionDLMF_iff.1 h2).cexp' (tendsto_inv_atInf _) (by simp [lnGammaShiftCoeff])
  rw [isAsympExpansionDLMF_iff, show (PowerSeries.mk fun s => ((pcfγ s : ℝ) : ℂ)) = expPS (lnGammaShiftCoeff (1 / 2)) by ext s; simp [expPS, pcfγ_eq]]
  refine h3.congr' ?_
  filter_upwards [eventually_shift_sector hδ (1 / 2)] with z hz
  obtain ⟨hz0, hz1, -, ha⟩ := hz
  have hs : z + 1 / 2 ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at ha; linarith, hz1⟩
  have e2 : ((√(2 * π) : ℝ) : ℂ) = cexp (1 / 2 * log (2 * π)) := by
    have hp : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log hp.le, show (1 / 2 : ℂ) * Real.log (2 * π) = ((Real.log (2 * π) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, ← Real.log_sqrt hp.le, Real.exp_log (Real.sqrt_pos.2 hp)]
  rw [add_comm (1 / 2) z, h1 z hs, e2, cpow_def_of_ne_zero hz0, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1; ring

/-- `pcfGr μ` and `1/pcfGr μ` in powers of `1/(½μ²)`. -/
theorem exists_pcfGr_series (n : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
    |pcfGr μ - ∑ s ∈ Finset.range n, pcfγ s / (1 / 2 * μ ^ 2) ^ s| ≤ C / (μ ^ 2) ^ n ∧
    |(pcfGr μ)⁻¹ - ∑ s ∈ Finset.range n, (-1) ^ s * pcfγ s / (1 / 2 * μ ^ 2) ^ s| ≤ C / (μ ^ 2) ^ n := by
  have hπ := Real.pi_pos
  have h1 := isAsympExpansionDLMF_iff.1 (dlmf_12_10_16 (δ := π / 2) (by positivity) (by linarith))
  -- the reciprocal
  have h2 : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) (fun z => z⁻¹) (fun z => (Gamma (1 / 2 + z) / (√(2 * π) * cexp (-z) * z ^ z))⁻¹)
      (PowerSeries.mk fun s => (((-1) ^ s * pcfγ s : ℝ) : ℂ)) := by
    have hy : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) (𝓝 0) := tendsto_inv_atInf _
    obtain ⟨-, h5⟩ := dlmf_5_11_8 (1 / 2) (δ := π / 2) (by positivity) (by linarith)
    have h6 : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) (fun z => z⁻¹) (fun z => -lnGammaShiftRem (1 / 2) z)
        (PowerSeries.mk fun s => (-1) ^ s * lnGammaShiftCoeff (1 / 2) s) := by
      have h7 := (isAsympExpansionDLMF_iff.1 h5).const_mul (-1)
      have e : PowerSeries.C (-1 : ℂ) * PowerSeries.mk (lnGammaShiftCoeff (1 / 2)) = PowerSeries.mk fun s => (-1) ^ s * lnGammaShiftCoeff (1 / 2) s := by
        ext s
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        obtain ⟨q, hq, hev, -⟩ := lnGammaShiftCoeff_half s
        rcases Nat.even_or_odd s with h | h
        · rw [hq, hev h]; simp
        · rw [h.neg_one_pow]
      rw [e] at h7
      exact h7.congr' (Eventually.of_forall fun z => neg_one_mul _)
    have h8 := h6.cexp' hy (by simp [lnGammaShiftCoeff])
    have h9 := (isAsympExpansionDLMF_iff.1 h5).cexp' hy (by simp [lnGammaShiftCoeff])
    have e : expPS (fun s => (-1) ^ s * lnGammaShiftCoeff (1 / 2) s) = PowerSeries.mk fun s => (((-1) ^ s * pcfγ s : ℝ) : ℂ) := by
      ext s; rw [expPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, cSeriesExp_rescale]; push_cast; rw [pcfγ_eq]
    rw [e] at h8
    refine h8.congr' ?_
    -- the two forms of the function agree
    filter_upwards [eventually_shift_sector (δ := π / 2) (by positivity) (1 / 2)] with z hz
    obtain ⟨hz0, hz1, -, ha⟩ := hz
    have hs : z + 1 / 2 ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos hπ] at ha; linarith, hz1⟩
    have hp : (0 : ℝ) < 2 * π := by positivity
    have e2 : ((√(2 * π) : ℝ) : ℂ) = cexp (1 / 2 * log (2 * π)) := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log hp.le, show (1 / 2 : ℂ) * Real.log (2 * π) = ((Real.log (2 * π) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_exp, ← Real.log_sqrt hp.le, Real.exp_log (Real.sqrt_pos.2 hp)]
    rw [add_comm (1 / 2) z, (dlmf_5_11_8 (1 / 2) (δ := π / 2) (by positivity) (by linarith)).1 z hs, e2, cpow_def_of_ne_zero hz0, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_neg]
    congr 1; ring
  -- `z = ½μ² → ∞`
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_abs_atTop_atTop.congr fun x => by simp
    · filter_upwards [eventually_gt_atTop 0] with x hx
      refine ⟨ofReal_ne_zero.2 hx.ne', ?_⟩
      rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, arg_ofReal_of_nonneg hx.le, abs_zero]; linarith
  have hreal {μ : ℝ} (hμ : 0 < μ) : Gamma (1 / 2 + ((1 / 2 * μ ^ 2 : ℝ) : ℂ)) / (√(2 * π) * cexp (-((1 / 2 * μ ^ 2 : ℝ) : ℂ)) * ((1 / 2 * μ ^ 2 : ℝ) : ℂ) ^ ((1 / 2 * μ ^ 2 : ℝ) : ℂ)) = (pcfGr μ : ℝ) := by
    have h0 : 0 ≤ 1 / 2 * μ ^ 2 := by positivity
    rw [show (1 / 2 + ((1 / 2 * μ ^ 2 : ℝ) : ℂ)) = ((1 / 2 + μ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, ← ofReal_neg, ← ofReal_exp, ← ofReal_cpow h0, pcfGr,
      show 1 / 2 * μ ^ 2 = μ ^ 2 / 2 by ring]
    push_cast; rfl
  have get {f : ℂ → ℂ} {F : ℝ → ℝ} {c : ℕ → ℝ} (hf : HasPowExpansion (Bornology.cobounded ℂ ⊓ 𝓟 (closedSectorDLMF 0 (π - π / 2))) (fun z => z⁻¹) f (PowerSeries.mk fun s => ((c s : ℝ) : ℂ)))
      (hF : ∀ μ, 0 < μ → f ((1 / 2 * μ ^ 2 : ℝ) : ℂ) = (F μ : ℝ)) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 →
      |F μ - ∑ s ∈ Finset.range n, c s / (1 / 2 * μ ^ 2) ^ s| ≤ C / (μ ^ 2) ^ n := by
    obtain ⟨C, hC⟩ := ((hf n).comp_tendsto hx).bound
    obtain ⟨X, hX⟩ := eventually_atTop.1 hC
    refine ⟨|C| * 2 ^ n, max 1 (2 * X), by positivity, le_max_left _ _, fun μ hμ hu => ?_⟩
    have hz0 : 0 < 1 / 2 * μ ^ 2 := by positivity
    have h := hX (1 / 2 * μ ^ 2) (by linarith [(le_max_right 1 (2 * X)).trans hu])
    simp only [Function.comp_apply] at h
    rw [hF μ hμ, eval_trunc_eq_sum] at h
    have e : ((F μ : ℝ) : ℂ) - ∑ i ∈ Finset.range n, PowerSeries.coeff i (PowerSeries.mk fun s => ((c s : ℝ) : ℂ)) * (((1 / 2 * μ ^ 2 : ℝ) : ℂ))⁻¹ ^ i =
        ((F μ - ∑ s ∈ Finset.range n, c s / (1 / 2 * μ ^ 2) ^ s : ℝ) : ℂ) := by
      push_cast; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [PowerSeries.coeff_mk, inv_pow, ← div_eq_mul_inv]
    rw [e, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz0.le] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans_eq ?_)
    rw [inv_pow, mul_pow, mul_inv, one_div, inv_pow, inv_inv]; ring
  obtain ⟨C₁, u₁, hC₁, hu₁, k1⟩ := get h1 fun μ hμ => hreal hμ
  obtain ⟨C₂, u₂, hC₂, hu₂, k2⟩ := get (F := fun μ => (pcfGr μ)⁻¹) h2 fun μ hμ => by rw [hreal hμ, ← ofReal_inv]
  refine ⟨C₁ + C₂, max u₁ u₂, by positivity, hu₁.trans (le_max_left _ _), fun μ hμ hu => ?_⟩
  have hP : 0 ≤ ((μ ^ 2) ^ n)⁻¹ := by positivity
  refine ⟨(k1 μ hμ ((le_max_left _ _).trans hu)).trans ?_, (k2 μ hμ ((le_max_right _ _).trans hu)).trans ?_⟩ <;> rw [div_eq_mul_inv, div_eq_mul_inv] <;>
    exact mul_le_mul_of_nonneg_right (by linarith) hP

/-! ### 12.10.17 -/

theorem bernoulli_half_values : (Polynomial.bernoulli 2).eval (1 / 2 : ℚ) = -1 / 12 ∧ (Polynomial.bernoulli 4).eval (1 / 2 : ℚ) = 7 / 240 := by
  have b3 : bernoulli 3 = 0 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact bernoulli'_three
  have b4 : bernoulli 4 = -1 / 30 := by rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; rw [bernoulli'_four]; norm_num
  have b2 : bernoulli 2 = 1 / 6 := by rw [bernoulli_two]; norm_num
  have b1 : bernoulli 1 = -1 / 2 := by rw [bernoulli_one]; norm_num
  constructor
  · simp [Polynomial.bernoulli, Finset.sum_range_succ, b1, b2, Nat.choose]; norm_num
  · simp [Polynomial.bernoulli, Finset.sum_range_succ, b1, b2, b3, b4, Nat.choose]; norm_num

/-- **DLMF 12.10.17**: `γ₀ = 1`, `γ₁ = −1/24`, `γ₂ = 1/1152`, `γ₃ = 1003/4 14720`, `γ₄ = −4027/398 13120`. -/
theorem dlmf_12_10_17 : pcfγ 0 = 1 ∧ pcfγ 1 = -1 / 24 ∧ pcfγ 2 = 1 / 1152 ∧ pcfγ 3 = 1003 / 414720 ∧ pcfγ 4 = -4027 / 39813120 := by
  obtain ⟨b2, b4⟩ := bernoulli_half_values
  have a1 : lnGammaShiftCoeff (1 / 2) 1 = -1 / 24 := by
    obtain ⟨q, hq, -, h⟩ := lnGammaShiftCoeff_half 1; rw [hq, h one_ne_zero, b2]; norm_num
  have a2 : lnGammaShiftCoeff (1 / 2) 2 = 0 := by obtain ⟨q, hq, h, -⟩ := lnGammaShiftCoeff_half 2; rw [hq, h (by decide)]; simp
  have a3 : lnGammaShiftCoeff (1 / 2) 3 = 7 / 2880 := by
    obtain ⟨q, hq, -, h⟩ := lnGammaShiftCoeff_half 3; rw [hq, h (by decide), b4]; norm_num
  have a4 : lnGammaShiftCoeff (1 / 2) 4 = 0 := by obtain ⟨q, hq, h, -⟩ := lnGammaShiftCoeff_half 4; rw [hq, h (by decide)]; simp
  have hγ := pcfγ_eq
  generalize lnGammaShiftCoeff (1 / 2) = A at *
  have c0 := cSeriesExp_zero A
  have c1 : cSeriesExp A 1 = -1 / 24 := by rw [cSeriesExp_one, a1]
  have c2 : cSeriesExp A 2 = 1 / 1152 := by
    rw [cSeriesExp_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, a1, a2, c0, c1]; norm_num
  have c3 : cSeriesExp A 3 = 1003 / 414720 := by
    rw [cSeriesExp_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, a1, a2, a3, c0, c1, c2]; norm_num
  have c4 : cSeriesExp A 4 = -4027 / 39813120 := by
    rw [cSeriesExp_succ]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub, a1, a2, a3, a4, c0, c1, c2, c3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine ofReal_injective ?_ <;> rw [hγ]
  · rw [c0]; simp
  · rw [c1]; push_cast; rfl
  · rw [c2]; push_cast; rfl
  · rw [c3]; push_cast; rfl
  · rw [c4]; push_cast; rfl

/-- **DLMF 12.10.14**: `g(μ) = h(μ)(1 + ½∑_{1≤s<n}γₛ/(½μ²)ˢ + O(μ^{−2n}))`. -/
theorem dlmf_12_10_14 {n : ℕ} (hn : 1 ≤ n) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∃ ρ : ℝ, |ρ| ≤ C / (μ ^ 2) ^ n ∧
    pcfg μ = pcfh μ * (1 + 1 / 2 * ∑ s ∈ Finset.Ico 1 n, pcfγ s / (1 / 2 * μ ^ 2) ^ s + ρ) := by
  obtain ⟨C, u₀, hC, -, h⟩ := exists_pcfGr_series n
  refine ⟨C, u₀, fun μ hμ hu => ⟨1 / 2 * (pcfGr μ - ∑ s ∈ Finset.range n, pcfγ s / (1 / 2 * μ ^ 2) ^ s), ?_, ?_⟩⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(h μ hμ hu).1, abs_nonneg (pcfGr μ - ∑ s ∈ Finset.range n, pcfγ s / (1 / 2 * μ ^ 2) ^ s)]
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, dlmf_12_10_17.1, pcfg]; ring

/-- **DLMF 12.10.28**: `ḡ(μ) = (1/(μ√2h(μ)))(1 + ½∑_{1≤s<n}(−1)ˢγₛ/(½μ²)ˢ + O(μ^{−2n}))`. -/
theorem dlmf_12_10_28 {n : ℕ} (hn : 1 ≤ n) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∃ ρ : ℝ, |ρ| ≤ C / (μ ^ 2) ^ n ∧
    pcfgb μ = 1 / (μ * √2 * pcfh μ) * (1 + 1 / 2 * ∑ s ∈ Finset.Ico 1 n, (-1) ^ s * pcfγ s / (1 / 2 * μ ^ 2) ^ s + ρ) := by
  obtain ⟨C, u₀, hC, -, h⟩ := exists_pcfGr_series n
  refine ⟨C, u₀, fun μ hμ hu => ⟨1 / 2 * ((pcfGr μ)⁻¹ - ∑ s ∈ Finset.range n, (-1) ^ s * pcfγ s / (1 / 2 * μ ^ 2) ^ s), ?_, ?_⟩⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(h μ hμ hu).2, abs_nonneg ((pcfGr μ)⁻¹ - ∑ s ∈ Finset.range n, (-1) ^ s * pcfγ s / (1 / 2 * μ ^ 2) ^ s)]
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, dlmf_12_10_17.1, pcfgb]; ring

end Azurite.DLMF
