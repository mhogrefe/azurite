/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Nemes

@[expose] public section

/-!
# DLMF §10.18(iii): the remainder of 10.18.18

"In (10.18.18) … if `−3/2 ≤ ν ≤ 3/2`, then the remainder after `n` terms does not exceed the `(n + 1)`th term in absolute value and is of
the same sign" (`dlmf_10_18_iii_theta` for `0 ≤ ν ≤ 3/2`, `dlmf_10_18_iii_theta_neg` for the whole range).

`θ_ν(x) − x + (½ν + ¼)π = −(x/π)∫₀^∞α(s)/(x² + s²)ds` (`bnTheta_repr`), where `α` has a constant sign: expanding `1/(x² + s²)` in powers of
`s²/x²` leaves a remainder of the sign of, and at most equal to, the next term (`stieltjes_even_bound`). The coefficients are those of
10.18.18 because an asymptotic expansion is unique. The orders `0, ½, 1, 3/2` follow by continuity in `ν`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Stieltjes integrals of a nonnegative weight -/

/-- If `0 ≤ β(s) ≤ Ce^{−s}`, `m_k = ∫₀^∞s^{2k}β`, then `x∫₀^∞β(s)/(x² + s²)ds = ∑_{k<N}(−1)^km_k/x^{2k+1} + ϑ(−1)^Nm_N/x^{2N+1}`,
`0 ≤ ϑ ≤ 1`. -/
theorem stieltjes_even_bound {β : ℝ → ℝ} (h0 : ∀ s, 0 < s → 0 ≤ β s) (hc : ContinuousOn β (Ioi 0)) {C : ℝ}
    (hC : ∀ s, 0 < s → β s ≤ C * Real.exp (-s)) {x : ℝ} (hx : 0 < x) (N : ℕ) : ∃ ϑ ∈ Icc (0 : ℝ) 1,
    x * ∫ s in Ioi (0 : ℝ), β s / (x ^ 2 + s ^ 2) = ∑ k ∈ Finset.range N, (-1) ^ k * (∫ s in Ioi (0 : ℝ), s ^ (2 * k) * β s) / x ^ (2 * k + 1) +
      ϑ * ((-1) ^ N * (∫ s in Ioi (0 : ℝ), s ^ (2 * N) * β s) / x ^ (2 * N + 1)) := by
  have hm (k : ℕ) : IntegrableOn (fun s : ℝ => s ^ (2 * k) * β s) (Ioi 0) := by
    refine ((nemes_integrableOn_pow_mul_exp (2 * k)).const_mul C).mono'
      (((continuous_pow _).continuousOn.mul hc).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs0.le _) (h0 s hs0))]
    calc s ^ (2 * k) * β s ≤ s ^ (2 * k) * (C * Real.exp (-s)) := by gcongr; exact hC s hs0
      _ = _ := by ring
  have hR : IntegrableOn (fun s : ℝ => s ^ (2 * N) * β s / (x ^ 2 + s ^ 2)) (Ioi 0) := by
    refine ((hm N).div_const (x ^ 2)).mono' ((((continuous_pow _).continuousOn.mul hc).div (by fun_prop)
      fun s _ => by positivity).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hn := mul_nonneg (pow_nonneg (le_of_lt hs) (2 * N)) (h0 s hs)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hn (by positivity) (le_add_of_nonneg_right (sq_nonneg s))
  set R := ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * β s / (x ^ 2 + s ^ 2) with hRdef
  set M := ∫ s in Ioi (0 : ℝ), s ^ (2 * N) * β s with hMdef
  have hR0 : 0 ≤ R := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hs) _) (h0 s hs)) (by positivity)
  have hR1 : R * x ^ 2 ≤ M := by
    rw [← le_div_iff₀ (by positivity), hMdef, ← integral_div]
    refine setIntegral_mono_on hR ((hm N).div_const _) measurableSet_Ioi fun s hs => ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (le_of_lt hs) _) (h0 s hs)) (by positivity) (le_add_of_nonneg_right (sq_nonneg s))
  have hexp : x * ∫ s in Ioi (0 : ℝ), β s / (x ^ 2 + s ^ 2) =
      ∑ k ∈ Finset.range N, (-1) ^ k * (∫ s in Ioi (0 : ℝ), s ^ (2 * k) * β s) / x ^ (2 * k + 1) + (-1) ^ N * R * x / x ^ (2 * N) := by
    have hpt : ∀ s : ℝ, β s / (x ^ 2 + s ^ 2) = ∑ k ∈ Finset.range N, (-1) ^ k / x ^ (2 * k + 2) * (s ^ (2 * k) * β s) +
        (-1) ^ N / x ^ (2 * N) * (s ^ (2 * N) * β s / (x ^ 2 + s ^ 2)) := fun s => by
      rw [div_eq_mul_one_div, inv_sq_add_sq_expand hx s N, mul_add, Finset.mul_sum]
      have hd : 0 < x ^ 2 + s ^ 2 := by positivity
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · field_simp
    simp_rw [hpt]
    rw [integral_add (integrable_finsetSum _ fun k _ => (hm k).const_mul _) (hR.const_mul _),
      integral_finsetSum _ fun k _ => (hm k).const_mul _, integral_const_mul, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, show 2 * k + 2 = 2 * k + 1 + 1 by ring, pow_succ x (2 * k + 1)]
      field_simp
    · ring
  have hM0 : 0 ≤ M := le_trans (by positivity) hR1
  rw [hexp]
  rcases hM0.eq_or_lt with h | h
  · have hR00 : R = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (by positivity : 0 < x ^ 2)) hR0
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hR00]; simp⟩
  · refine ⟨R * x ^ 2 / M, ⟨by positivity, (div_le_one h).2 hR1⟩, ?_⟩
    congr 1
    rw [pow_succ]; field_simp; ring

/-! ### The weight `α` -/

section

variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 3 / 2) (hint : ν ≠ 1) (hhalf : ν ≠ 1 / 2)
include h0 h1 hhalf

/-- `α` has the sign of `cos νπ`. -/
theorem exists_bnAlpha_sign : ∃ ε : ℝ, ∀ s, 0 < s → 0 ≤ ε * bnAlpha ν s ∧ bnAlpha ν s = ε * (ε * bnAlpha ν s) := by
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne hhalf with h | h
  · refine ⟨1, fun s hs => ⟨?_, by ring⟩⟩
    have hc : 0 < Real.cos (ν * π) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have hK := besselKr_pos ν hs
    rw [one_mul, bnAlpha, arg_nonneg_iff]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
    positivity
  · refine ⟨-1, fun s hs => ⟨?_, by ring⟩⟩
    have hc : Real.cos (ν * π) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    have hK := besselKr_pos ν hs
    have : bnAlpha ν s < 0 := by
      rw [bnAlpha, arg_neg_iff]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero, zero_add]
      exact mul_neg_of_neg_of_pos hc hK
    linarith

include hint

theorem continuousOn_bnAlpha : ContinuousOn (bnAlpha ν) (Ioi 0) := by
  have hπ := Real.pi_pos
  refine ContinuousOn.congr (f := fun s => arg (besselKN ν (Real.log s + π * I))) (fun s hs => ?_) fun s hs => bnAlpha_eq h0 h1 hint hs
  have hsl : besselKN ν (Real.log s + π * I) ∈ slitPlane := besselKN_mem_slitPlane h0 h1 hint hhalf (by simp [abs_of_pos hπ])
  refine ((continuousAt_arg hsl).comp (f := fun s : ℝ => besselKN ν (Real.log s + π * I)) ?_).continuousWithinAt
  exact (continuous_besselKN ν).continuousAt.comp ((continuous_ofReal.continuousAt.comp (Real.continuousAt_log (ne_of_gt hs))).add continuousAt_const)

omit h0 h1 hint hhalf in
theorem abs_arctan_le (y : ℝ) : |Real.arctan y| ≤ |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 h), abs_of_nonneg h]; exact Real.arctan_le_self h
  · have h1 := Real.arctan_nonneg.2 (neg_nonneg.2 h)
    have := Real.arctan_le_self (neg_nonneg.2 h)
    rw [Real.arctan_neg] at this h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h]; exact this

omit h0 h1 hint hhalf in
theorem exists_bnAlpha_le (ν : ℝ) : ∃ C : ℝ, ∀ s, 0 < s → |bnAlpha ν s| ≤ C * Real.exp (-s) := by
  have hπ := Real.pi_pos
  obtain ⟨hI, hK⟩ := tendsto_besselIr_besselKr_atTop ν
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hI.eventually_ge_atTop 1).and ((hK.eventually_le_const one_pos).and
    ((tendsto_besselKr_scaled ν).eventually_le_const one_lt_two)))
  set S₁ := max S 1
  refine ⟨max (π * Real.exp S₁) (2 / √(2 / π)), fun s hs => ?_⟩
  have he := Real.exp_pos (-s)
  rcases le_total S₁ s with h | h
  · obtain ⟨a, b, c⟩ := hS s ((le_max_left _ _).trans h)
    have hs1 : 1 ≤ s := (le_max_right _ _).trans h
    have hKp := besselKr_pos ν hs
    set p := π * besselIr ν s + Real.sin (ν * π) * besselKr ν s with hp
    set q := Real.cos (ν * π) * besselKr ν s with hq
    have hp1 : 1 ≤ p := by
      have h3 : -1 ≤ Real.sin (ν * π) * besselKr ν s := by nlinarith [Real.neg_one_le_sin (ν * π)]
      have h4 : 3 ≤ π * besselIr ν s := by nlinarith [Real.pi_gt_three]
      linarith
    have hre : ((p : ℂ) + (q : ℂ) * I).re = p := by simp
    have him : ((p : ℂ) + (q : ℂ) * I).im = q := by simp
    have e : bnAlpha ν s = Real.arctan (q / p) := by
      rw [bnAlpha, ← hp, ← hq]
      have ha : |arg ((p : ℂ) + (q : ℂ) * I)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; linarith))
      rw [← Real.arctan_tan (abs_lt.1 ha).1 (abs_lt.1 ha).2, Complex.tan_arg, hre, him]
    have hq1 : |q| ≤ besselKr ν s := by
      rw [hq, abs_mul, abs_of_pos hKp]; exact mul_le_of_le_one_left hKp.le (Real.abs_cos_le_one _)
    have hKe : besselKr ν s ≤ 2 / √(2 / π) * Real.exp (-s) := by
      have hsq : 1 ≤ √s := Real.one_le_sqrt.2 hs1
      have hd : 0 < √(2 / π) := by positivity
      have : √(2 / π) * Real.exp s * besselKr ν s ≤ 2 := by
        refine le_trans ?_ c
        have : √(2 / π) * 1 * Real.exp s * besselKr ν s ≤ √(2 / π) * √s * Real.exp s * besselKr ν s := by gcongr
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]; linarith
    calc |bnAlpha ν s| ≤ |q / p| := by rw [e]; exact abs_arctan_le _
      _ ≤ |q| := by rw [abs_div, abs_of_pos (by linarith : 0 < p)]; exact div_le_self (abs_nonneg _) hp1
      _ ≤ 2 / √(2 / π) * Real.exp (-s) := hq1.trans hKe
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · calc |bnAlpha ν s| ≤ π := abs_arg_le_pi _
      _ ≤ π * Real.exp S₁ * Real.exp (-s) := by
          rw [mul_assoc, ← Real.exp_add]; exact le_mul_of_one_le_right hπ.le (Real.one_le_exp (by linarith))
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- The remainder claim for generic `ν`. -/
theorem besselTheta_bound_generic : ∀ N : ℕ, ∀ {x : ℝ}, 0 < x → ∃ ϑ ∈ Icc (0 : ℝ) 1,
    besselTheta ν x = x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, besselThetaCoeff ν k / x ^ (2 * k + 1) +
      ϑ * (besselThetaCoeff ν N / x ^ (2 * N + 1)) := by
  have hπ := Real.pi_pos
  obtain ⟨ε, hε⟩ := exists_bnAlpha_sign h0 h1 hhalf
  obtain ⟨C, hC⟩ := exists_bnAlpha_le ν
  set β : ℝ → ℝ := fun s => ε * bnAlpha ν s with hβ
  set t : ℕ → ℝ := fun k => -(ε / π) * ((-1) ^ k * ∫ s in Ioi (0 : ℝ), s ^ (2 * k) * β s) with ht
  have main : ∀ N : ℕ, ∀ x : ℝ, 0 < x → ∃ ϑ ∈ Icc (0 : ℝ) 1,
      besselTheta ν x = x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, t k / x ^ (2 * k + 1) + ϑ * (t N / x ^ (2 * N + 1)) := fun N x hx => by
    obtain ⟨ϑ, hϑ, h⟩ := stieltjes_even_bound (β := β) (C := |ε| * C) (fun s hs => (hε s hs).1)
      (continuousOn_const.mul (continuousOn_bnAlpha h0 h1 hint hhalf)) (fun s hs => by
        calc β s ≤ |ε * bnAlpha ν s| := le_abs_self _
          _ ≤ |ε| * (C * Real.exp (-s)) := by rw [abs_mul]; gcongr; exact hC s hs
          _ = _ := by ring) hx N
    refine ⟨ϑ, hϑ, ?_⟩
    have hr := bnTheta_repr h0 h1 hint hhalf hx
    have e : ∫ s in Ioi (0 : ℝ), bnAlpha ν s / (x ^ 2 + s ^ 2) = ε * ∫ s in Ioi (0 : ℝ), β s / (x ^ 2 + s ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [← mul_div_assoc, ← (hε s hs).2]
    rw [e] at hr
    have hs : ∑ k ∈ Finset.range N, t k / x ^ (2 * k + 1) =
        -(ε / π) * ∑ k ∈ Finset.range N, (-1) ^ k * (∫ s in Ioi (0 : ℝ), s ^ (2 * k) * β s) / x ^ (2 * k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [ht]; ring
    rw [hs]; simp only [ht]
    linear_combination hr - (ε / π) * h
  -- the coefficients
  have hcoef : ∀ k, t k = besselThetaCoeff ν k := fun k => by
    obtain ⟨C', R, hR, hb⟩ := dlmf_10_18_18 h0.le (k + 1)
    refine sub_eq_zero.1 (odd_coeffs_eq_zero (k + 1) (fun j => t j - besselThetaCoeff ν j) (C' + |t (k + 1)|) R (by linarith) (fun x hx => ?_)
      k (Nat.lt_succ_self k))
    have hx0 : 0 < x := by linarith
    obtain ⟨ϑ, hϑ, h⟩ := main (k + 1) x hx0
    have h2 := hb x hx
    have e : ∑ j ∈ Finset.range (k + 1), (t j - besselThetaCoeff ν j) / x ^ (2 * j + 1) =
        (besselTheta ν x - (x - (ν / 2 + 1 / 4) * π + ∑ j ∈ Finset.range (k + 1), besselThetaCoeff ν j / x ^ (2 * j + 1))) -
          ϑ * (t (k + 1) / x ^ (2 * (k + 1) + 1)) := by
      simp only [sub_div, Finset.sum_sub_distrib]; linear_combination -h
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [add_div]
    refine add_le_add h2 ?_
    rw [abs_mul, abs_div, abs_of_nonneg hϑ.1, abs_of_pos (by positivity : 0 < x ^ (2 * (k + 1) + 1))]
    exact mul_le_of_le_one_left (by positivity) hϑ.2
  intro N x hx
  simp only [hcoef] at main
  exact main N x hx

end

/-! ### All `ν` -/

theorem continuous_besselThetaA (k : ℕ) : Continuous fun ν => besselThetaA ν k := by
  unfold besselThetaA besselM2CoeffR
  exact (continuous_finsetProd _ fun j _ => by fun_prop).div_const _

theorem continuous_besselThetaCoeff (k : ℕ) : Continuous fun ν => besselThetaCoeff ν k := by
  have h : ∀ s : ℕ, Continuous fun ν => recipCoeffR (besselThetaA ν) s := fun s => by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      have e : (fun ν => recipCoeffR (besselThetaA ν) s) = fun ν => (if s = 0 then 1 else 0) -
          ∑ k ∈ Finset.range s, besselThetaA ν (k + 1) * recipCoeffR (besselThetaA ν) (s - (k + 1)) := funext fun ν => by
        have := recipCoeffR_conv (besselThetaA_zero ν) s
        rw [Finset.sum_range_succ', besselThetaA_zero, one_mul, Nat.sub_zero] at this
        linarith
      rw [e]
      exact continuous_const.sub (continuous_finsetSum _ fun k hk => (continuous_besselThetaA _).mul
        (ih _ (by have := Finset.mem_range.1 hk; omega)))
  exact ((h (k + 1)).div_const _).neg

theorem exists_theta_iff {R T : ℝ} : (∃ ϑ ∈ Icc (0 : ℝ) 1, R = ϑ * T) ↔ min 0 T ≤ R ∧ R ≤ max 0 T := by
  constructor
  · rintro ⟨ϑ, ⟨a, b⟩, rfl⟩
    rcases le_total 0 T with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨mul_nonneg a h, mul_le_of_le_one_left h b⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos a h⟩
  · rintro ⟨a, b⟩
    rcases lt_trichotomy T 0 with h | h | h
    · rw [min_eq_right h.le] at a; rw [max_eq_left h.le] at b
      exact ⟨R / T, ⟨div_nonneg_of_nonpos b h.le, (div_le_one_of_neg h).2 a⟩, (div_mul_cancel₀ _ h.ne).symm⟩
    · rw [h, min_self] at a; rw [h, max_self] at b
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; exact le_antisymm b a⟩
    · rw [min_eq_left h.le] at a; rw [max_eq_right h.le] at b
      exact ⟨R / T, ⟨div_nonneg a h.le, (div_le_one h).2 b⟩, (div_mul_cancel₀ _ h.ne').symm⟩

/-- **DLMF §10.18(iii)**, remainder of 10.18.18, `0 ≤ ν ≤ 3/2`: for every number `N` of terms and every `x > 0`, the remainder is `ϑ` times the
next term, `0 ≤ ϑ ≤ 1`. -/
theorem dlmf_10_18_iii_theta {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 3 / 2) (N : ℕ) {x : ℝ} (hx : 0 < x) : ∃ ϑ ∈ Icc (0 : ℝ) 1,
    besselTheta ν x = x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, besselThetaCoeff ν k / x ^ (2 * k + 1) +
      ϑ * (besselThetaCoeff ν N / x ^ (2 * N + 1)) := by
  set R : ℝ → ℝ := fun ν => besselTheta ν x - (x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, besselThetaCoeff ν k / x ^ (2 * k + 1)) with hR
  set T : ℝ → ℝ := fun ν => besselThetaCoeff ν N / x ^ (2 * N + 1) with hT
  set G : Set ℝ := Ioo 0 (3 / 2) ∩ ({1, 1 / 2} : Set ℝ)ᶜ
  have hG : ν ∈ closure G := by
    have hd : Dense (({1, 1 / 2} : Set ℝ)ᶜ) := Set.Countable.dense_compl ℝ (((Set.finite_singleton _).insert _).countable)
    have h := closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure (s := Ioo (0 : ℝ) (3 / 2))
    rw [closure_Ioo (by norm_num)] at h
    exact h ⟨h0, h1⟩
  have : (𝓝[G] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hG
  have hGs : G ⊆ Ici 0 := fun μ hμ => hμ.1.1.le
  have hTc : Tendsto T (𝓝[G] ν) (𝓝 (T ν)) := (((continuous_besselThetaCoeff N).div_const _).tendsto ν).mono_left nhdsWithin_le_nhds
  have hθ : Tendsto (fun ν => besselTheta ν x) (𝓝[G] ν) (𝓝 (besselTheta ν x)) := by
    have h : ContinuousOn (fun μ => besselTheta μ x) (Ici 0) :=
      continuousOn_besselTheta₂.comp (f := fun μ : ℝ => (μ, x)) (by fun_prop) fun μ hμ => ⟨hμ, hx⟩
    exact (h ν h0).mono_left (nhdsWithin_mono _ hGs)
  have hRc : Tendsto R (𝓝[G] ν) (𝓝 (R ν)) := by
    have hs : Continuous fun ν => x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, besselThetaCoeff ν k / x ^ (2 * k + 1) :=
      (by fun_prop : Continuous fun ν : ℝ => x - (ν / 2 + 1 / 4) * π).add
        (continuous_finsetSum _ fun k _ => (continuous_besselThetaCoeff k).div_const _)
    exact hθ.sub ((hs.tendsto ν).mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ μ in 𝓝[G] ν, min 0 (T μ) ≤ R μ ∧ R μ ≤ max 0 (T μ) := by
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have hne := hμ.2
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
    obtain ⟨ϑ, hϑ, h⟩ := besselTheta_bound_generic hμ.1.1 hμ.1.2 hne.1 hne.2 N hx
    exact exists_theta_iff.1 ⟨ϑ, hϑ, by simp only [hR, hT]; linear_combination h⟩
  obtain ⟨ϑ, hϑ, h⟩ := exists_theta_iff.2 ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.min hTc) hRc (hev.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hRc (tendsto_const_nhds.max hTc) (hev.mono fun _ h => h.2)⟩
  exact ⟨ϑ, hϑ, by simp only [hR, hT] at h; linear_combination h⟩

/-- The phase of `J_ν + iY_ν` for `−3/2 ≤ ν ≤ 3/2`: `θ_ν`, and `θ_{−ν} + |ν|π` for `ν < 0` (10.4.6). -/
noncomputable def besselThetaS (ν x : ℝ) : ℝ := besselTheta |ν| x + (|ν| - ν) / 2 * π

theorem hankelH1_eq_besselThetaS (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    hankelH1 ν x = ((besselM ν x : ℝ) : ℂ) * cexp ((besselThetaS ν x : ℝ) * I) := by
  have hH (μ : ℝ) (hμ : 0 ≤ μ) : hankelH1 μ x = ((besselM μ x : ℝ) : ℂ) * cexp ((besselTheta μ x : ℝ) * I) := by
    obtain ⟨j, y⟩ := dlmf_10_18_4 hμ hx
    rw [hankelH1, j, y, exp_mul_I]; push_cast; ring
  rcases le_total 0 ν with h | h
  · rw [besselThetaS, abs_of_nonneg h, sub_self, zero_div, zero_mul, add_zero, hH ν h]
  · have h2 := dlmf_10_4_6_H1 ((-ν : ℝ) : ℂ) x
    rw [show -((-ν : ℝ) : ℂ) = ν by push_cast; ring] at h2
    have hM : besselM ν x = besselM (-ν) x := by
      rw [besselM_eq_norm ν hx, besselM_eq_norm (-ν) hx, h2, norm_mul,
        show ((-ν : ℝ) : ℂ) * π * I = ((-ν * π : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    rw [h2, hH (-ν) (by linarith), hM, besselThetaS, abs_of_nonpos h, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- **DLMF §10.18(iii)**, remainder of 10.18.18 in the whole range `−3/2 ≤ ν ≤ 3/2`. -/
theorem dlmf_10_18_iii_theta_neg {ν : ℝ} (h : |ν| ≤ 3 / 2) (N : ℕ) {x : ℝ} (hx : 0 < x) : ∃ ϑ ∈ Icc (0 : ℝ) 1,
    besselThetaS ν x = x - (ν / 2 + 1 / 4) * π + ∑ k ∈ Finset.range N, besselThetaCoeff ν k / x ^ (2 * k + 1) +
      ϑ * (besselThetaCoeff ν N / x ^ (2 * N + 1)) := by
  have hc (k : ℕ) : besselThetaCoeff |ν| k = besselThetaCoeff ν k := by
    have : besselThetaA |ν| = besselThetaA ν := funext fun k => by simp only [besselThetaA, besselM2CoeffR, sq_abs]
    rw [besselThetaCoeff, this, besselThetaCoeff]
  obtain ⟨ϑ, hϑ, e⟩ := dlmf_10_18_iii_theta (abs_nonneg ν) h N hx
  simp only [hc] at e
  exact ⟨ϑ, hϑ, by rw [besselThetaS]; linear_combination e⟩

end Azurite.DLMF
