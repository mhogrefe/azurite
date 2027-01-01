/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section3
public import Azurite.Texts.DLMF.Chapter5.Section4Zeros
public import Azurite.Texts.DLMF.Chapter5.Section6

@[expose] public section

/-!
# The zeros of `ψ` on the real line: enclosures from a residual

The real zeros of `ψ` (DLMF §5.4(iii), Table 5.4.1) are `x₀ = 1.4616…`, the minimum of `Γ` on
`(0, ∞)` (`psiZeroPos`, from `DLMF.dlmf_5_3_F1_min`: `1 < x₀ < 3/2`), and for `n ≥ 1` the zero
`xₙ = DLMF.psiZero n` in `(−n, −n + 1)`.  `psiZeroAt n` is `xₙ` for every `n`.

The facts behind `AzBigExpFloat.psiZeroPrecRound` are lower bounds of the slope of `ψ` that need no
derivative:

* `psiR_sub_ge_pos`: `1/a − 1/b ≤ ψ(b) − ψ(a)` for `0 < a ≤ b` (the first term of
  `ψ(b) − ψ(a) = ∑ (1/(a + k) − 1/(b + k))`);
* `psiR_sub_ge_neg`: `y − x ≤ ψ(y) − ψ(x)` for `x ≤ y` in `(−n, −n + 1)` (the term `k = n − 1`
  of the recurrence, where `x + k` and `y + k` lie in `(−1, 0)`).

So a point `x` with a small residual is near the zero: `|x₀ − x| ≤ 4 |ψ(x)|` for `0 < x ≤ 2`
(`abs_psiZeroAt_zero_sub_le`) and `|xₙ − x| ≤ |ψ(x)|` for `x` in `(−n, −n + 1)`
(`abs_psiZeroAt_sub_le`).

At such a point `Γ` is much closer to its extremum than the point is to the zero
(`gamma_near_extremum`, `gamma_near_psiZeroAt`): the derivative of `ln |Γ|` is `ψ`, which is
increasing and `0` at `xₙ`, so between `x` and `xₙ` it is at most `|ψ(x)|` in absolute value, and
`0 ≤ ln |Γ(x)| − ln |Γ(xₙ)| ≤ |ψ(x)| |x − xₙ| ≤ r²` when both factors are at most `r`.  No bound
of `Γ″` is needed.
-/

open Finset Set Filter Topology

namespace Azurite

open DLMF

theorem exists_psiZeroPos : ∃ x : ℝ, 1 < x ∧ x < 3 / 2 ∧ psiR x = 0 := by
  obtain ⟨x₀, h1, h2, -, -, hψ⟩ := dlmf_5_3_F1_min
  refine ⟨x₀, h1, h2, ?_⟩
  rw [digamma_ofReal] at hψ
  exact_mod_cast hψ

/-- The positive zero `x₀ = 1.4616…` of `ψ`, where `Γ` has its minimum on `(0, ∞)`. -/
noncomputable def psiZeroPos : ℝ := Classical.choose exists_psiZeroPos

theorem psiZeroPos_spec : 1 < psiZeroPos ∧ psiZeroPos < 3 / 2 ∧ psiR psiZeroPos = 0 :=
  Classical.choose_spec exists_psiZeroPos

/-- The `n`-th real zero of `ψ` (DLMF Table 5.4.1): `x₀ = 1.4616…`, and `xₙ ∈ (−n, −n + 1)` for
`n ≥ 1`. -/
noncomputable def psiZeroAt (n : ℕ) : ℝ := if n = 0 then psiZeroPos else psiZero n

theorem psiZeroAt_zero : psiZeroAt 0 = psiZeroPos := by simp [psiZeroAt]

theorem psiZeroAt_of_pos {n : ℕ} (hn : 1 ≤ n) : psiZeroAt n = psiZero n := by
  rw [psiZeroAt, ite_eq_right (by omega)]

/-- `1/a − 1/b ≤ ψ(b) − ψ(a)` for `0 < a ≤ b`. -/
theorem psiR_sub_ge_pos {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) :
    1 / a - 1 / b ≤ psiR b - psiR a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  set S : ℕ → ℝ := fun N => ∑ k ∈ range N, (1 / (a + k) - 1 / (b + k)) with hS
  have hlim : Tendsto S atTop (𝓝 (psiR b - psiR a)) := by
    refine ((tendsto_psiR_series hb0).sub (tendsto_psiR_series ha0)).congr fun N => ?_
    simp only [hS, sum_sub_distrib]
    ring
  have hterm : ∀ k : ℕ, 0 ≤ 1 / (a + k) - 1 / (b + k) := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hmono : Monotone S := monotone_nat_of_le_succ fun N => by
    simp only [hS, sum_range_succ]
    linarith [hterm N]
  have h1 := hmono.ge_of_tendsto hlim 1
  simpa only [hS, sum_range_one, Nat.cast_zero, add_zero] using h1

/-- `y − x ≤ ψ(y) − ψ(x)` for `x ≤ y` in `(−n, −n + 1)`, `n ≥ 1`. -/
theorem psiR_sub_ge_neg {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) (hy : y ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1))
    (hxy : x ≤ y) : y - x ≤ psiR y - psiR x := by
  have ex := psiR_add_nat (not_neg_nat_of_mem_Ioo hx) n
  have ey := psiR_add_nat (not_neg_nat_of_mem_Ioo hy) n
  have hmono : psiR (x + n) ≤ psiR (y + n) :=
    psiR_mono (mem_Ioi.mpr (by linarith [hx.1])) (mem_Ioi.mpr (by linarith [hy.1]))
      (by linarith)
  have hterm : ∀ k ∈ range n, 0 ≤ 1 / (x + k) - 1 / (y + k) := fun k hk => by
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hk
    rw [sub_nonneg]
    exact one_div_le_one_div_of_neg_of_le (by linarith [hy.2]) (by linarith)
  -- the term `k = n − 1`
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hlast : y - x ≤ 1 / (x + (j : ℕ)) - 1 / (y + (j : ℕ)) := by
    have hx1 := hx.1
    have hx2 := hx.2
    have hy1 := hy.1
    have hy2 := hy.2
    push_cast at hx1 hx2 hy1 hy2
    have hxj : x + j < 0 := by linarith
    have hyj : y + j < 0 := by linarith
    have hxj' : -1 < x + j := by linarith
    have hyj' : -1 < y + j := by linarith
    rw [div_sub_div _ _ hxj.ne hyj.ne, le_div_iff₀ (mul_pos_of_neg_of_neg hxj hyj)]
    have hp : (x + j) * (y + j) ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hxy)]
  have hsum : y - x ≤ ∑ k ∈ range (j + 1), (1 / (x + k) - 1 / (y + k)) := by
    rw [sum_range_succ]
    have : 0 ≤ ∑ k ∈ range j, (1 / (x + (k : ℕ)) - 1 / (y + (k : ℕ))) :=
      sum_nonneg fun k hk => hterm k (mem_range.mpr (by have := mem_range.mp hk; omega))
    linarith
  rw [sum_sub_distrib] at hsum
  linarith

/-- **A point near the positive zero**: `|x₀ − x| ≤ 4 δ` when `0 < x ≤ 2` and `|ψ(x)| ≤ δ`. -/
theorem abs_psiZeroAt_zero_sub_le {x δ : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) (hδ : |psiR x| ≤ δ) :
    |psiZeroAt 0 - x| ≤ 4 * δ := by
  rw [psiZeroAt_zero]
  obtain ⟨h1, h2, hz⟩ := psiZeroPos_spec
  set z := psiZeroPos
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  obtain ⟨hl, hu⟩ := abs_le.mp hδ
  have hz0 : 0 < z := by linarith
  have hxz : 0 < x * z := mul_pos hx0 hz0
  have hprod : x * z ≤ 4 := by nlinarith
  rw [abs_le]
  rcases le_total x z with h | h
  · have hs := psiR_sub_ge_pos hx0 h
    rw [hz, div_sub_div _ _ hx0.ne' hz0.ne', div_le_iff₀ hxz] at hs
    constructor <;> nlinarith
  · have hs := psiR_sub_ge_pos hz0 h
    rw [hz, div_sub_div _ _ hz0.ne' hx0.ne', div_le_iff₀ (mul_pos hz0 hx0)] at hs
    constructor <;> nlinarith

/-- **A point near a negative zero**: `|xₙ − x| ≤ δ` when `x ∈ (−n, −n + 1)` and
`|ψ(x)| ≤ δ`. -/
theorem abs_psiZeroAt_sub_le {n : ℕ} (hn : 1 ≤ n) {x δ : ℝ}
    (hx : x ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) (hδ : |psiR x| ≤ δ) : |psiZeroAt n - x| ≤ δ := by
  rw [psiZeroAt_of_pos hn]
  obtain ⟨hmem, hz⟩ := psiZero_spec hn
  obtain ⟨hl, hu⟩ := abs_le.mp hδ
  rw [abs_le]
  rcases le_total x (psiZero n) with h | h
  · have hs := psiR_sub_ge_neg hn hx hmem h
    rw [hz] at hs
    constructor <;> linarith
  · have hs := psiR_sub_ge_neg hn hmem hx h
    rw [hz] at hs
    constructor <;> linarith

/-- **`Γ` near a zero `x` of an increasing `ψ`**: if `|ψ(c)| ≤ r` and `|x − c| ≤ r`, then
`(1 − r²) |Γ(c)| ≤ |Γ(x)| ≤ |Γ(c)|`, and `Γ` has the same sign at `c` and `x`. -/
theorem gamma_near_extremum {a b x c r : ℝ} (hmono : MonotoneOn psiR (Ioo a b))
    (hnp : ∀ t ∈ Ioo a b, ∀ m : ℕ, t ≠ -m) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hx0 : psiR x = 0) (hψ : |psiR c| ≤ r) (hxc : |x - c| ≤ r) :
    |Real.Gamma x| ≤ |Real.Gamma c| ∧ (1 - r ^ 2) * |Real.Gamma c| ≤ |Real.Gamma x| ∧
      0 < Real.Gamma c * Real.Gamma x := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hψ
  have hG : ∀ t ∈ Ioo a b, Real.Gamma t ≠ 0 := fun t ht => Real.Gamma_ne_zero (hnp t ht)
  have hdG : ∀ t ∈ Ioo a b, HasDerivAt Real.Gamma (Real.Gamma t * psiR t) t := fun t ht =>
    hasDerivAt_Gamma_real (ofReal_not_mem_gammaPoles (hnp t ht))
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => Real.log (Real.Gamma t)) (psiR t) t :=
    fun t ht => by
      have h := (hdG t ht).log (hG t ht)
      rwa [mul_div_cancel_left₀ _ (hG t ht)] at h
  have key : 0 ≤ Real.log (Real.Gamma c) - Real.log (Real.Gamma x) ∧
      Real.log (Real.Gamma c) - Real.log (Real.Gamma x) ≤ r ^ 2 := by
    obtain ⟨p1, p2⟩ := abs_le.mp hψ
    obtain ⟨q1, q2⟩ := abs_le.mp hxc
    rcases lt_trichotomy c x with h | h | h
    · have hsub : Icc c x ⊆ Ioo a b := fun t ht =>
        ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.Gamma t)) psiR h
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
      have hξm := hsub (Ioo_subset_Icc_self hξ)
      have h1 := hmono hc hξm hξ.1.le
      have h2 := hmono hξm hx hξ.2.le
      rw [hx0] at h2
      rw [eq_div_iff (by linarith)] at e
      constructor <;> nlinarith
    · subst h
      simp only [sub_self]
      exact ⟨le_rfl, by positivity⟩
    · have hsub : Icc x c ⊆ Ioo a b := fun t ht =>
        ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (Real.Gamma t)) psiR h
        (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
      have hξm := hsub (Ioo_subset_Icc_self hξ)
      have h1 := hmono hx hξm hξ.1.le
      have h2 := hmono hξm hc hξ.2.le
      rw [hx0] at h1
      rw [eq_div_iff (by linarith)] at e
      constructor <;> nlinarith
  obtain ⟨k1, k2⟩ := key
  have hc0 : 0 < |Real.Gamma c| := abs_pos.mpr (hG c hc)
  have hx1 : 0 < |Real.Gamma x| := abs_pos.mpr (hG x hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_le_log_iff hx1 hc0, Real.log_abs, Real.log_abs]
    linarith
  · have h1 : Real.exp (-r ^ 2) * |Real.Gamma c| ≤ |Real.Gamma x| := by
      rw [← Real.log_le_log_iff (by positivity) hx1, Real.log_mul (Real.exp_ne_zero _) hc0.ne',
        Real.log_exp, Real.log_abs, Real.log_abs]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hc0.le) h1
    linarith [Real.add_one_le_exp (-r ^ 2)]
  · -- a change of sign would give a zero of `Γ`
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn Real.Gamma (uIcc c x) := fun t ht =>
      (hdG t (ordConnected_Ioo.uIcc_subset hc hx ht)).continuousAt.continuousWithinAt
    have h0 : (0 : ℝ) ∈ uIcc (Real.Gamma c) (Real.Gamma x) := by
      rw [Set.mem_uIcc]
      rcases le_total (Real.Gamma c) 0 with h | h
      · left
        refine ⟨h, ?_⟩
        by_contra hlt
        push Not at hlt
        have := mul_pos_of_neg_of_neg (lt_of_le_of_ne h (hG c hc)) hlt
        linarith
      · right
        refine ⟨?_, h⟩
        by_contra hlt
        push Not at hlt
        have := mul_pos (lt_of_le_of_ne h (hG c hc).symm) hlt
        linarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hcont h0
    exact hG t (ordConnected_Ioo.uIcc_subset hc hx ht) ht0

/-- **`Γ` near its `n`-th extremum**: for `c` in the interval of `xₙ` with `|ψ(c)| ≤ r` and
`|xₙ − c| ≤ r`, `(1 − r²) |Γ(c)| ≤ |Γ(xₙ)| ≤ |Γ(c)|`, with the same sign. -/
theorem gamma_near_psiZeroAt {n : ℕ} {c r : ℝ} (h0 : n = 0 → 0 < c ∧ c ≤ 2)
    (h1 : n ≠ 0 → c ∈ Ioo (-(n : ℝ)) (-(n : ℝ) + 1)) (hψ : |psiR c| ≤ r)
    (hxc : |psiZeroAt n - c| ≤ r) :
    |Real.Gamma (psiZeroAt n)| ≤ |Real.Gamma c| ∧
      (1 - r ^ 2) * |Real.Gamma c| ≤ |Real.Gamma (psiZeroAt n)| ∧
      0 < Real.Gamma c * Real.Gamma (psiZeroAt n) := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨c0, c2⟩ := h0 rfl
    rw [psiZeroAt_zero] at hxc ⊢
    obtain ⟨z1, z2, hz⟩ := psiZeroPos_spec
    refine gamma_near_extremum (a := 0) (b := 3) (psiR_mono.mono fun t ht => ht.1) (fun t ht m h => ?_)
      ⟨c0, by linarith⟩ ⟨by linarith, by linarith⟩ hz hψ hxc
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [ht.1]
  · have hn1 : 1 ≤ n := by omega
    rw [psiZeroAt_of_pos hn1] at hxc ⊢
    obtain ⟨hmem, hz⟩ := psiZero_spec hn1
    exact gamma_near_extremum (psiR_strictMonoOn hn1).monotoneOn
      (fun t ht => not_neg_nat_of_mem_Ioo ht) (h1 hn) hmem hz hψ hxc

end Azurite
