/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6
public import Azurite.Texts.DLMF.Chapter8.Section2Cont

@[expose] public section

/-!
# DLMF §8.15 Sums: 8.15.1

`γ(a, λx) = λ^a ∑ γ(a + k, x) (1 − λ)ᵏ/k!` (Tricomi).  With `γ(a, z) = z^a F(a, z)`,
`F(a, z) = ∑ (−z)ᵐ/(m!(a + m))` (8.7.1), it is the power-series identity
`F(a, λx) = ∑ₖ xᵏ (1 − λ)ᵏ/k! F(a + k, x)` (`incGammaSeries_mul_eq`), a rearrangement of an
absolutely convergent double series (binomial theorem on the antidiagonals).

* **`dlmf_8_15_1`**: `ℜa > 0`, `x > 0`, every complex `λ`;
* `dlmf_8_15_1_cont`: `a ≠ 0, −1, −2, …` with the continuation `γ = Γ(a) − Γ(a, ·)`
  (`λ ∉ (−∞, 0]`).
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

/-- `∑ₖ ∑ₘ G(k, m) = ∑ₙ ∑_{k+m=n} G(k, m)` for a summable double family. -/
theorem tsum_tsum_eq_tsum_antidiagonal {G : ℕ × ℕ → ℂ} (hG : Summable G) :
    ∑' k, ∑' m, G (k, m) = ∑' n, ∑ kl ∈ antidiagonal n, G kl := by
  rw [← hG.tsum_prod' fun b => hG.prod_factor b]
  conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq G]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hG).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

theorem exists_norm_inv_add_natCast_le (a : ℂ) : ∃ C : ℝ, ∀ n : ℕ, ‖(a + n)⁻¹‖ ≤ C := by
  have ht : Tendsto (fun n : ℕ => (a + n)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    refine Tendsto.inv_tendsto_atTop (tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_left _ (-‖a‖) tendsto_natCast_atTop_atTop))
    have := norm_sub_le (a + n) a
    rw [add_sub_cancel_left, Complex.norm_natCast] at this
    linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ ht)
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The power-series form of 8.15.1: `F(a, λx) = ∑ₖ xᵏ (1 − λ)ᵏ/k! F(a + k, x)`. -/
theorem incGammaSeries_mul_eq {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (lam x : ℂ) :
    incGammaSeries a (lam * x) =
      ∑' k : ℕ, x ^ k * (1 - lam) ^ k / k ! * incGammaSeries (a + k) x := by
  obtain ⟨C, hC⟩ := exists_norm_inv_add_natCast_le a
  set G : ℕ × ℕ → ℂ := fun p => x ^ p.1 * (1 - lam) ^ p.1 / p.1 ! *
    ((-x) ^ p.2 / (p.2 ! * ((a + p.1) + p.2))) with hG
  have hA := Real.summable_pow_div_factorial (‖x‖ * ‖1 - lam‖)
  have hB := Real.summable_pow_div_factorial ‖x‖
  have hsum : Summable G := by
    refine Summable.of_norm_bounded ((hA.mul_of_nonneg hB (fun k => by positivity)
      (fun m => by positivity)).mul_right C) fun p => ?_
    have hc := hC (p.1 + p.2)
    rw [norm_inv] at hc
    have hne : a + ((p.1 + p.2 : ℕ) : ℂ) ≠ 0 := add_natCast_ne_zero_of_ne_neg ha _
    have hne' : ‖a + ((p.1 + p.2 : ℕ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hne
    have key : ‖G p‖ = (‖x‖ * ‖1 - lam‖) ^ p.1 / p.1 ! * (‖x‖ ^ p.2 / p.2 !) *
        ‖a + ((p.1 + p.2 : ℕ) : ℂ)‖⁻¹ := by
      simp only [G]
      rw [norm_mul, norm_div, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
        norm_neg, Complex.norm_natCast, Complex.norm_natCast,
        show (a + p.1) + p.2 = a + ((p.1 + p.2 : ℕ) : ℂ) by push_cast; ring]
      have hf1 : (p.1 ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : (p.2 ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hrow : ∀ k : ℕ, ∑' m, G (k, m) = x ^ k * (1 - lam) ^ k / k ! * incGammaSeries (a + k) x :=
    fun k => by rw [incGammaSeries, ← tsum_mul_left]
  simp_rw [← hrow]
  rw [tsum_tsum_eq_tsum_antidiagonal hsum, incGammaSeries]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m => G (k, m))]
  have hn : a + n ≠ 0 := add_natCast_ne_zero_of_ne_neg ha n
  have hnf : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hterm : ∀ k ∈ range (n + 1), G (k, n - k) =
      x ^ n / (n ! * (a + n)) * ((n.choose k : ℂ) * ((1 - lam) ^ k * (-1) ^ (n - k))) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hc : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnk0 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hC' : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    simp only [G]
    rw [show (a + (k : ℂ)) + ((n - k : ℕ) : ℂ) = a + n by
      rw [Nat.cast_sub hkn]; ring, neg_pow, ← pow_mul_pow_sub x hkn, ← hc]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have hbin := (add_pow (1 - lam) (-1 : ℂ) n).symm
  rw [show (1 - lam) + -1 = -lam by ring] at hbin
  rw [show ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((1 - lam) ^ k * (-1) ^ (n - k)) =
    (-lam) ^ n by rw [← hbin]; exact sum_congr rfl fun k _ => by ring]
  rw [show -(lam * x) = (-lam) * x by ring, mul_pow]
  ring

/-- **DLMF 8.15.1**: `γ(a, λx) = λ^a ∑ₖ γ(a + k, x) (1 − λ)ᵏ/k!` (`ℜa > 0`, `x > 0`, `λ ∈ ℂ`). -/
theorem dlmf_8_15_1 {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) (lam : ℂ) :
    incGammaLower a (lam * x) =
      lam ^ a * ∑' k : ℕ, incGammaLower (a + k) x * (1 - lam) ^ k / k ! := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hk : ∀ k : ℕ, 0 < (a + k).re := fun k => by simp; positivity
  rw [incGammaLower_eq_series ha, mul_ofReal_cpow _ _ hx.le, incGammaSeries_mul_eq ha',
    mul_assoc, ← tsum_mul_left (α := ℂ)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [incGammaLower_eq_series (hk k), cpow_add _ _ hx0, cpow_natCast]
  ring

/-- **DLMF 8.15.1** for `a ≠ 0, −1, −2, …`, with `γ(a, z) = Γ(a) − Γ(a, z)` (`λ ∉ (−∞, 0]`). -/
theorem dlmf_8_15_1_cont {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {x : ℝ} (hx : 0 < x) {lam : ℂ}
    (hl : lam ∈ slitPlane) :
    incGammaLowerCont a (lam * x) =
      lam ^ a * ∑' k : ℕ, incGammaLowerCont (a + k) x * (1 - lam) ^ k / k ! := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxs : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
  have hlx : lam * x ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg] at hl ⊢
    refine ⟨?_, mul_ne_zero hl.2 hx0⟩
    rw [arg_mul_ofReal _ hx]; exact hl.1
  have hk : ∀ k : ℕ, ∀ n : ℕ, a + k ≠ -n := fun k n h =>
    ha (n + k) (by push_cast; linear_combination h)
  rw [incGammaLowerCont_eq_series ha hlx, mul_ofReal_cpow _ _ hx.le, incGammaSeries_mul_eq ha,
    mul_assoc, ← tsum_mul_left (α := ℂ)]
  congr 1
  refine tsum_congr fun k => ?_
  rw [incGammaLowerCont_eq_series (hk k) hxs, cpow_add _ _ hx0, cpow_natCast]
  ring

end Azurite.DLMF
