/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Bound
public import Azurite.Texts.DLMF.Chapter9.Section7Neg
public import Azurite.Texts.DLMF.Chapter9.Section8Mono
public import Azurite.Texts.DLMF.Chapter9.Section8AsymN

@[expose] public section

/-!
# The Bi-type expansion as `ζ → −∞`

On the negative axis `√π s^{1/4}Bi(−s) + sin((2/3)s^{3/2} − π/4) → 0` (9.7.11),
`M(−s) ≤ π^{−1/2}s^{−1/4}` (9.8.20, via `airyMScaled_le`) and `|Bi′(−s)| ≤ N(−s) ≤ K s^{1/4}` (9.8.21).
For `k ≥ 1`, `A_k(ζ) = O(|ζ|^{−3/2})` and `B_k(ζ) = O(|ζ|^{−2})` as `ζ → −∞`, because
`U_m(0) = 0` for `m ≥ 1`.
-/

open Filter Topology Set MvPolynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Airy functions on the negative axis -/

theorem mem_sector_of_pos {s : ℝ} (hs : 0 < s) : (s : ℂ) ∈ closedSectorDLMF 0 (2 * π / 3 - π / 3) := by
  refine ⟨by exact_mod_cast hs.ne', ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [Complex.arg_ofReal_of_nonneg hs.le, abs_zero]
  linarith [Real.pi_pos]

/-- **9.7.11 on the negative axis**: `√π s^{1/4}Bi(−s) + sin((2/3)s^{3/2} − π/4) → 0`. -/
theorem airyBi_neg_asymp :
    Tendsto (fun s : ℝ => √π * s ^ (1 / 4 : ℝ) * Airy.Bi (-s) +
      Real.sin (2 / 3 * s ^ (3 / 2 : ℝ) - π / 4)) atTop (𝓝 0) := by
  have hsin : 0 < Real.sin (π / 3 / 2) := by
    rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num
  set c := airyU 2 / (Real.sin (π / 3 / 2) ^ (3 * 2) * √(Real.sin (π / 3 / 2)))
  have key : ∀ s : ℝ, 0 < s → |√π * s ^ (1 / 4 : ℝ) * Airy.Bi (-s) +
      Real.sin (2 / 3 * s ^ (3 / 2 : ℝ) - π / 4)| ≤
      |airyU 1| / (2 / 3 * s ^ (3 / 2 : ℝ)) + c / (2 / 3 * s ^ (3 / 2 : ℝ)) ^ 2 := by
    intro s hs
    have h := dlmf_9_7_11 (δ := π / 3) (by positivity) (by linarith [Real.pi_pos]) 1
      (mem_sector_of_pos hs)
    set ξ := 2 / 3 * s ^ (3 / 2 : ℝ)
    have hξ : 0 < ξ := by positivity
    have hxi : airyXi s = ξ := rfl
    rw [airyZeta_ofReal hs, hxi, ← Complex.ofReal_neg, airyBi_ofReal,
      show (s : ℂ) ^ (1 / 4 : ℂ) = ((s ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow hs.le]; push_cast; rfl] at h
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero, zero_add,
      pow_one, div_one, Complex.ofReal_im, abs_zero, Real.exp_zero, Complex.norm_real,
      Real.norm_eq_abs] at h
    have e : (↑√π * ↑(s ^ (1 / 4 : ℝ)) * ↑(Airy.Bi (-s)) -
        (-Complex.sin (↑ξ - ↑π / 4) * ↑(airyU 0) + Complex.cos (↑ξ - ↑π / 4) *
          (↑(airyU 1) / ↑ξ)) : ℂ) =
        ((√π * s ^ (1 / 4 : ℝ) * Airy.Bi (-s) + Real.sin (ξ - π / 4) * airyU 0 -
          Real.cos (ξ - π / 4) * (airyU 1 / ξ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h
    have hu0 : airyU 0 = 1 := by simp [airyU]
    rw [hu0, mul_one] at h
    have hcos : |Real.cos (ξ - π / 4) * (airyU 1 / ξ)| ≤ |airyU 1| / ξ := by
      rw [abs_mul, abs_div, abs_of_pos hξ]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
    have hn : ‖((ξ : ℝ) : ℂ)‖ = ξ := by rw [Complex.norm_real, Real.norm_of_nonneg hξ.le]
    have h' : |√π * s ^ (1 / 4 : ℝ) * Airy.Bi (-s) + Real.sin (ξ - π / 4) -
        Real.cos (ξ - π / 4) * (airyU 1 / ξ)| ≤ c / ξ ^ 2 := by
      refine h.trans (le_of_eq ?_)
      rw [abs_of_pos hξ]; simp only [c, mul_one]; field_simp
    calc _ = |(√π * s ^ (1 / 4 : ℝ) * Airy.Bi (-s) + Real.sin (ξ - π / 4) -
          Real.cos (ξ - π / 4) * (airyU 1 / ξ)) + Real.cos (ξ - π / 4) * (airyU 1 / ξ)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ c / ξ ^ 2 + |airyU 1| / ξ := add_le_add h' hcos
      _ = _ := by ring
  have hξ : Tendsto (fun s : ℝ => 2 / 3 * s ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun s : ℝ => |airyU 1| / (2 / 3 * s ^ (3 / 2 : ℝ)) +
      c / (2 / 3 * s ^ (3 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
    have t1 := (tendsto_const_nhds (x := |airyU 1|)).div_atTop hξ
    have t2 := (tendsto_const_nhds (x := c)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp hξ)
    simpa using t1.add t2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Real.norm_eq_abs]; exact key s hs

/-- `M(−s) ≤ π^{−1/2}s^{−1/4}` (9.8.20). -/
theorem airyM_neg_le {s : ℝ} (hs : 0 < s) : airyM (-s) ≤ (π * √s)⁻¹ ^ (1 / 2 : ℝ) := by
  have h := airyMScaled_le (show -s < 0 by linarith)
  rw [airyMScaled, neg_neg] at h
  have hs' := Real.sqrt_pos.2 hs
  have hM := airyM_pos (-s)
  have h' : π * (√s * airyM (-s) ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    rwa [one_div, mul_inv_cancel₀ Real.pi_ne_zero] at this
  have h2 : airyM (-s) ^ 2 ≤ (π * √s)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; linarith
  calc airyM (-s) = (airyM (-s) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

/-- `s^{1/4}M(−s)` is bounded for `s > 0`. -/
theorem rpow_mul_airyM_neg_le {s : ℝ} (hs : 0 < s) : s ^ (1 / 4 : ℝ) * airyM (-s) ≤ 1 := by
  have h := airyM_neg_le hs
  have hπ : (π * √s)⁻¹ ^ (1 / 2 : ℝ) = π ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 4 : ℝ)) := by
    rw [mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one, ← Real.rpow_neg_one, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le]
    norm_num
  rw [hπ] at h
  have h1 : s ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hs]; norm_num
  have h2 : π ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have h3 : 0 ≤ s ^ (1 / 4 : ℝ) := by positivity
  calc s ^ (1 / 4 : ℝ) * airyM (-s) ≤ s ^ (1 / 4 : ℝ) * (π ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left h h3
    _ = π ^ (-(1 / 2 : ℝ)) * (s ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ 1 := by rw [h1, mul_one]; exact h2

/-- `|Bi′(−s)| ≤ 2s^{1/4}` for `s ≥ 1` (9.8.21). -/
theorem abs_airyBiD_neg_le {s : ℝ} (hs : 1 ≤ s) : |Airy.BiD (-s)| ≤ 2 * s ^ (1 / 4 : ℝ) := by
  have hs0 : 0 < s := by linarith
  have h := (dlmf_9_8_21 (x := -s) (by linarith) le_rfl).2
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero, sub_zero,
    div_one, pow_zero, neg_neg] at h
  have hc0 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
  have hc1 : airyMCoeff 1 * ((6 * 1 + 1) / (6 * 1 - 1)) ≤ 1 := by
    simp [airyMCoeff, Nat.doubleFactorial]; norm_num
  rw [hc0] at h
  norm_num at h hc1
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hq : 0 < √s := Real.sqrt_pos.2 hs0
  have hN2 : airyN (-s) ^ 2 ≤ 2 * √s / π := by
    have hk : 0 ≤ airyMCoeff 1 := (airyMCoeff_pos 1).le
    have : airyMCoeff 1 * (7 / 5 / s ^ 3) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]; nlinarith
    have h' : √s / π * (airyMCoeff 1 * (7 / 5 / s ^ 3)) ≤ √s / π :=
      mul_le_of_le_one_right (div_nonneg hq.le Real.pi_pos.le) this
    have h'' : √s / π * (airyMCoeff 1 * (7 / 5) / s ^ 3) ≤ √s / π := by
      rw [mul_div_assoc]; exact h'
    have e2 : 2 * √s / π = 2 * (√s / π) := by ring
    rw [e2]; linarith
  have hBD : |Airy.BiD (-s)| ≤ airyN (-s) := by
    rw [airyN]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Airy.AiD (-s))])
  have hN0 : 0 ≤ airyN (-s) := Real.sqrt_nonneg _
  -- `2√s/π ≤ 4√s = (2s^{1/4})²`
  have h4' : (s ^ (1 / 4 : ℝ)) ^ 2 = √s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, Real.sqrt_eq_rpow]; norm_num
  have h4 : (2 * s ^ (1 / 4 : ℝ)) ^ 2 = 4 * √s := by rw [mul_pow, h4']; norm_num
  have h5 : 2 * √s / π ≤ 4 * √s := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  refine hBD.trans ?_
  rw [← abs_of_nonneg hN0, ← abs_of_nonneg (show 0 ≤ 2 * s ^ (1 / 4 : ℝ) by positivity)]
  exact sq_le_sq.1 (by rw [h4]; linarith)

/-! ### `A_k`, `B_k` as `ζ → −∞` -/

theorem debyeU_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) : debyeU m 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [debyeU]

theorem debyeUPoly_coeff_zero {m : ℕ} (hm : 1 ≤ m) : (debyeUPoly m).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← debyeU_eq_eval, debyeU_zero_eq_zero hm]

theorem UfWt.aeval_X2_of_coeff_zero {c : ℤ} (hc : c ≤ 0) {f : Polynomial ℝ} (h0 : f.coeff 0 = 0) :
    UfWt c c (Polynomial.aeval (X 2 : UfPoly) f) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine UfWt.sum _ fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h0, zero_smul]; exact UfWt.zero
  · refine UfWt.smul ((UfWt.X2.pow i).mono ?_) _
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi
    nlinarith

theorem UfWt.akPoly_neg {k : ℕ} (hk : 1 ≤ k) : UfWt (-3) (-3) (ufAkPoly k) := by
  unfold ufAkPoly
  refine UfWt.sum _ fun j hj => ?_
  have hj' : j ≤ 2 * k := by have := Finset.mem_range.1 hj; omega
  rcases lt_or_eq_of_le hj' with hlt | rfl
  · refine (((UfWt.X1 (c := -3)).pow (3 * j)).C_mul _).mul
      (UfWt.aeval_X2_of_coeff_zero (by norm_num) (debyeUPoly_coeff_zero (by omega))) |>.mono ?_
    push_cast; nlinarith [j.cast_nonneg (α := ℤ)]
  · rw [Nat.sub_self]
    refine ((((UfWt.X1 (c := -3)).pow (3 * (2 * k))).C_mul _).mul
      (UfWt.aeval_X2 (c := -3) (by norm_num) _)).mono ?_
    push_cast
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith

theorem UfWt.bkPoly_neg (k : ℕ) : UfWt (-3) (-4) (ufBkPoly k) := by
  unfold ufBkPoly
  refine UfWt.neg ?_
  refine ((UfWt.X1 (c := -3)).mul (UfWt.sum (K := -3) _ fun j hj => ?_)).mono (by norm_num)
  have hj' : j ≤ 2 * k + 1 := by have := Finset.mem_range.1 hj; omega
  rcases lt_or_eq_of_le hj' with hlt | rfl
  · refine (((UfWt.X1 (c := -3)).pow (3 * j)).C_mul _).mul
      (UfWt.aeval_X2_of_coeff_zero (by norm_num) (debyeUPoly_coeff_zero (by omega))) |>.mono ?_
    push_cast; nlinarith [j.cast_nonneg (α := ℤ)]
  · rw [Nat.sub_self]
    refine ((((UfWt.X1 (c := -3)).pow (3 * (2 * k + 1))).C_mul _).mul
      (UfWt.aeval_X2 (c := -3) (by norm_num) _)).mono ?_
    push_cast; nlinarith [k.cast_nonneg (α := ℤ)]

/-- `|A_k(ζ)| ≤ C|ζ|^{−3/2}` as `ζ → −∞`, `k ≥ 1`. -/
theorem unifAc_neg_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ ζ ≤ -1, |unifAc k ζ| ≤ C * √(-ζ) ^ (-3 : ℤ) := by
  obtain ⟨C, hC⟩ := norm_aeval_ptNeg_le (UfWt.akPoly_neg hk)
  refine ⟨C, fun ζ hζ => ?_⟩
  have := hC ζ hζ
  rwa [← unifAc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at this

/-- `|B_k(ζ)| ≤ C|ζ|^{−2}` as `ζ → −∞`. -/
theorem unifBc_neg_bound (k : ℕ) :
    ∃ C : ℝ, ∀ ζ ≤ -1, |unifBc k ζ| ≤ C * √(-ζ) ^ (-4 : ℤ) := by
  obtain ⟨C, hC⟩ := norm_aeval_ptNeg_le (UfWt.bkPoly_neg k)
  refine ⟨C, fun ζ hζ => ?_⟩
  have := hC ζ hζ
  rwa [← unifBc_eq_neg' k (by linarith), Complex.norm_real, Real.norm_eq_abs] at this

end Azurite.DLMF
