/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxFin
public import Azurite.Texts.DLMF.Chapter10.Section20Bound

@[expose] public section

/-!
# `A_k` and `|ζ|^{1/2}B_k` are bounded on closed sectors

A polynomial `f` of weight `−k` (`k ≤ 4`) in both gradings has `|f(ptC z)||ζ|^{k/2}` bounded near
`z = 0` and `z = ∞` (multiply by `y^{4−k}` and use the weight-`−4` bounds of `Section20CxWt`);
with continuity and compactness in between, `|H(z)||ζ|^{k/2} ≤ K` on `0 ≤ ph z ≤ π − δ`
(`sector_bound_of_wt`). Applied to `A_k` (`k = 0`, `ucAh_sector_bound`) and `B_k`
(`k = 1`, `ucBh_sector_bound`).
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real

namespace Azurite.DLMF

theorem ufPi_X1 : ufPi (X 1) = X 1 := by simp [ufPi]

/-- **The two ends.** -/
theorem norm_aeval_ptC_ends {f : UfPoly} {k : ℕ} (hk : k ≤ 4) (hf1 : UfWt (-3) (-(k : ℤ)) f)
    (hf2 : UfWt 0 (-(k : ℤ)) (ufPi f)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, UpPt z →
      (10000 ≤ ‖z‖ ∨ ‖z‖ ≤ Real.exp (-16)) →
      ‖aeval (R := ℝ) (ptC z) f‖ * Real.sqrt ‖zetaCut z‖ ^ k ≤ C := by
  set g := f * X 1 ^ (4 - k)
  have g1 : UfWt (-3) (-4) g := by
    refine (hf1.mul ((UfWt.X1 (c := -3)).pow (4 - k))).mono ?_
    push_cast [Nat.cast_sub hk]; omega
  have g2 : UfWt 0 (-4) (ufPi g) := by
    simp only [g, map_mul, map_pow, ufPi_X1]
    refine (hf2.mul ((UfWt.X1 (c := 0)).pow (4 - k))).mono ?_
    push_cast [Nat.cast_sub hk]; omega
  obtain ⟨C₁, hC₁, h₁⟩ := norm_aeval_ptC_far g1
  obtain ⟨C₂, hC₂, h₂⟩ := norm_aeval_ptC_near g2
  refine ⟨C₁ + C₂, by positivity, fun z h hz => ?_⟩
  have hζ0 : 0 < ‖zetaCut z‖ := norm_pos_iff.2 h.zetaCut_ne_zero
  set s := Real.sqrt ‖zetaCut z‖
  have hs0 : 0 < s := Real.sqrt_pos.2 hζ0
  have hs4 : s ^ 4 = ‖zetaCut z‖ ^ 2 := sqrt_pow_four (norm_nonneg _)
  have hg : ‖aeval (R := ℝ) (ptC z) g‖ = ‖aeval (R := ℝ) (ptC z) f‖ * (s ^ (4 - k))⁻¹ := by
    simp only [g, map_mul, map_pow, aeval_X, norm_mul, norm_pow, norm_ptC1 h, inv_pow, s]
  have key : ∀ C, ‖aeval (R := ℝ) (ptC z) g‖ ≤ C * (‖zetaCut z‖ ^ 2)⁻¹ →
      ‖aeval (R := ℝ) (ptC z) f‖ * s ^ k ≤ C := by
    intro C hC
    rw [hg, ← hs4] at hC
    have e : s ^ 4 = s ^ (4 - k) * s ^ k := by rw [← pow_add]; congr 1; omega
    rw [e] at hC
    have hp1 : 0 < s ^ (4 - k) := by positivity
    have hp2 : 0 < s ^ k := by positivity
    have := mul_le_mul_of_nonneg_right hC (le_of_lt (mul_pos hp1 hp2))
    rw [mul_assoc, inv_mul_cancel_left₀ hp1.ne', mul_assoc, inv_mul_cancel₀ (mul_pos hp1 hp2).ne',
      mul_one] at this
    exact this
  rcases hz with hz | hz
  · exact (key C₁ (h₁ z h hz)).trans (by linarith)
  · exact (key C₂ (h₂ z h hz)).trans (by linarith)

/-- **Sector bound**: `|H(z)||ζ|^{k/2} ≤ K` on `0 ≤ ph z ≤ π − δ`. -/
theorem sector_bound_of_wt {H : ℂ → ℂ} (hH : ContinuousOn H slitPlane) {f : UfPoly} {k : ℕ}
    (hk : k ≤ 4) (hf1 : UfWt (-3) (-(k : ℤ)) f) (hf2 : UfWt 0 (-(k : ℤ)) (ufPi f))
    (hHf : ∀ z, UpPt z → H z = aeval (R := ℝ) (ptC z) f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z → arg z ≤ π - δ →
      ‖H z‖ * Real.sqrt ‖zetaCut z‖ ^ k ≤ K := by
  obtain ⟨C, hC, hend⟩ := norm_aeval_ptC_ends hk hf1 hf2
  set Ks := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * cexp ((p.2 : ℂ) * I)) ''
    (Icc (Real.exp (-16)) 10000 ×ˢ Icc 0 (π - δ))
  have hKc : IsCompact Ks := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : Ks ⊆ slitPlane := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hr.1
    rw [mem_slitPlane_iff]
    rcases hθ.1.eq_or_lt with h0 | h0
    · left; show 0 < ((r : ℂ) * cexp ((θ : ℂ) * I)).re
      have hθ0 : θ = 0 := h0.symm
      rw [hθ0]; simp [hr0]
    · right
      simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact (mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hθ.2]))).ne'
  have hcont : ContinuousOn (fun z => ‖H z‖ * Real.sqrt ‖zetaCut z‖ ^ k) Ks :=
    (hH.norm.mul ((differentiableOn_zetaCut.continuousOn.norm.sqrt).pow k)).mono hKs
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨C + |M|, by positivity, fun z hz harg => ?_⟩
  set r := ‖z‖
  rcases le_or_gt 10000 r with hfr | hfr
  · rw [hHf z hz]; exact (hend z hz (Or.inl hfr)).trans (by linarith [abs_nonneg M])
  rcases le_or_gt r (Real.exp (-16)) with hnr | hnr
  · rw [hHf z hz]; exact (hend z hz (Or.inr hnr)).trans (by linarith [abs_nonneg M])
  have hzK : z ∈ Ks := by
    refine ⟨⟨r, arg z⟩, ⟨⟨hnr.le, hfr.le⟩, ⟨?_, harg⟩⟩, ?_⟩
    · rcases hz with h | ⟨h0, _, _⟩
      · exact Complex.arg_nonneg_iff.2 h.le
      · exact Complex.arg_nonneg_iff.2 h0.ge
    · exact Complex.norm_mul_exp_arg_mul_I z
  have := hM z hzK
  rw [Real.norm_of_nonneg (by positivity)] at this
  linarith [le_abs_self M]

theorem UfWt.bkPoly_m1 {c : ℤ} (hc : c ≤ 0) (k : ℕ) : UfWt c (-1) (ufBkPoly k) := by
  unfold ufBkPoly
  refine UfWt.neg ((UfWt.X1 (c := c)).mul (UfWt.sum _ fun j _ => ((((UfWt.X1 (c := c)).pow
    (3 * j)).mono (L := 0) (by push_cast; nlinarith [j.cast_nonneg (α := ℤ)])).C_mul _).mul
      (UfWt.aeval_X2 hc _) |>.mono (L := 0) (by norm_num)) |>.mono (by norm_num))

/-- **`B_k = ufBkPoly k(ptC)`** off `z = 1`. -/
theorem ucBh_eq_aeval (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) (hz1 : z ≠ 1) :
    ucBh k z = aeval (R := ℝ) (ptC z) (ufBkPoly k) := by
  rw [ucBh_eq hz hz1, ucB, ucFun_eq (zetaCut_ne_zero_of_ne_one hz1), ← ufEvP_ueι hz hz1,
    ueι_ueB, ← mk_ufBkPoly, ufEvP_mk]

/-- **`A_k` is bounded on closed sectors.** -/
theorem ucAh_sector_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucAh k z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 0) (differentiableOn_ucAh k).continuousOn
    (by norm_num) (by simpa using UfWt.akPoly (c := -3) (by norm_num) k)
    (by simpa using (UfWt.akPoly (c := 0) le_rfl k).pi)
    (fun z hz => ucAh_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

/-- **`|ζ|^{1/2}B_k` is bounded on closed sectors.** -/
theorem ucBh_sector_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖ucBh k z‖ * Real.sqrt ‖zetaCut z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := sector_bound_of_wt (k := 1) (differentiableOn_ucBh k).continuousOn
    (by norm_num) (by simpa using UfWt.bkPoly_m1 (c := -3) (by norm_num) k)
    (by simpa using (UfWt.bkPoly_m1 (c := 0) le_rfl k).pi)
    (fun z hz => ucBh_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ
  exact ⟨K, hK, fun z hz ha => by simpa using h z hz ha⟩

end Azurite.DLMF
